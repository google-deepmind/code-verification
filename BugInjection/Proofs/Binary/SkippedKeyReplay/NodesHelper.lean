/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphSendNoCollision
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB2
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval

/-!
Auxiliary lemmas for the `keygen` specification half of `SkippedKeyReplayCli`:
1. Single-ghost `¬ MemoCollisionOn` at Call 2 (`ev2`, `"second"`).
2. Pure-computable forms of `oClean`, `stA0Clean`, `stA1Clean`, `stA2Clean`, `stB3Clean`,
   `stB4Clean`, `m1Clean`, `m2Clean`, and `ShiftTermOk` / `DhFlipKeysOk` proofs for Calls 3, 4, and 5.
3. Kernel-certified `ExtraLeavesDisjoint` for `bobTrials` (Call 3) and `whisperTrials` (Calls 4–5)
   against `shiftExtraLeavesKg keygenSetup false`.
4. `noPostPqSt` for `tr3Clean`, `tr4Clean`, and `tr5Clean`, plus ratchet-key injectivity for
   `m1Clean 64` (Calls 4–5) and `getMessageSentAt` lookups for `s3Clean`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain kdfCk lit litByte messageVersion spqrA2B
   spqrB2A trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Explains Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics
   ProtocolSetup Step TrialCtx VisEntry assumedInjective availableStates bobTrials gamma gamma'
   honestSaltsOf ownKeys plaintextTerms prefixTerms principalTerms randTerm runTrace setupPublic
   setupSecret setupTrace storedRatchetKeys storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_literalToBytes
   gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real
   gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered candPairSafe gamma_litByte_eq gamma_literalToBytes_eq
   noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
  (prefixTerms_memoInjGt7Excl_ev0_ev1_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (serialize_local_pqxdh_eq_bridge x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
  (uint32_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux (memo_entry_inv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq
   trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesDisjointBool shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
   dhFlipKeysOk_concat dhFlipKeysOk_dhPk dhFlipKeysOk_dh_pack dhFlipKeysOk_hkdfBlock1
   dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap
   dhFlipKeysOk_kemPk dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_mono
   dhFlipKeysOk_pqxdhIkm dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk
   dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSend dhFlipKeysOk_sym
   dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots
   dhFlipKeysOk_trialTerms shiftTermOk_agree_of_transparent shiftTermOk_computeMac
   shiftTermOk_concat shiftTermOk_createChain_of_transparent shiftTermOk_dhPk shiftTermOk_kdfCk
   shiftTermOk_kemEncap shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit
   shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk
   shiftTermOk_spqrInit shiftTermOk_spqrRecvSt shiftTermOk_spqrSend shiftTermOk_sym
   shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys shiftTermOk_trStateProxyRoots
   shiftTermOk_trialTerms)

/-! ## 1. Single-Ghost `¬ MemoCollisionOn` at Call 2 (`ev2`, `"second"`) -/

theorem not_memoCollisionOn_ev2_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1])
    (hσ : g.σ (runTrace r ss).length 32 = ev2.input) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  have hwf := hf.1.1.1
  set tr := runTrace r ss
  have hrand : gamma' interp S g (randTerm tr.length 32) =
      { bytes := g.σ tr.length 32, shape := randTerm tr.length 32,
        memo := [(randTerm tr.length 32, randTerm tr.length 32, g.σ tr.length 32)] } :=
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.gamma'_randTerm interp S g tr.length 32
      (by decide)
  rintro ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hnot_pts₂, hinj₂, _⟩ := hpts₁ hx₁_pts
  have hnot_vis₂ : x₂.1 ∉ plaintextTerms vis :=
    fun hm => hnot_pts₂ (List.mem_append_left _ hm)
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    have hgt : 7 < x₂.2.2.length :=
      prefixTerms_memoInjGt7Excl_ev0_ev1_real hc hReal hwf hex t ht_mem x₂ hx₂_mem hinj₂ hnot_vis₂
    have hlen6 : x₂.2.2.length = 6 := by
      rw [← hbytes_eq, hσ, ev2_input_len]
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

/-! ## 2. Pure-Computable Clean Terms & Structural `ShiftTermOk` / `DhFlipKeysOk` -/

private def oCleanPure : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  let ek := randTerm 22 32
  let e := randTerm 23 32
  let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e
  { ikA := DY.DiffieHellman.dhPk ikASkClean, ikB := ikBPkClean, spk := spkBPkClean,
    pqpk := pqpkBClean, opk := none, ek := DY.DiffieHellman.dhPk ek, ct, keys }

private theorem oClean_eq_pure : oClean = oCleanPure := by
  unfold oClean oCleanPure Symbolic.Swarm.COMPOSED.CompTrace.aliceOut
    Symbolic.Swarm.COMPOSED.CompTrace.mkRand
  dsimp only
  rw [setupTrace_r0_len]
  rfl

private def stA0CleanPure : TRState :=
  let dhs := randTerm 24 32
  let (rk, cks) := createChain oCleanPure.keys.rk oCleanPure.spk dhs
  let sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhs) oCleanPure.keys.rk
  { peer := "bob",
    myIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk oCleanPure.ikB,
    rk := rk, dhs := dhs, cks := cks, ns := 0, pn := 0, sid := sid, initiator := true,
    rIdx := 1,
    recv := [{ ratchetKey := oCleanPure.spk, chainKey := oCleanPure.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit oCleanPure.keys.pqr spqrA2B }

private theorem stA0Clean_eq_pure : stA0Clean = stA0CleanPure := by
  unfold stA0Clean stA0CleanPure localAliceStartState
  dsimp only
  rw [setupTrace_r0_len, oClean_eq_pure]

private def spqrA1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).1
private def salt1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).2.1
private def pqm1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0CleanPure.spqr (randTerm 32 64)).2.2
private def stA1CleanPure : TRState := localEncState stA0CleanPure (randTerm 32 64)
private def msg1Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA0CleanPure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def m1Pure : DY.Bytes := localEncMsg stA0CleanPure (randTerm 32 64) salt1Pure (randTerm 31 32)

private def spqrA2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).1
private def salt2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).2.1
private def pqm2Pure : DY.Bytes := (DY.Spqr.spqrSend spqrA1Pure (randTerm 39 64)).2.2
private def stA2CleanPure : TRState := localEncState stA1CleanPure (randTerm 39 64)
private def msg2Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA1CleanPure (randTerm 39 64) salt2Pure (randTerm 38 32)
private def m2Pure : DY.Bytes := localEncMsg stA1CleanPure (randTerm 39 64) salt2Pure (randTerm 38 32)

private def spqrB0Pure : DY.Bytes := DY.Spqr.spqrInit oCleanPure.keys.pqr spqrB2A
private def spqrB3Pure : DY.Bytes := ({ st := spqrB0Pure, msg := pqm2Pure } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def spqrB4Pure : DY.Bytes := ({ st := spqrB3Pure, msg := pqm1Pure } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def rkB3Pure : DY.Bytes := (createChain stA0CleanPure.rk (DY.DiffieHellman.dhPk stA0CleanPure.dhs) dhsBClean).1
private def cksB3Pure : DY.Bytes := (createChain stA0CleanPure.rk (DY.DiffieHellman.dhPk stA0CleanPure.dhs) dhsBClean).2
private def stB3CleanPure : TRState :=
  { peer := "alice",
    myIk := stA0CleanPure.peerIk, peerIk := stA0CleanPure.myIk,
    rk := rkB3Pure, dhs := dhsBClean, cks := cksB3Pure,
    ns := 0, pn := 0, sid := stA0CleanPure.sid, initiator := false, rIdx := 2,
    recv := [{ ratchetKey := DY.DiffieHellman.dhPk stA0CleanPure.dhs,
               chainKey := stA2CleanPure.cks, index := 2, rIdx := 2 }],
    spqr := spqrB3Pure }
private def stB4CleanPure : TRState := { stB3CleanPure with spqr := spqrB4Pure }

private theorem pure_eqs :
    spqrA1Clean 64 = spqrA1Pure ∧
    salt1Clean 64 = salt1Pure ∧
    pqm1Clean 64 = pqm1Pure ∧
    stA1Clean 64 = stA1CleanPure ∧
    msg1Clean 64 = msg1Pure ∧
    m1Clean 64 = m1Pure ∧
    spqrA2Clean 64 64 = spqrA2Pure ∧
    salt2Clean 64 64 = salt2Pure ∧
    pqm2Clean 64 64 = pqm2Pure ∧
    stA2Clean 64 64 = stA2CleanPure ∧
    msg2Clean 64 64 = msg2Pure ∧
    m2Clean 64 64 = m2Pure ∧
    stB3Clean 64 64 = stB3CleanPure ∧
    stB4Clean 64 64 = stB4CleanPure := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold spqrA1Clean spqrA1Pure coins1Clean; rw [stA0Clean_eq_pure]
  · unfold salt1Clean salt1Pure coins1Clean; rw [stA0Clean_eq_pure]
  · unfold pqm1Clean pqm1Pure coins1Clean; rw [stA0Clean_eq_pure]
  · unfold stA1Clean stA1CleanPure coins1Clean; rw [stA0Clean_eq_pure]
  · unfold msg1Clean msg1Pure coins1Clean salt1Clean salt1Pure; rw [stA0Clean_eq_pure]
  · unfold m1Clean m1Pure coins1Clean salt1Clean salt1Pure; rw [stA0Clean_eq_pure]
  · unfold spqrA2Clean spqrA2Pure spqrA1Clean spqrA1Pure coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold salt2Clean salt2Pure spqrA1Clean spqrA1Pure coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold pqm2Clean pqm2Pure spqrA1Clean spqrA1Pure coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold stA2Clean stA2CleanPure stA1Clean stA1CleanPure coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold msg2Clean msg2Pure stA1Clean stA1CleanPure salt2Clean salt2Pure spqrA1Clean spqrA1Pure
      coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold m2Clean m2Pure stA1Clean stA1CleanPure salt2Clean salt2Pure spqrA1Clean spqrA1Pure
      coins1Clean coins2Clean; rw [stA0Clean_eq_pure]
  · unfold stB3Clean stB3CleanPure rkB3Clean rkB3Pure cksB3Clean cksB3Pure recvChainB3Clean
      spqrB3Clean spqrB3Pure spqrB0Clean spqrB0Pure stA2Clean stA2CleanPure stA1Clean stA1CleanPure
      pqm2Clean pqm2Pure spqrA1Clean spqrA1Pure coins1Clean coins2Clean
    rw [oClean_eq_pure, stA0Clean_eq_pure]
  · unfold stB4Clean stB4CleanPure stB3Clean stB3CleanPure rkB3Clean rkB3Pure cksB3Clean cksB3Pure
      recvChainB3Clean spqrB4Clean spqrB4Pure spqrB3Clean spqrB3Pure spqrB0Clean spqrB0Pure
      stA2Clean stA2CleanPure stA1Clean stA1CleanPure pqm1Clean pqm1Pure pqm2Clean pqm2Pure
      spqrA1Clean spqrA1Pure coins1Clean coins2Clean
    rw [oClean_eq_pure, stA0Clean_eq_pure]

/-- 5 DH secret keys appearing in Call 3 (`ev3`) clean terms (and Calls 4–5 when `¬ (dhsB ≤ dhsA)`). -/
@[expose] def dhKeysSkr5 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32]

/-- 6 DH secret keys appearing in Calls 4–5 (`c1`) clean terms when `dhsB ≤ dhsA`. -/
@[expose] def dhKeysSkr6 : List DY.Bytes :=
  dhKeysSkr5 ++ [dhsBClean]

private theorem dhFlipKeysOk_createChain_dhPk {P : DY.Bytes → Prop} {rk a b : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b)
    (ha_in : P a) (hb_in : P b) :
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).2 := by
  have hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk ha hb ha_in hb_in)
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem dhFlipKeysOk_agree_dhPk_of_not_le {P : DY.Bytes → Prop} {a b : DY.Bytes}
    (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b) (ha_in : P a) (hnle : ¬ (b ≤ a)) :
    DhFlipKeysOk P (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b) := by
  unfold DY.Libsignal.PQXDH.agree
  rw [x25519Key_dhPk_eq]
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
    DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hnle, ↓reduceIte]
  exact dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => ha_in, dhFlipKeysOk_dhPk.mpr hb, ha⟩

private theorem dhFlipKeysOk_createChain_dhPk_of_not_le {P : DY.Bytes → Prop} {rk a b : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b)
    (ha_in : P a) (hnle : ¬ (b ≤ a)) :
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    DhFlipKeysOk P (createChain rk (DY.DiffieHellman.dhPk a) b).2 := by
  have hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk_of_not_le ha hb ha_in hnle)
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem shiftTermOk_clean_bundle :
    ShiftTermOk oCleanPure.ek ∧ ShiftTermOk oCleanPure.ct ∧
    ShiftTermOk oCleanPure.keys.rk ∧ ShiftTermOk oCleanPure.keys.ck ∧ ShiftTermOk oCleanPure.keys.pqr ∧
    ShiftTermOk stA0CleanPure.myIk ∧ ShiftTermOk stA0CleanPure.peerIk ∧
    ShiftTermOk stA0CleanPure.rk ∧ ShiftTermOk stA0CleanPure.dhs ∧ ShiftTermOk stA0CleanPure.cks ∧
    ShiftTermOk stA0CleanPure.sid ∧ ShiftTermOk stA0CleanPure.spqr ∧
    ShiftTermOk spqrA1Pure ∧ ShiftTermOk salt1Pure ∧ ShiftTermOk pqm1Pure ∧
    ShiftTermOk spqrA2Pure ∧ ShiftTermOk salt2Pure ∧ ShiftTermOk pqm2Pure ∧
    ShiftTermOk (kdfCk stA0CleanPure.cks).2 ∧ ShiftTermOk stA1CleanPure.cks ∧
    ShiftTermOk (kdfCk stA1CleanPure.cks).2 ∧ ShiftTermOk stA2CleanPure.cks ∧
    ShiftTermOk msg1Pure.wire ∧ ShiftTermOk msg1Pure.ciphertext ∧ ShiftTermOk m1Pure ∧
    ShiftTermOk msg2Pure.wire ∧ ShiftTermOk msg2Pure.ciphertext ∧ ShiftTermOk m2Pure ∧
    ShiftTermOk rkB3Pure ∧ ShiftTermOk cksB3Pure ∧ ShiftTermOk spqrB3Pure ∧ ShiftTermOk spqrB4Pure ∧
    ShiftTermOk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).1 ∧
    ShiftTermOk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2 ∧
    ShiftTermOk (kdfCk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2).1 ∧
    ShiftTermOk (kdfCk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2).2 := by
  have hikA : ShiftTermOk ikASkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hikB : ShiftTermOk ikBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hspkB : ShiftTermOk spkBSkClean := shiftTermOk_randTerm_of_ok (by decide)
  have hr22 : ShiftTermOk (randTerm 22 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hr23 : ShiftTermOk (randTerm 23 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hdhsA : ShiftTermOk (randTerm 24 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hpt1 : ShiftTermOk (randTerm 31 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hc1 : ShiftTermOk (randTerm 32 64) := shiftTermOk_randTerm_of_ok (by decide)
  have hpt2 : ShiftTermOk (randTerm 38 32) := shiftTermOk_randTerm_of_ok (by decide)
  have hc2 : ShiftTermOk (randTerm 39 64) := shiftTermOk_randTerm_of_ok (by decide)
  have hdhsB : ShiftTermOk dhsBClean := shiftTermOk_randTerm_of_ok (by decide)
  have htr_ikA := (transparent_randTerm 0 32).mpr (by decide)
  have htr_ikB := (transparent_randTerm 5 32).mpr (by decide)
  have htr_spkB := (transparent_randTerm 10 32).mpr (by decide)
  have htr_r22 := (transparent_randTerm 22 32).mpr (by decide)
  have htr_dhsA := (transparent_randTerm 24 32).mpr (by decide)
  have htr_dhsB := (transparent_randTerm 45 32).mpr (by decide)
  have hpk_ikA := shiftTermOk_dhPk hikA
  have hpk_ikB := shiftTermOk_dhPk hikB
  have hpk_spkB := shiftTermOk_dhPk hspkB
  have hek := shiftTermOk_dhPk hr22
  have hpk_dhsA := shiftTermOk_dhPk hdhsA
  have hpqpk : ShiftTermOk pqpkBClean := shiftTermOk_kemPk_16
  have hct : ShiftTermOk oCleanPure.ct := shiftTermOk_kemEncap hpqpk hr23
  have hikm : ShiftTermOk (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
      (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
      (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32))
      none (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2) :=
    shiftTermOk_pqxdhIkm
      (shiftTermOk_agree_of_transparent hpk_spkB hikA (transparent_dhPk.mpr htr_spkB) htr_ikA)
      (shiftTermOk_agree_of_transparent hpk_ikB hr22 (transparent_dhPk.mpr htr_ikB) htr_r22)
      (shiftTermOk_agree_of_transparent hpk_spkB hr22 (transparent_dhPk.mpr htr_spkB) htr_r22)
      (fun _ h => nomatch h) (shiftTermOk_kemSS hpqpk hr23)
  have hkdf := shiftTermOk_pqxdhKdf hikm
  have hccA0 := shiftTermOk_createChain_of_transparent hkdf.1 hpk_spkB hdhsA
    (transparent_dhPk.mpr htr_spkB) htr_dhsA
  have hmyIk := shiftTermOk_serializedIk hpk_ikA
  have hpeerIk := shiftTermOk_serializedIk hpk_ikB
  have hsid := shiftTermOk_concat hpk_dhsA hkdf.1
  have hspqrA0 : ShiftTermOk stA0CleanPure.spqr := shiftTermOk_spqrInit hkdf.2.2 (shiftTermOk_lit _)
  have hsend1 := shiftTermOk_spqrSend hspqrA0 hc1
  have hsend2 := shiftTermOk_spqrSend hsend1.1 hc2
  have hkck1 := shiftTermOk_kdfCk hccA0.2
  have hkck2 := shiftTermOk_kdfCk hkck1.1
  have hmk1 := shiftTermOk_trMsgKeys hsend1.2.1 hkck1.2
  have hct1 : ShiftTermOk msg1Pure.ciphertext := shiftTermOk_sym hmk1.1 hmk1.2.2 hpt1
  have hwire1 : ShiftTermOk msg1Pure.wire :=
    shiftTermOk_trHonestWireMsg 0 0 hpk_dhsA hct1 hsend1.2.2
  have hmac1 : ShiftTermOk msg1Pure.mac := shiftTermOk_computeMac hmk1.2.1 hmyIk hpeerIk hwire1
  have hm1 : ShiftTermOk m1Pure := shiftTermOk_concat hwire1 hmac1
  have hmk2 := shiftTermOk_trMsgKeys hsend2.2.1 hkck2.2
  have hct2 : ShiftTermOk msg2Pure.ciphertext := shiftTermOk_sym hmk2.1 hmk2.2.2 hpt2
  have hwire2 : ShiftTermOk msg2Pure.wire :=
    shiftTermOk_trHonestWireMsg 1 0 hpk_dhsA hct2 hsend2.2.2
  have hmac2 : ShiftTermOk msg2Pure.mac := shiftTermOk_computeMac hmk2.2.1 hmyIk hpeerIk hwire2
  have hm2 : ShiftTermOk m2Pure := shiftTermOk_concat hwire2 hmac2
  have hccB3 := shiftTermOk_createChain_of_transparent hccA0.1 hpk_dhsA hdhsB
    (transparent_dhPk.mpr htr_dhsA) htr_dhsB
  have hspqrB0 : ShiftTermOk spqrB0Pure := shiftTermOk_spqrInit hkdf.2.2 (shiftTermOk_lit _)
  have hspqrB3 : ShiftTermOk spqrB3Pure := shiftTermOk_spqrRecvSt hspqrB0 hsend2.2.2
  have hspqrB4 : ShiftTermOk spqrB4Pure := shiftTermOk_spqrRecvSt hspqrB3 hsend1.2.2
  have hccSelfA := shiftTermOk_createChain_of_transparent hccA0.1 hpk_dhsA hdhsA
    (transparent_dhPk.mpr htr_dhsA) htr_dhsA
  have hkckSelfA := shiftTermOk_kdfCk hccSelfA.2
  exact ⟨hek, hct, hkdf.1, hkdf.2.1, hkdf.2.2, hmyIk, hpeerIk, hccA0.1, hdhsA, hccA0.2,
    hsid, hspqrA0, hsend1.1, hsend1.2.1, hsend1.2.2, hsend2.1, hsend2.2.1, hsend2.2.2,
    hkck1.2, hkck1.1, hkck2.2, hkck2.1, hwire1, hct1, hm1, hwire2, hct2, hm2,
    hccB3.1, hccB3.2, hspqrB3, hspqrB4, hccSelfA.1, hccSelfA.2, hkckSelfA.1, hkckSelfA.2⟩

private theorem dhFlipKeysOk5_clean_bundle :
    let P := (· ∈ dhKeysSkr5)
    DhFlipKeysOk P oCleanPure.ek ∧ DhFlipKeysOk P oCleanPure.ct ∧
    DhFlipKeysOk P oCleanPure.keys.rk ∧ DhFlipKeysOk P oCleanPure.keys.ck ∧ DhFlipKeysOk P oCleanPure.keys.pqr ∧
    DhFlipKeysOk P stA0CleanPure.myIk ∧ DhFlipKeysOk P stA0CleanPure.peerIk ∧
    DhFlipKeysOk P stA0CleanPure.rk ∧ DhFlipKeysOk P stA0CleanPure.dhs ∧ DhFlipKeysOk P stA0CleanPure.cks ∧
    DhFlipKeysOk P stA0CleanPure.sid ∧ DhFlipKeysOk P stA0CleanPure.spqr ∧
    DhFlipKeysOk P spqrA1Pure ∧ DhFlipKeysOk P salt1Pure ∧ DhFlipKeysOk P pqm1Pure ∧
    DhFlipKeysOk P spqrA2Pure ∧ DhFlipKeysOk P salt2Pure ∧ DhFlipKeysOk P pqm2Pure ∧
    DhFlipKeysOk P (kdfCk stA0CleanPure.cks).2 ∧ DhFlipKeysOk P stA1CleanPure.cks ∧
    DhFlipKeysOk P (kdfCk stA1CleanPure.cks).2 ∧ DhFlipKeysOk P stA2CleanPure.cks ∧
    DhFlipKeysOk P msg1Pure.wire ∧ DhFlipKeysOk P msg1Pure.ciphertext ∧ DhFlipKeysOk P m1Pure ∧
    DhFlipKeysOk P msg2Pure.wire ∧ DhFlipKeysOk P msg2Pure.ciphertext ∧ DhFlipKeysOk P m2Pure ∧
    DhFlipKeysOk P spqrB3Pure ∧ DhFlipKeysOk P spqrB4Pure ∧
    DhFlipKeysOk P (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).1 ∧
    DhFlipKeysOk P (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2 ∧
    DhFlipKeysOk P (kdfCk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2).1 ∧
    DhFlipKeysOk P (kdfCk (createChain stA0CleanPure.rk msg1Pure.ratchetKey stA0CleanPure.dhs).2).2 := by
  let P := (· ∈ dhKeysSkr5)
  have hin_ikA : P ikASkClean := by simp [P, dhKeysSkr5]
  have hin_ikB : P ikBSkClean := by simp [P, dhKeysSkr5]
  have hin_spkB : P spkBSkClean := by simp [P, dhKeysSkr5]
  have hin_r22 : P (randTerm 22 32) := by simp [P, dhKeysSkr5]
  have hin_dhsA : P (randTerm 24 32) := by simp [P, dhKeysSkr5]
  have hikA := dhFlipKeysOk_randTerm P 0 32
  have hikB := dhFlipKeysOk_randTerm P 5 32
  have hspkB := dhFlipKeysOk_randTerm P 10 32
  have hpqskB := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hdhsA := dhFlipKeysOk_randTerm P 24 32
  have hpt1 := dhFlipKeysOk_randTerm P 31 32
  have hc1 := dhFlipKeysOk_randTerm P 32 64
  have hpt2 := dhFlipKeysOk_randTerm P 38 32
  have hc2 := dhFlipKeysOk_randTerm P 39 64
  have hpk_ikA := dhFlipKeysOk_dhPk.mpr hikA
  have hpk_ikB := dhFlipKeysOk_dhPk.mpr hikB
  have hpk_spkB := dhFlipKeysOk_dhPk.mpr hspkB
  have hek := dhFlipKeysOk_dhPk.mpr hr22
  have hpk_dhsA := dhFlipKeysOk_dhPk.mpr hdhsA
  have hpqpk := dhFlipKeysOk_kemPk.mpr hpqskB
  have hct : DhFlipKeysOk P oCleanPure.ct :=
    (dhFlipKeysOk_kemEncap (x := { pk := pqpkBClean, entropy := randTerm 23 32 })).mpr ⟨hpqpk, hr23⟩
  have hss : DhFlipKeysOk P (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 :=
    (dhFlipKeysOk_kemSS (x := { pk := pqpkBClean, entropy := randTerm 23 32 })).mpr ⟨hpqpk, hr23⟩
  have hikm : DhFlipKeysOk P (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
      (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm 22 32))
      (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm 22 32))
      none (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2) :=
    dhFlipKeysOk_pqxdhIkm
      (dhFlipKeysOk_agree_dhPk hspkB hikA hin_spkB hin_ikA)
      (dhFlipKeysOk_agree_dhPk hikB hr22 hin_ikB hin_r22)
      (dhFlipKeysOk_agree_dhPk hspkB hr22 hin_spkB hin_r22)
      (fun _ h => nomatch h) hss
  have hkdf := dhFlipKeysOk_pqxdhKdf hikm
  have hccA0 := dhFlipKeysOk_createChain_dhPk hkdf.1 hspkB hdhsA hin_spkB hin_dhsA
  have hmyIk := dhFlipKeysOk_serializedIk hpk_ikA
  have hpeerIk := dhFlipKeysOk_serializedIk hpk_ikB
  have hsid := dhFlipKeysOk_concat.mpr ⟨hpk_dhsA, hkdf.1⟩
  have hspqrA0 : DhFlipKeysOk P stA0CleanPure.spqr :=
    (dhFlipKeysOk_spqrInit (x := { authKey := oCleanPure.keys.pqr, params := spqrA2B })).mpr
      ⟨hkdf.2.2, dhFlipKeysOk_lit P _⟩
  have hsend1 := dhFlipKeysOk_spqrSend hspqrA0 hc1
  have hsend2 := dhFlipKeysOk_spqrSend hsend1.1 hc2
  have hkck1 := dhFlipKeysOk_kdfCk hccA0.2
  have hkck2 := dhFlipKeysOk_kdfCk hkck1.1
  have hmk1 := dhFlipKeysOk_trMsgKeys hsend1.2.1 hkck1.2
  have hct1 : DhFlipKeysOk P msg1Pure.ciphertext := dhFlipKeysOk_sym.mpr ⟨hmk1.1, hmk1.2.2, hpt1⟩
  have hwire1 : DhFlipKeysOk P msg1Pure.wire :=
    dhFlipKeysOk_trHonestWireMsg 0 0 hpk_dhsA hct1 hsend1.2.2
  have hmac1 : DhFlipKeysOk P msg1Pure.mac := dhFlipKeysOk_computeMac hmk1.2.1 hmyIk hpeerIk hwire1
  have hm1 : DhFlipKeysOk P m1Pure := dhFlipKeysOk_concat.mpr ⟨hwire1, hmac1⟩
  have hmk2 := dhFlipKeysOk_trMsgKeys hsend2.2.1 hkck2.2
  have hct2 : DhFlipKeysOk P msg2Pure.ciphertext := dhFlipKeysOk_sym.mpr ⟨hmk2.1, hmk2.2.2, hpt2⟩
  have hwire2 : DhFlipKeysOk P msg2Pure.wire :=
    dhFlipKeysOk_trHonestWireMsg 1 0 hpk_dhsA hct2 hsend2.2.2
  have hmac2 : DhFlipKeysOk P msg2Pure.mac := dhFlipKeysOk_computeMac hmk2.2.1 hmyIk hpeerIk hwire2
  have hm2 : DhFlipKeysOk P m2Pure := dhFlipKeysOk_concat.mpr ⟨hwire2, hmac2⟩
  have hspqrB0 : DhFlipKeysOk P spqrB0Pure :=
    (dhFlipKeysOk_spqrInit (x := { authKey := oCleanPure.keys.pqr, params := spqrB2A })).mpr
      ⟨hkdf.2.2, dhFlipKeysOk_lit P _⟩
  have hspqrB3 : DhFlipKeysOk P spqrB3Pure :=
    (dhFlipKeysOk_spqrRecvSt (x := { st := spqrB0Pure, msg := pqm2Pure })).mpr ⟨hspqrB0, hsend2.2.2⟩
  have hspqrB4 : DhFlipKeysOk P spqrB4Pure :=
    (dhFlipKeysOk_spqrRecvSt (x := { st := spqrB3Pure, msg := pqm1Pure })).mpr ⟨hspqrB3, hsend1.2.2⟩
  have hccSelfA := dhFlipKeysOk_createChain_dhPk hccA0.1 hdhsA hdhsA hin_dhsA hin_dhsA
  have hkckSelfA := dhFlipKeysOk_kdfCk hccSelfA.2
  exact ⟨hek, hct, hkdf.1, hkdf.2.1, hkdf.2.2, hmyIk, hpeerIk, hccA0.1, hdhsA, hccA0.2,
    hsid, hspqrA0, hsend1.1, hsend1.2.1, hsend1.2.2, hsend2.1, hsend2.2.1, hsend2.2.2,
    hkck1.2, hkck1.1, hkck2.2, hkck2.1, hwire1, hct1, hm1, hwire2, hct2, hm2,
    hspqrB3, hspqrB4, hccSelfA.1, hccSelfA.2, hkckSelfA.1, hkckSelfA.2⟩

theorem shiftTermOk_ek : ShiftTermOk oClean.ek := by
  rw [oClean_eq_pure]; exact shiftTermOk_clean_bundle.1

theorem shiftTermOk_ct : ShiftTermOk oClean.ct := by
  rw [oClean_eq_pure]; exact shiftTermOk_clean_bundle.2.1

theorem shiftTermOk_m1 : ShiftTermOk (m1Clean 64) := by
  rw [pure_eqs.2.2.2.2.2.1]; exact shiftTermOk_clean_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem shiftTermOk_m2 : ShiftTermOk (m2Clean 64 64) := by
  rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.1]
  exact shiftTermOk_clean_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem shiftTermOk_sends_clean :
    ∀ u ∈ [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64], ShiftTermOk u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shiftTermOk_ek
  · exact shiftTermOk_ct
  · exact shiftTermOk_m1
  · exact shiftTermOk_ek
  · exact shiftTermOk_ct
  · exact shiftTermOk_m2

theorem dhFlipKeysOk5_sends_clean :
    ∀ u ∈ [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64],
      DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  obtain ⟨hek, hct, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm1,
    _, _, hm2, _⟩ := dhFlipKeysOk5_clean_bundle
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [oClean_eq_pure]; exact hek
  · rw [oClean_eq_pure]; exact hct
  · rw [pure_eqs.2.2.2.2.2.1]; exact hm1
  · rw [oClean_eq_pure]; exact hek
  · rw [oClean_eq_pure]; exact hct
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm2

theorem shiftTermOk_pts_clean :
    ∀ u ∈ ([randTerm 31 32, randTerm 38 32] : List DY.Bytes), ShiftTermOk u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact shiftTermOk_randTerm_of_ok (by decide)

theorem dhFlipKeysOk5_pts_clean :
    ∀ u ∈ ([randTerm 31 32, randTerm 38 32] : List DY.Bytes), DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact dhFlipKeysOk_randTerm _ 31 32
  · exact dhFlipKeysOk_randTerm _ 38 32

theorem dhFlipKeysOk6_of_5 {t : DY.Bytes} (h : DhFlipKeysOk (· ∈ dhKeysSkr5) t) :
    DhFlipKeysOk (· ∈ dhKeysSkr6) t :=
  dhFlipKeysOk_mono (fun _ hx => List.mem_append_left _ hx) h

theorem shiftTermOk_proxyRoots_all
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r := by
  obtain ⟨_, _, _, hck1, _, hmyIk, hpeerIk, hrkA0, hdhsA, hcksA0, hsid, hspqrA0, hspqrA1, _, _,
    hspqrA2, _, _, _, hcksA1, _, hcksA2, _, _, _, _, _, _, hrkB3, hcksB3, hspqrB3, hspqrB4, _⟩ :=
    shiftTermOk_clean_bundle
  have hspk : ShiftTermOk oCleanPure.spk := shiftTermOk_dhPk (shiftTermOk_randTerm_of_ok (by decide))
  have hpkDhsA : ShiftTermOk (DY.DiffieHellman.dhPk stA0CleanPure.dhs) := shiftTermOk_dhPk hdhsA
  have hdhsB : ShiftTermOk dhsBClean := shiftTermOk_randTerm_of_ok (by decide)
  rcases hls with rfl | rfl | rfl | rfl | rfl
  · rw [stA0Clean_eq_pure]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA0 hsid hspqrA0 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩
  · rw [pure_eqs.2.2.2.1]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA1 hsid hspqrA1 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA2 hsid hspqrA2 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    refine shiftTermOk_trStateProxyRoots _ hpeerIk hmyIk hrkB3 hdhsB hcksB3 hsid hspqrB3 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, hcksA2⟩
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine shiftTermOk_trStateProxyRoots _ hpeerIk hmyIk hrkB3 hdhsB hcksB3 hsid hspqrB4 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, hcksA2⟩

theorem dhFlipKeysOk5_proxyRoots_a
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr5) r := by
  obtain ⟨_, _, _, hck1, _, hmyIk, hpeerIk, hrkA0, hdhsA, hcksA0, hsid, hspqrA0, hspqrA1, _, _,
    hspqrA2, _, _, _, hcksA1, _, hcksA2, _, _, _, _, _, _, _, _, _⟩ := dhFlipKeysOk5_clean_bundle
  have hspk : DhFlipKeysOk (· ∈ dhKeysSkr5) oCleanPure.spk :=
    dhFlipKeysOk_dhPk.mpr (dhFlipKeysOk_randTerm _ 10 32)
  rcases hls with rfl | rfl | rfl
  · rw [stA0Clean_eq_pure]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA0 hsid hspqrA0 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩
  · rw [pure_eqs.2.2.2.1]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA1 hsid hspqrA1 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrkA0 hdhsA hcksA2 hsid hspqrA2 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck1⟩

theorem dhFlipKeysOk5_proxyRoots_all_of_not_le
    (hnle : ¬ (dhsBClean ≤ stA0Clean.dhs))
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr5) r := by
  rcases hls with h0 | h1 | h2 | rfl | rfl
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inl h0)
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inl h1))
  · exact dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inr h2))
  · obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, hrkA0, hdhsA, _, hsid, _, _, _, _, _, _, _, _, _, _,
      hcksA2, _, _, _, _, _, _, hspqrB3, _, _⟩ := dhFlipKeysOk5_clean_bundle
    have hnle' : ¬ (dhsBClean ≤ stA0CleanPure.dhs) := by rw [← stA0Clean_eq_pure]; exact hnle
    have hccB3 := dhFlipKeysOk_createChain_dhPk_of_not_le hrkA0 hdhsA
      (dhFlipKeysOk_randTerm _ 45 32) (by simp [dhKeysSkr5, stA0CleanPure]) hnle'
    have hpkDhsA : DhFlipKeysOk (· ∈ dhKeysSkr5) (DY.DiffieHellman.dhPk stA0CleanPure.dhs) :=
      dhFlipKeysOk_dhPk.mpr hdhsA
    rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    refine dhFlipKeysOk_trStateProxyRoots _ hpeerIk hmyIk hccB3.1 (dhFlipKeysOk_randTerm _ 45 32)
      hccB3.2 hsid hspqrB3 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, hcksA2⟩
  · obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, hrkA0, hdhsA, _, hsid, _, _, _, _, _, _, _, _, _, _,
      hcksA2, _, _, _, _, _, _, _, hspqrB4, _⟩ := dhFlipKeysOk5_clean_bundle
    have hnle' : ¬ (dhsBClean ≤ stA0CleanPure.dhs) := by rw [← stA0Clean_eq_pure]; exact hnle
    have hccB3 := dhFlipKeysOk_createChain_dhPk_of_not_le hrkA0 hdhsA
      (dhFlipKeysOk_randTerm _ 45 32) (by simp [dhKeysSkr5, stA0CleanPure]) hnle'
    have hpkDhsA : DhFlipKeysOk (· ∈ dhKeysSkr5) (DY.DiffieHellman.dhPk stA0CleanPure.dhs) :=
      dhFlipKeysOk_dhPk.mpr hdhsA
    rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine dhFlipKeysOk_trStateProxyRoots _ hpeerIk hmyIk hccB3.1 (dhFlipKeysOk_randTerm _ 45 32)
      hccB3.2 hsid hspqrB4 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, hcksA2⟩

theorem dhFlipKeysOk6_proxyRoots_all
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysSkr6) r := by
  rcases hls with h0 | h1 | h2 | rfl | rfl
  · intro r hr; exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inl h0) r hr)
  · intro r hr; exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inl h1)) r hr)
  · intro r hr; exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_proxyRoots_a (Or.inr (Or.inr h2)) r hr)
  · obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, hrkA0, hdhsA, _, hsid, _, _, _, _, _, _, _, _, _, _,
      hcksA2, _, _, _, _, _, _, hspqrB3, _, _⟩ := dhFlipKeysOk5_clean_bundle
    have hccB3 := dhFlipKeysOk_createChain_dhPk (dhFlipKeysOk6_of_5 hrkA0)
      (dhFlipKeysOk6_of_5 hdhsA) (dhFlipKeysOk_randTerm _ 45 32)
      (by simp [dhKeysSkr6, dhKeysSkr5, stA0CleanPure]) (by simp [dhKeysSkr6, dhsBClean])
    have hpkDhsA : DhFlipKeysOk (· ∈ dhKeysSkr6) (DY.DiffieHellman.dhPk stA0CleanPure.dhs) :=
      dhFlipKeysOk_dhPk.mpr (dhFlipKeysOk6_of_5 hdhsA)
    rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1]
    refine dhFlipKeysOk_trStateProxyRoots _ (dhFlipKeysOk6_of_5 hpeerIk)
      (dhFlipKeysOk6_of_5 hmyIk) hccB3.1 (dhFlipKeysOk_randTerm _ 45 32)
      hccB3.2 (dhFlipKeysOk6_of_5 hsid) (dhFlipKeysOk6_of_5 hspqrB3) ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, dhFlipKeysOk6_of_5 hcksA2⟩
  · obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, hrkA0, hdhsA, _, hsid, _, _, _, _, _, _, _, _, _, _,
      hcksA2, _, _, _, _, _, _, _, hspqrB4, _⟩ := dhFlipKeysOk5_clean_bundle
    have hccB3 := dhFlipKeysOk_createChain_dhPk (dhFlipKeysOk6_of_5 hrkA0)
      (dhFlipKeysOk6_of_5 hdhsA) (dhFlipKeysOk_randTerm _ 45 32)
      (by simp [dhKeysSkr6, dhKeysSkr5, stA0CleanPure]) (by simp [dhKeysSkr6, dhsBClean])
    have hpkDhsA : DhFlipKeysOk (· ∈ dhKeysSkr6) (DY.DiffieHellman.dhPk stA0CleanPure.dhs) :=
      dhFlipKeysOk_dhPk.mpr (dhFlipKeysOk6_of_5 hdhsA)
    rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine dhFlipKeysOk_trStateProxyRoots _ (dhFlipKeysOk6_of_5 hpeerIk)
      (dhFlipKeysOk6_of_5 hmyIk) hccB3.1 (dhFlipKeysOk_randTerm _ 45 32)
      hccB3.2 (dhFlipKeysOk6_of_5 hsid) (dhFlipKeysOk6_of_5 hspqrB4) ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpkDhsA, dhFlipKeysOk6_of_5 hcksA2⟩

/-! ## 3. `bobTrials` & `whisperTrials` Exact Shapes + `ShiftTermOk` / `DhFlipKeysOk` -/

theorem bobTrials_c2_eq_skr {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∃ os, bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
      [{ peerIk := stA0Clean.myIk,
         myIk := stA0Clean.peerIk,
         extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                   stA0Clean.cks, (stA2Clean 64 64).cks,
                   (kdfCk stA0Clean.cks).2],
         ownSalts := os,
         seed? := some (kdfCk (stA1Clean 64).cks).2 }] := by
  rw [bobTrials_eq_of_parties hp.ha hp.hb hp.hopk tr _ _ _ (by decide)]
  have hp_pre : p_c2.preKeyId = none := by decide
  have hikA : r0.ikAPubTerm = ikAPkClean := by
    unfold ProtocolSetup.ikAPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBPub : r0.ikBPubTerm = ikBPkClean := by
    unfold ProtocolSetup.ikBPubTerm; simp [setupPublic, setupSent_r0_eq]
  have hikBSec : r0.ikBSecTerm = ikBSkClean := by
    unfold ProtocolSetup.ikBSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hspkSec : r0.spkSecTerm = spkBSkClean := by
    unfold ProtocolSetup.spkSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hpqskSec : r0.pqskSecTerm = pqskBClean := by
    unfold ProtocolSetup.pqskSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl
  have hkeys :
      (let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskBClean oClean.ct)).getD
        (DY.PQKem.kemRejKey pqskBClean oClean.ct)
       DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
         (DY.Libsignal.PQXDH.agree ikAPkClean spkBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek ikBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek spkBSkClean)
         none ss)) = oClean.keys := by
    have hba := Symbolic.Proofs.Tests.Shared.Composed.Runs.bobAgreement_honest ikASkClean
      (randTerm 22 32) ikBSkClean spkBSkClean pqskBClean (randTerm 23 32)
    have hlen := setupTrace_r0_len
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut; dsimp only; rw [hlen]
    unfold DY.Libsignal.PQXDH.bobAgreement at hba
    exact Option.some.inj hba
  have hcc :
      (createChain oClean.keys.rk (msg2Clean 64 64).ratchetKey spkBSkClean).2 = stA0Clean.cks := by
    change (createChain oClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) spkBSkClean).2 =
      stA0Clean.cks
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
    rfl
  have hguard :
      (!(decide (DY.X25519.leValue (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) <
            DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) &&
          !DY.Libsignal.PQXDH.x25519LowOrder oClean.ek &&
          decide ((msg2Clean 64 64).version = messageVersion) &&
          !DY.X25519.isLowOrderKey (p_c2.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) &&
          !DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey &&
          (none : Option DY.Bytes).all fun s => !DY.Libsignal.PQXDH.opkUsedB tr r0.bob (DY.DiffieHellman.dhPk s))) =
        false := by
    have hlow_ek : DY.Libsignal.PQXDH.x25519LowOrder oClean.ek = false := by
      unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
      dsimp only; rw [setupTrace_r0_len]
      exact x25519LowOrder_dhPk_false (randTerm 22 32)
    have hlow_rk : DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey = false :=
      x25519LowOrder_dhPk_false stA0Clean.dhs
    have hver : (msg2Clean 64 64).version = messageVersion := rfl
    rw [hlow_ek, hlow_rk, hver]
    dsimp only [Option.all]
    decide +kernel
  have hp_idx : DY.Libsignal.PQXDH.Refinement.preKeySpqrIndex p_c2 = 2 := by decide +kernel
  obtain ⟨st_own, ownKey, hown⟩ : ∃ st_own ownKey,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (msg2Clean 64 64).pqRatchet 2 = some (st_own, ownKey) := by
    change ∃ st_own ownKey,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A)
        (pqm2Clean 64 64) 2 = some (st_own, ownKey)
    unfold DY.Spqr.spqrRecv pqm2Clean spqrB2A DY.Spqr.spqrInit
    rw [spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? (DY.Spqr.encodeSpqrDirectionParams .b2a) = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
        DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes,
        DY.Literal.CanMkLiteral.literalToBytes, _root_.DY.BytesView.view_pack,
        DY.Spqr.Direction.toByte]
    rw [hdir]
    exact ⟨_, _, rfl⟩
  have hcons :
      DY.Libsignal.TripleRatchet.consumeMessageKey
        { ratchetKey := (msg2Clean 64 64).ratchetKey, chainKey := stA0Clean.cks, index := 0, rIdx := 2 }
        (msg2Clean 64 64).counter =
      some ((kdfCk (stA1Clean 64).cks).2, recvChainB3Clean 64 64) := rfl
  refine ⟨[ownKey], ?_⟩
  unfold bobTrials
  rw [hp_pre, hikA, hikBPub, hikBSec, hspkSec, hpqskSec]
  dsimp only [Option.map]
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hkeys, hcc, hp_idx, hcons, hown]
  rfl

theorem shiftTermOk_newTerms_ev3 {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      ShiftTermOk u := by
  obtain ⟨hek, hct, hrk1, hck1, hpqr1, hmyIk, hpeerIk, _, _, hcksA0, _, _, _, hsalt1, _, _,
    hsalt2, _, hseed1, _, hseed2, hcksA2, _, _, _, hwire2, hct2, hm2, _⟩ := shiftTermOk_clean_bundle
  intro u hu
  obtain ⟨os, hbt⟩ := bobTrials_c2_eq_skr (tr := tr) hp
  rw [hbt] at hu
  simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | ht
  · rw [oClean_eq_pure]; exact hek
  · rw [oClean_eq_pure]; exact hct
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm2
  · refine shiftTermOk_trialTerms ?_ ?_ ?_ ?_ ?_ ?_ ?_ u ht
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact shiftTermOk_lit _
      · rw [pure_eqs.2.1]; exact hsalt1
      · rw [pure_eqs.2.2.2.2.2.2.2.1]; exact hsalt2
    · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.1]; exact hwire2
    · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.1]; exact hct2
    · rw [stA0Clean_eq_pure]; exact hmyIk
    · rw [stA0Clean_eq_pure]; exact hpeerIk
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [oClean_eq_pure]; exact hrk1
      · rw [oClean_eq_pure]; exact hck1
      · rw [oClean_eq_pure]; exact hpqr1
      · rw [stA0Clean_eq_pure]; exact hcksA0
      · rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]; exact hcksA2
      · rw [stA0Clean_eq_pure]; exact hseed1
    · intro sd hsd; injection hsd with hsd; subst hsd
      rw [pure_eqs.2.2.2.1]; exact hseed2

theorem dhFlipKeysOk5_newTerms_ev3 {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    ∀ u ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  obtain ⟨hek, hct, hrk1, hck1, hpqr1, hmyIk, hpeerIk, _, _, hcksA0, _, _, _, hsalt1, _, _,
    hsalt2, _, hseed1, _, hseed2, hcksA2, _, _, _, hwire2, hct2, hm2, _⟩ := dhFlipKeysOk5_clean_bundle
  intro u hu
  obtain ⟨os, hbt⟩ := bobTrials_c2_eq_skr (tr := tr) hp
  rw [hbt] at hu
  simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | ht
  · rw [oClean_eq_pure]; exact hek
  · rw [oClean_eq_pure]; exact hct
  · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm2
  · refine dhFlipKeysOk_trialTerms ?_ ?_ ?_ ?_ ?_ ?_ ?_ u ht
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact dhFlipKeysOk_lit _ _
      · rw [pure_eqs.2.1]; exact hsalt1
      · rw [pure_eqs.2.2.2.2.2.2.2.1]; exact hsalt2
    · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.1]; exact hwire2
    · rw [pure_eqs.2.2.2.2.2.2.2.2.2.2.1]; exact hct2
    · rw [stA0Clean_eq_pure]; exact hmyIk
    · rw [stA0Clean_eq_pure]; exact hpeerIk
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [oClean_eq_pure]; exact hrk1
      · rw [oClean_eq_pure]; exact hck1
      · rw [oClean_eq_pure]; exact hpqr1
      · rw [stA0Clean_eq_pure]; exact hcksA0
      · rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]; exact hcksA2
      · rw [stA0Clean_eq_pure]; exact hseed1
    · intro sd hsd; injection hsd with hsd; subst hsd
      rw [pure_eqs.2.2.2.1]; exact hseed2

private theorem whisperTrials_c1_cases {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ∀ ctx ∈ whisperTrials interp r S (gClean g) tr (msg1Clean 64),
      (ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
       (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                     (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
        ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
       ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2) ∨
      (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.seed? = none) ∨
      (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
       ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (msg1Clean 64).ratchetKey = dagBytes 73 := hb.dhsAPk.1
  have hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠
        gamma interp S (gClean g) (msg1Clean 64).ratchetKey := by
    rw [hγ_spk, hγ_dhs]; decide +kernel
  have hspk_ne_dhs : oClean.spk ≠ (msg1Clean 64).ratchetKey :=
    fun h => hspk_ne_dhs_γ (congrArg _ h)
  have hlow : DY.X25519.x25519LowOrder (msg1Clean 64).ratchetKey = false :=
    x25519LowOrder_dhPk_false stA0Clean.dhs
  have hfindA0 : DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv
      (msg1Clean 64).ratchetKey = none := by
    simp [stA0Clean, localAliceStartState, DY.Libsignal.TripleRatchet.findRecvChain, hspk_ne_dhs]
  have hfiltA0 : (stA0Clean.toDRState.recv.filter fun c =>
      decide (gamma interp S (gClean g) c.ratchetKey =
        gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := by
    simp [stA0Clean, localAliceStartState, hspk_ne_dhs_γ]
  have hhalfA0 : DY.Libsignal.TripleRatchet.recvHalfStep stA0Clean.toDRState
      (msg1Clean 64).ratchetKey =
      some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
            { ratchetKey := (msg1Clean 64).ratchetKey,
              chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
              index := 0, rIdx := stA0Clean.rIdx + 2 }) := by
    unfold DY.Libsignal.TripleRatchet.recvHalfStep; rw [hlow]; rfl
  intro ctx hctx
  have hver : (msg1Clean 64).version = messageVersion := rfl
  have hcnt0 : (msg1Clean 64).counter = 0 := rfl
  unfold whisperTrials at hctx
  rw [availableStates_eq_of_parties hp.ha hp.hb hp.hopk] at hctx
  simp only [hver, ↓reduceIte, List.mem_flatMap] at hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := hctx
  rcases List.mem_append.mp hctx_st with hchain | hsk_mem
  · rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · rw [hfiltA0, hfindA0, hhalfA0] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfilt1 : ((stA1Clean 64).toDRState.recv.filter fun c =>
          decide (gamma interp S (gClean g) c.ratchetKey =
            gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
      have hfind1 : DY.Libsignal.TripleRatchet.findRecvChain (stA1Clean 64).recv
          (msg1Clean 64).ratchetKey = none := hfindA0
      have hhalf1 : DY.Libsignal.TripleRatchet.recvHalfStep (stA1Clean 64).toDRState
          (msg1Clean 64).ratchetKey =
          some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                { ratchetKey := (msg1Clean 64).ratchetKey,
                  chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                  index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
      rw [hfilt1, hfind1, hhalf1] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfilt2 : ((stA2Clean 64 64).toDRState.recv.filter fun c =>
          decide (gamma interp S (gClean g) c.ratchetKey =
            gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := hfiltA0
      have hfind2 : DY.Libsignal.TripleRatchet.findRecvChain (stA2Clean 64 64).recv
          (msg1Clean 64).ratchetKey = none := hfindA0
      have hhalf2 : DY.Libsignal.TripleRatchet.recvHalfStep (stA2Clean 64 64).toDRState
          (msg1Clean 64).ratchetKey =
          some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                { ratchetKey := (msg1Clean 64).ratchetKey,
                  chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                  index := 0, rIdx := stA0Clean.rIdx + 2 }) := hhalfA0
      rw [hfilt2, hfind2, hhalf2] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl⟩
    · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB3Clean 64 64).recv
          (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
        simp [stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · simp at hchain
    · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB4Clean 64 64).recv
          (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
        simp [stB4Clean, stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · simp at hchain
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hsk_mem
    have hi_lt : i < tr.length := List.mem_range.mp hi_mem
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        obtain ⟨rfl, rfl, rfl⟩ := hsk i hi_lt s pk n seed rIdx srcIdx hev
        dsimp only at hi_eq
        split at hi_eq
        · rename_i hcond
          injection hi_eq with hctx_eq; subst hctx_eq
          rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
          · have hc1 := hcond.1
            change (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true at hc1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 := hcond.1
            change (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true at hc1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 := hcond.1
            change (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true at hc1
            rw [hfindA0] at hc1; cases hc1
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
        · cases hi_eq
      | _ => cases hi_eq

theorem shiftTermOk_newTerms_c1 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ∀ u ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      ShiftTermOk u := by
  obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, _, _, _, _, _, _, hsalt1, _, _, hsalt2, _, hseed1, _, _,
    hcksA2, hwire1, hct1, hm1, _, _, _, _, _, _, _, hselfARk, hselfACkr, hselfACk1, hselfASeed⟩ :=
    shiftTermOk_clean_bundle
  have hsalts : ∀ s ∈ [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64], ShiftTermOk s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact shiftTermOk_lit _
    · rw [pure_eqs.2.1]; exact hsalt1
    · rw [pure_eqs.2.2.2.2.2.2.2.1]; exact hsalt2
  have hcases := whisperTrials_c1_cases hc hReal hSpqr hp hsetup havail hsk
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hfm
  · rw [pure_eqs.2.2.2.2.2.1]; exact hm1
  · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hfm
    rcases hcases ctx hctx with
      ⟨hpIk, hmIk, hextra, hseed⟩ | ⟨hextra, hseed⟩ | ⟨hpIk, hmIk, hextra, hseed⟩
    · refine shiftTermOk_trialTerms hsalts (by rw [pure_eqs.2.2.2.2.1]; exact hwire1)
        (by rw [pure_eqs.2.2.2.2.1]; exact hct1)
        (by rw [hpIk, stA0Clean_eq_pure]; exact hpeerIk)
        (by rw [hmIk, stA0Clean_eq_pure]; exact hmyIk) ?_ ?_ u hu_ctx
      · intro e he
        rcases hextra with he1 | he2
        · rw [he1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]
          · exact hselfARk
          · exact hselfACkr
          · exact hselfACk1
        · rw [he2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]
          · exact hselfACkr
          · exact hselfACk1
      · intro sd hsd; rw [hseed] at hsd; injection hsd with hsd; subst hsd
        rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]; exact hselfASeed
    · unfold trialTerms at hu_ctx
      rw [hextra, hseed] at hu_ctx
      simp only [List.append_nil, List.mem_singleton] at hu_ctx
      subst hu_ctx; rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]; exact hcksA2
    · refine shiftTermOk_trialTerms hsalts (by rw [pure_eqs.2.2.2.2.1]; exact hwire1)
        (by rw [pure_eqs.2.2.2.2.1]; exact hct1)
        (by rw [hpIk, stA0Clean_eq_pure]; exact hmyIk)
        (by rw [hmIk, stA0Clean_eq_pure]; exact hpeerIk)
        (by intro e he; rw [hextra] at he; cases he)
        (by intro sd hsd; rw [hseed] at hsd; injection hsd with hsd; subst hsd
            rw [stA0Clean_eq_pure]; exact hseed1)
        u hu_ctx

theorem dhFlipKeysOk5_newTerms_c1 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ∀ u ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      DhFlipKeysOk (· ∈ dhKeysSkr5) u := by
  obtain ⟨_, _, _, _, _, hmyIk, hpeerIk, _, _, _, _, _, _, hsalt1, _, _, hsalt2, _, hseed1, _, _,
    hcksA2, hwire1, hct1, hm1, _, _, _, _, _, hselfARk, hselfACkr, hselfACk1, hselfASeed⟩ :=
    dhFlipKeysOk5_clean_bundle
  have hsalts : ∀ s ∈ [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64],
      DhFlipKeysOk (· ∈ dhKeysSkr5) s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dhFlipKeysOk_lit _ _
    · rw [pure_eqs.2.1]; exact hsalt1
    · rw [pure_eqs.2.2.2.2.2.2.2.1]; exact hsalt2
  have hcases := whisperTrials_c1_cases hc hReal hSpqr hp hsetup havail hsk
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hfm
  · rw [pure_eqs.2.2.2.2.2.1]; exact hm1
  · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hfm
    rcases hcases ctx hctx with
      ⟨hpIk, hmIk, hextra, hseed⟩ | ⟨hextra, hseed⟩ | ⟨hpIk, hmIk, hextra, hseed⟩
    · refine dhFlipKeysOk_trialTerms hsalts (by rw [pure_eqs.2.2.2.2.1]; exact hwire1)
        (by rw [pure_eqs.2.2.2.2.1]; exact hct1)
        (by rw [hpIk, stA0Clean_eq_pure]; exact hpeerIk)
        (by rw [hmIk, stA0Clean_eq_pure]; exact hmyIk) ?_ ?_ u hu_ctx
      · intro e he
        rcases hextra with he1 | he2
        · rw [he1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]
          · exact hselfARk
          · exact hselfACkr
          · exact hselfACk1
        · rw [he2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]
          · exact hselfACkr
          · exact hselfACk1
      · intro sd hsd; rw [hseed] at hsd; injection hsd with hsd; subst hsd
        rw [stA0Clean_eq_pure, pure_eqs.2.2.2.2.1]; exact hselfASeed
    · unfold trialTerms at hu_ctx
      rw [hextra, hseed] at hu_ctx
      simp only [List.append_nil, List.mem_singleton] at hu_ctx
      subst hu_ctx; rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]; exact hcksA2
    · refine dhFlipKeysOk_trialTerms hsalts (by rw [pure_eqs.2.2.2.2.1]; exact hwire1)
        (by rw [pure_eqs.2.2.2.2.1]; exact hct1)
        (by rw [hpIk, stA0Clean_eq_pure]; exact hmyIk)
        (by rw [hmIk, stA0Clean_eq_pure]; exact hpeerIk)
        (by intro e he; rw [hextra] at he; cases he)
        (by intro sd hsd; rw [hseed] at hsd; injection hsd with hsd; subst hsd
            rw [stA0Clean_eq_pure]; exact hseed1)
        u hu_ctx

/-! ## 4. Kernel-Certified `ExtraLeavesDisjoint` via `SafeMemoReal` -/

set_option maxRecDepth 400000 in
private theorem skr_extra_disjoint_fast :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
       shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
         (shiftExtraLeavesKg
           ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by
  rfl_kernel

private theorem skr_extra_disjoint_bool :
    shiftExtraLeavesDisjointBool cleanMasterCsLit [[0x01#8, 0x00#8]]
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := skr_extra_disjoint_fast
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem skr_extra_len8_fast :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
       (shiftExtraLeavesKg
         ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false).all
         (fun e => decide (8 ≤ e.2.2.length))) = true := by
  rfl_kernel

private theorem skr_extra_len8_bool :
    (shiftExtraLeavesKg keygenSetup false).all (fun e => decide (8 ≤ e.2.2.length)) = true := by
  have h := skr_extra_len8_fast
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem skr_pt1_in_master :
    cleanMasterCsLit.any (fun c => c.ai && (c.bytes == bs_pt1)) = true := by
  rfl_kernel

private theorem skr_pt2_in_master :
    cleanMasterCsLit.any (fun c => c.ai && (c.bytes == bs_pt2)) = true := by
  rfl_kernel

private theorem anchor_has_suffix_0100 (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hls : ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
           ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
           ls = ⟨"bob", stB4Clean 64 64⟩) :
    List.IsSuffix [0x01#8, 0x00#8]
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) := by
  have htail_sfx : ∀ (c : RecvChain),
      (c.index = 0 ∨ c.index = 1 ∨ c.index = 2) → (c.rIdx = 1 ∨ c.rIdx = 2) →
      List.IsSuffix [0x01#8, 0x00#8] (gamma interp S g (recvTailTerm c)) := by
    intro c hi hr
    obtain ⟨bu, _, _, hser_u⟩ := uint32_serialize_singleton_head c.index hi
    obtain ⟨bT, _, hbT_eq, hser_T⟩ := bool_serialize_singleton_head true
    obtain ⟨bF, _, hbF_eq, hser_F⟩ := bool_serialize_singleton_head false
    have hγT : gamma interp S g (DY.Literal.literalToBytes bT) = [0x01#8] := by
      rw [gamma_literalToBytes_eq, hbT_eq]; rfl
    have hγF : gamma interp S g (DY.Literal.literalToBytes bF) = [0x00#8] := by
      rw [gamma_literalToBytes_eq, hbF_eq]; rfl
    have hγE : gamma interp S g (Comparse.BytesLike.empty : DY.Bytes) = [] := by
      change gamma interp S g (DY.Literal.literalToBytes ByteArray.empty) = []
      rw [gamma_literalToBytes_eq]; rfl
    unfold recvTailTerm
    rcases hr with hr1 | hr2
    · rw [hser_u, hr1, slowNat_serialize_succ 0, slowNat_serialize_zero, hser_T, hser_F]
      simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil,
        gamma_concat, hγT, hγF, hγE, List.append_nil]
      exact ⟨gamma interp S g (DY.Literal.literalToBytes bu), by simp⟩
    · rw [hser_u, hr2, slowNat_serialize_succ 1, slowNat_serialize_succ 0, slowNat_serialize_zero,
        hser_T, hser_F]
      simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil,
        gamma_concat, hγT, hγF, hγE, List.append_nil]
      exact ⟨gamma interp S g (DY.Literal.literalToBytes bu) ++ [0x01#8], by simp [List.append_assoc]⟩
  rcases hls with rfl | rfl | rfl | rfl | rfl
  · refine List.IsSuffix.trans (htail_sfx _ (Or.inl rfl) (Or.inl rfl)) (List.suffix_append _ _)
  · refine List.IsSuffix.trans (htail_sfx _ (Or.inl rfl) (Or.inl rfl)) (List.suffix_append _ _)
  · refine List.IsSuffix.trans (htail_sfx _ (Or.inl rfl) (Or.inl rfl)) (List.suffix_append _ _)
  · refine List.IsSuffix.trans (htail_sfx _ (Or.inr (Or.inr rfl)) (Or.inr rfl)) (List.suffix_append _ _)
  · refine List.IsSuffix.trans (htail_sfx _ (Or.inr (Or.inr rfl)) (Or.inr rfl)) (List.suffix_append _ _)

private def SafeBytesEntry (shapeFn : Nat → DY.Bytes) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  SafeEntryReal cleanPts shapeFn cleanMasterCs x ∨
  (∃ c ∈ cleanMasterCsLit, c.bytes = x.2.2 ∧ (assumedInjective x.1 = true → c.ai = true) ∧
    (c.shapeTag = 0 ∨ 36 ≤ c.shapeTag))

private def SafeBytesMemo (shapeFn : Nat → DY.Bytes) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, SafeBytesEntry shapeFn x

private theorem safeBytes_of_safeMemoReal {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t : DY.Bytes}
    (h : SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t) :
    SafeBytesMemo (cleanShapeFn interp S g) interp S (gClean g) t :=
  fun x hx => Or.inl (h x hx)

private theorem mem_headLits_cleanMasterCsLit {c : CandEntry}
    (h : c ∈ [mkNai bs_zero32, mkNai bs_disc, mkNai pqxdhLblFast, mkNai wrLblFast,
              mkNai wmkLblFast, mkNai spqrA2BBytes, mkNai spqrB2ABytes,
              mkNai spqrIdx1Bytes, mkNai spqrIdx2Bytes,
              mkNai (pqxdhLblFast ++ [0x01#8]), mkNai (pqxdhLblFast ++ [0x02#8]),
              mkNai (pqxdhLblFast ++ [0x03#8]), mkNai (wrLblFast ++ [0x01#8]),
              mkNai (wrLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x01#8]),
              mkNai (wmkLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x03#8])]) :
    c ∈ cleanMasterCsLit := by
  unfold cleanMasterCsLit
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))

private theorem safeBytes_lit {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ba : ByteArray} {bs : HwBytes}
    (hγ : gamma interp S g (DY.Literal.literalToBytes ba) = bs)
    (hcov : bs.length < 8 ∨ ∃ c ∈ cleanMasterCsLit, c.bytes = bs ∧ c.shapeTag = 0) :
    SafeBytesMemo shapeFn interp S g (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  have hb : DY.Libsignal.Composed.Refinement.ofByteArray ba = bs := by
    rw [← gamma_literalToBytes_eq interp S g ba]; exact hγ
  rw [hb]
  rcases hcov with hlt | ⟨c, hc, hcb, htag0⟩
  · exact Or.inl (Or.inr (Or.inl ⟨Symbolic.BugInjection.Proofs.RealPrims.NoCollision.assumedInjective_lit ba, Or.inl hlt⟩))
  · exact Or.inr ⟨c, hc, hcb, (fun h => by
      rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.assumedInjective_lit] at h; cases h),
      Or.inl htag0⟩

private theorem safeBytes_concat {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes} {bsA bsB : HwBytes}
    (ha : gamma interp S g a = bsA) (hb : gamma interp S g b = bsB)
    (hsa : SafeBytesMemo shapeFn interp S g a) (hsb : SafeBytesMemo shapeFn interp S g b)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bsA ++ bsB ∧ c.shapeTag = 0) :
    SafeBytesMemo shapeFn interp S g (DY.Concat.concat a b) := by
  intro x hx
  rw [gamma'_concat] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · obtain ⟨c, hc, hcb, htag0⟩ := hmem
    refine Or.inr ⟨c, hc, ?_, (fun h => by
      rw [Symbolic.BugInjection.Proofs.RealPrims.NoCollision.assumedInjective_concat] at h; cases h),
      Or.inl htag0⟩
    rw [hcb]; change bsA ++ bsB = gamma interp S g a ++ gamma interp S g b; rw [ha, hb]
  · exact hsa x hxa
  · exact hsb x hxb

private theorem safeBytes_kdf {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes} {bsA bsB bsOut : HwBytes}
    (hReal : RealPrimsMatch interp)
    (ha : gamma interp S g a = bsA) (hb : gamma interp S g b = bsB)
    (hsa : SafeBytesMemo shapeFn interp S g a) (hsb : SafeBytesMemo shapeFn interp S g b)
    (hout : hmacSha256Fast bsA bsB = bsOut)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bsOut ∧ c.ai = true ∧ 36 ≤ c.shapeTag) :
    gamma interp S g (DY.KdfExtract.kdfExtract a b) = bsOut ∧
    SafeBytesMemo shapeFn interp S g (DY.KdfExtract.kdfExtract a b) := by
  have hk := gamma'_kdfExtract_real S g hReal a b
  have hγ : gamma interp S g (DY.KdfExtract.kdfExtract a b) = bsOut := by
    unfold gamma; rw [hk]; dsimp only [DY.Libsignal.Composed.Refinement.node]
    rw [← gamma, ← gamma, ha, hb, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rw [hk] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · obtain ⟨c, hc, hcb, hai, hge36⟩ := hmem
    refine Or.inr ⟨c, hc, ?_, fun _ => hai, Or.inr hge36⟩
    rw [hcb]; change bsOut = hmacSha256Fast (gamma interp S g a) (gamma interp S g b)
    rw [ha, hb, hout]
  · exact hsa x hxa
  · exact hsb x hxb

private theorem safeBytes_trunc8 {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a : DY.Bytes} {bsA : HwBytes}
    (ha : gamma interp S g a = bsA) (hsa : SafeBytesMemo shapeFn interp S g a)
    (hmem : ∃ c ∈ cleanMasterCsLit, c.bytes = bsA.take 8 ∧ c.ai = true ∧ 36 ≤ c.shapeTag) :
    SafeBytesMemo shapeFn interp S g (DY.Trunc.trunc8 a) := by
  intro x hx
  rw [gamma'_trunc8] at hx
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hx
  rcases hx with rfl | hxa
  · obtain ⟨c, hc, hcb, hai, hge36⟩ := hmem
    refine Or.inr ⟨c, hc, ?_, fun _ => hai, Or.inr hge36⟩
    rw [hcb]; change bsA.take 8 = (gamma interp S g a).take 8; rw [ha]
  · exact hsa x hxa

private theorem safeBytes_symDec {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k iv ct pt : DY.Bytes}
    (hct : SafeBytesMemo shapeFn interp S g ct)
    (hdec : DY.SymEnc.symDec k iv ct = some pt) :
    SafeBytesMemo shapeFn interp S g pt := by
  have hview : ct = DY.SymEnc.symEnc k iv pt := by
    unfold DY.SymEnc.symDec at hdec
    dsimp only [DY.SymEnc.instCanSymEncBytes] at hdec
    cases hv : ct.view? DY.SymEnc.Enc.SubF with
    | none => rw [hv] at hdec; cases hdec
    | some e =>
      rw [hv] at hdec; dsimp only at hdec
      split at hdec
      · rename_i hcond
        injection hdec with hpt; subst hpt
        have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
        rw [hv] at hp
        rcases hcond with ⟨hk, hiv⟩
        cases e; dsimp only at hk hiv hp; subst hk; subst hiv; exact hp.symm
      · cases hdec
  rw [hview] at hct
  intro x hx
  apply hct x
  unfold gamma' at hx ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
  simp only [DY.Libsignal.Composed.Refinement.concretizeSym, DY.Libsignal.Composed.Refinement.node,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hx))

private theorem wmk_lit_bytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    gamma interp S g (lit "WhisperMessageKeys") = wmkLblFast := by
  unfold lit; rw [gamma_literalToBytes_eq, toUTF8_eq_utf8Encode]; decide +kernel

private theorem safeBytes_trialGroup {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hsalt : gamma interp S g salt = bsSalt) (hssalt : SafeBytesMemo shapeFn interp S g salt)
    (hseed : gamma interp S g seed = bsSeed) (hsseed : SafeBytesMemo shapeFn interp S g seed)
    (ha : gamma interp S g a = bsA) (hsa : SafeBytesMemo shapeFn interp S g a)
    (hb : gamma interp S g b = bsB) (hsb : SafeBytesMemo shapeFn interp S g b)
    (hw : gamma interp S g w = bsW) (hsw : SafeBytesMemo shapeFn interp S g w)
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac)
    (hsub : ∀ c ∈ tgLit base macBase prk ck mk iv fmac bsA bsB bsW, c ∈ cleanMasterCsLit)
    (hbase36 : 36 ≤ base := by decide) (hmac36 : 36 ≤ macBase := by decide) :
    SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).cipherKey ∧
    SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).macKey ∧
    SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).iv ∧
    SafeBytesMemo shapeFn interp S g (computeMac (trMsgKeys salt seed).macKey a b w) := by
  have hwmk_g : gamma interp S g (lit "WhisperMessageKeys") = wmkLblFast := wmk_lit_bytes interp S g
  have hwmk_s : SafeBytesMemo shapeFn interp S g (lit "WhisperMessageKeys") :=
    safeBytes_lit hwmk_g (Or.inr ⟨mkNai wmkLblFast, mem_headLits_cleanMasterCsLit (by simp), rfl, rfl⟩)
  have hb1_g : gamma interp S g (litByte 1) = [0x01#8] := gamma_litByte_eq interp S g 1
  have hb2_g : gamma interp S g (litByte 2) = [0x02#8] := gamma_litByte_eq interp S g 2
  have hb3_g : gamma interp S g (litByte 3) = [0x03#8] := gamma_litByte_eq interp S g 3
  have hb1_s : SafeBytesMemo shapeFn interp S g (litByte 1) := safeBytes_lit hb1_g (Or.inl (by decide))
  have hb2_s : SafeBytesMemo shapeFn interp S g (litByte 2) := safeBytes_lit hb2_g (Or.inl (by decide))
  have hb3_s : SafeBytesMemo shapeFn interp S g (litByte 3) := safeBytes_lit hb3_g (Or.inl (by decide))
  have hw1_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
      wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1_g]
  have hw2_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
      wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2_g]
  have hw3_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
      wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3_g]
  have hw1_s := safeBytes_concat hwmk_g hb1_g hwmk_s hb1_s
    ⟨mkNai (wmkLblFast ++ [0x01#8]), mem_headLits_cleanMasterCsLit (by simp), rfl, rfl⟩
  have hw2_s := safeBytes_concat hwmk_g hb2_g hwmk_s hb2_s
    ⟨mkNai (wmkLblFast ++ [0x02#8]), mem_headLits_cleanMasterCsLit (by simp), rfl, rfl⟩
  have hw3_s := safeBytes_concat hwmk_g hb3_g hwmk_s hb3_s
    ⟨mkNai (wmkLblFast ++ [0x03#8]), mem_headLits_cleanMasterCsLit (by simp), rfl, rfl⟩
  unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hkdfBlock2
    DY.Libsignal.TripleRatchet.hkdfBlock3 computeMac DY.Libsignal.TripleRatchet.hmac
  dsimp only
  have ⟨hprk_g, hprk_s⟩ := safeBytes_kdf hReal hsalt hseed hssalt hsseed hprk
    ⟨mkAi base prk, hsub _ (by unfold tgLit; simp), rfl, rfl, hbase36⟩
  have ⟨hck_g, hck_s⟩ := safeBytes_kdf hReal hprk_g hw1_g hprk_s hw1_s hck
    ⟨mkAi (base + 1) ck, hsub _ (by unfold tgLit; simp), rfl, rfl, by dsimp [mkAi]; omega⟩
  have hcc2_g : gamma interp S g
      (DY.Concat.concat
        (DY.KdfExtract.kdfExtract (DY.KdfExtract.kdfExtract salt seed)
          (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))) =
      ck ++ (wmkLblFast ++ [0x02#8]) := by
    rw [gamma_concat, hck_g, hw2_g]
  have hcc2_s := safeBytes_concat hck_g hw2_g hck_s hw2_s
    ⟨mkNai (ck ++ (wmkLblFast ++ [0x02#8])), hsub _ (by unfold tgLit; simp), rfl, rfl⟩
  have ⟨hmk_g, hmk_s⟩ := safeBytes_kdf hReal hprk_g hcc2_g hprk_s hcc2_s hmk
    ⟨mkAi (base + 2) mk, hsub _ (by unfold tgLit; simp), rfl, rfl, by dsimp [mkAi]; omega⟩
  have hcc3_g : gamma interp S g
      (DY.Concat.concat
        (DY.KdfExtract.kdfExtract (DY.KdfExtract.kdfExtract salt seed)
          (DY.Concat.concat
            (DY.KdfExtract.kdfExtract (DY.KdfExtract.kdfExtract salt seed)
              (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
            (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3))) =
      mk ++ (wmkLblFast ++ [0x03#8]) := by
    rw [gamma_concat, hmk_g, hw3_g]
  have hcc3_s := safeBytes_concat hmk_g hw3_g hmk_s hw3_s
    ⟨mkNai (mk ++ (wmkLblFast ++ [0x03#8])), hsub _ (by unfold tgLit; simp), rfl, rfl⟩
  have ⟨_, hiv_s⟩ := safeBytes_kdf hReal hprk_g hcc3_g hprk_s hcc3_s hiv
    ⟨mkAi (base + 3) iv, hsub _ (by unfold tgLit; simp), rfl, rfl, by dsimp [mkAi]; omega⟩
  have hbw_g : gamma interp S g (DY.Concat.concat b w) = bsB ++ bsW := by
    rw [gamma_concat, hb, hw]
  have hbw_s := safeBytes_concat hb hw hsb hsw
    ⟨mkNai (bsB ++ bsW), hsub _ (by unfold tgLit; simp), rfl, rfl⟩
  have habw_g : gamma interp S g (DY.Concat.concat a (DY.Concat.concat b w)) = bsA ++ (bsB ++ bsW) := by
    rw [gamma_concat, ha, hbw_g]
  have habw_s := safeBytes_concat ha hbw_g hsa hbw_s
    ⟨mkNai (bsA ++ (bsB ++ bsW)), hsub _ (by unfold tgLit; simp), rfl, rfl⟩
  have ⟨hfmac_g, hfmac_s⟩ := safeBytes_kdf hReal hmk_g habw_g hmk_s habw_s hfmac
    ⟨mkAi macBase fmac, hsub _ (by unfold tgLit; simp), rfl, rfl, hmac36⟩
  have hmac_s := safeBytes_trunc8 hfmac_g hfmac_s
    ⟨mkAi (macBase + 1) (fmac.take 8), hsub _ (by unfold tgLit; simp), rfl, rfl, by dsimp [mkAi]; omega⟩
  exact ⟨hck_s, hmk_s, hiv_s, hmac_s⟩

private theorem safeBytes_trialTerms {shapeFn : Nat → DY.Bytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeBytesMemo shapeFn interp S g t)
    (hct : SafeBytesMemo shapeFn interp S g msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).cipherKey ∧
      SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).macKey ∧
      SafeBytesMemo shapeFn interp S g (trMsgKeys salt seed).iv ∧
      SafeBytesMemo shapeFn interp S g (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeBytesMemo shapeFn interp S g t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hextra t ht
  · cases hs : ctx.seed? with
    | none => rw [hs] at ht; cases ht
    | some seed =>
      rw [hs] at ht
      obtain ⟨salt, hsalt, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
      rcases List.mem_append.mp ht with ht | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac_ok
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey
            (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht; simp only [Option.toList] at ht
          rcases List.mem_singleton.mp ht with rfl
          exact safeBytes_symDec hct hdec

private theorem seed_gammas_clean {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    gamma interp S (gClean g) (kdfCk stA0Clean.cks).2 = lit_seed1 ∧
    gamma interp S (gClean g) (kdfCk (stA1Clean 64).cks).2 = lit_seed2 ∧
    gamma interp S (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 =
      lit_selfASeed := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hlen := setupTrace_r0_len
  have hγ_ikA : gamma interp S (gClean g) ikASkClean = setup.aliceId := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), gClean_σ_lt22 g (by decide),
      hsetup.1 (0, 32) (by rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq]; simp)]
    have h0 := hp.hsec0
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h0
    rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at h0
    exact h0
  have hγ_ikB : gamma interp S (gClean g) ikBSkClean = setup.bobId := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), gClean_σ_lt22 g (by decide),
      hsetup.1 (5, 32) (by rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq]; simp)]
    have h1 := hp.hsec1
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h1
    rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at h1
    exact h1
  have hγ_spk : gamma interp S (gClean g) spkBSkClean = setup.spk := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), gClean_σ_lt22 g (by decide),
      hsetup.1 (10, 32) (by rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq]; simp)]
    have h2 := hp.hsec2
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h2
    rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at h2
    exact h2
  have hγ_ikAPk : gamma interp S (gClean g) ikAPkClean = lit_ikAPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikA]; decide +kernel), hγ_ikA, cert_ikAPk]
  have hγ_ikBPk : gamma interp S (gClean g) ikBPkClean = lit_ikBPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikB]; decide +kernel), hγ_ikB, cert_ikBPk]
  have hγ_spkPk : gamma interp S (gClean g) spkBPkClean = lit_spkBPk :=
    hb.spkBPk.1.trans lit_spkBPk_eq_dag.symm
  have hγ_ekSk : gamma interp S (gClean g) (randTerm 22 32) = dagBytes 67 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_ent : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_dhsSk : gamma interp S (gClean g) (randTerm 24 32) = dagBytes 72 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_dhsPk : gamma interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 24 32)) = lit_dhsAPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_dhsSk]; decide +kernel), hγ_dhsSk, cert_dhsAPk]
  have hγ_pqpk : gamma interp S (gClean g) pqpkBClean = setup.kyberPk := by
    have h6 := hsetup.2.1 r.pqpkPubTerm (by simp)
    unfold ProtocolSetup.pqpkPubTerm at h6
    rw [hp.hpqpkPub, setupPublic_eq_of_fits hp 6, setupPublic_r0_6] at h6
    have heq : gamma interp S (gClean g) pqpkBClean = gamma interp S g pqpkBClean := by
      unfold gamma gamma' pqpkBClean pqskBClean
      change ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean g))).bytes =
        ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) _,
          DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) _]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
        DY.Libsignal.Composed.Refinement.opaqueNode]
      have hr16 : gamma interp S (gClean g) (randTerm 16 64) = gamma interp S g (randTerm 16 64) := by
        rw [gamma_randTerm_nz interp S (gClean g) (by decide),
            gamma_randTerm_nz interp S g (by decide), gClean_σ_lt22 g (by decide)]
      change S.kemPk (gamma interp S (gClean g) (randTerm 16 64)) =
        S.kemPk (gamma interp S g (randTerm 16 64))
      rw [hr16]
    rw [heq, h6]
  have hγ_kemSs : gamma interp S (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 =
      dagBytes 71 :=
    congrArg ConcretizedTerm.bytes (gamma'_kemEncap_snd_real S (gClean g) hReal
      (pk := pqpkBClean) (e := randTerm 23 32)
      (by rw [hγ_pqpk]; decide +kernel) (by rw [hγ_ent]; decide +kernel)
      (by rw [hγ_pqpk, hγ_ent]; exact cert_kyber_enc))
  have hγ_dh1 : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean ikASkClean) = lit_dh1 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ikA]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_ikA, hγ_spk, cert_spkBPk, cert_dh1]
  have hγ_dh2 : gamma interp S (gClean g) (DY.X25519.agree ikBPkClean (randTerm 22 32)) = lit_dh2 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ekSk]; decide +kernel)
      (by rw [hγ_ikB]; decide +kernel), hγ_ekSk, hγ_ikB, cert_ikBPk, cert_dh2]
  have hγ_dh3 : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean (randTerm 22 32)) = lit_dh3 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ekSk]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_ekSk, hγ_spk, cert_spkBPk, cert_dh3]
  have hγ_pqLbl : gamma interp S (gClean g) DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit
    rw [gamma_literalToBytes_eq, toUTF8_eq_utf8Encode]; decide +kernel
  have hγ_wrLbl : gamma interp S (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, toUTF8_eq_utf8Encode]; decide +kernel
  have hγ_zero : gamma interp S (gClean g) DY.Libsignal.TripleRatchet.zeroSalt =
      List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.TripleRatchet.zeroSalt; rw [gamma_literalToBytes_eq]; decide +kernel
  have hγ_disc : gamma interp S (gClean g) DY.Libsignal.PQXDH.discontinuity =
      List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq]; decide +kernel
  have hb1 : gamma interp S (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp S (gClean g) 1
  have hb2 : gamma interp S (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp S (gClean g) 2
  have hγ_keysRk : gamma interp S (gClean g) oClean.keys.rk = lit_keysRk := by
    unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut Symbolic.Swarm.COMPOSED.CompTrace.mkRand
      DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf DY.Libsignal.PQXDH.pqxdhIkm
    dsimp only [DY.Libsignal.PQXDH.agree, DY.Libsignal.TripleRatchet.hkdfBlock1]
    rw [hlen]
    change gamma interp S (gClean g)
      (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
          (DY.Concat.concat DY.Libsignal.PQXDH.discontinuity
            (DY.Concat.concat (DY.X25519.agree spkBPkClean ikASkClean)
              (DY.Concat.concat (DY.X25519.agree ikBPkClean (randTerm 22 32))
                (DY.Concat.concat (DY.X25519.agree spkBPkClean (randTerm 22 32))
                  (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)))))
        (DY.Concat.concat DY.Libsignal.PQXDH.pqxdhLabel (litByte 1))) = lit_keysRk
    rw [gamma_hmac_real S (gClean g) hReal, gamma_hmac_real S (gClean g) hReal,
        gamma_concat, gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hγ_zero, hγ_disc, hγ_dh1, hγ_dh2, hγ_dh3, hγ_kemSs, cert_pqPrk,
        hb1, hγ_pqLbl, cert_keysRk]
  have hγ_dhInit : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean (randTerm 24 32)) = lit_dhInit := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_dhsSk]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_dhsSk, hγ_spk, cert_spkBPk, cert_dhInit]
  have hγ_stA0Rk : gamma interp S (gClean g) stA0Clean.rk = lit_stA0Rk := by
    unfold stA0Clean localAliceStartState createChain DY.Libsignal.TripleRatchet.kdfRk
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock1]
    rw [hlen, show oClean.spk = spkBPkClean from by
          unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; rfl]
    rw [gamma_hmac_real S (gClean g) hReal, gamma_hmac_real S (gClean g) hReal,
        gamma_concat, hγ_keysRk, hγ_dhInit, cert_stA0Prk, hγ_wrLbl, hb1, cert_stA0Rk]
  have hγ_stA0Cks : gamma interp S (gClean g) stA0Clean.cks = lit_stA0Cks := by
    unfold stA0Clean localAliceStartState createChain DY.Libsignal.TripleRatchet.kdfRk
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1]
    rw [hlen, show oClean.spk = spkBPkClean from by
          unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; rfl]
    rw [gamma_hmac_real S (gClean g) hReal, gamma_hmac_real S (gClean g) hReal,
        gamma_concat, gamma_concat, gamma_hmac_real S (gClean g) hReal,
        gamma_hmac_real S (gClean g) hReal, gamma_concat,
        hγ_keysRk, hγ_dhInit, cert_stA0Prk, hγ_wrLbl, hb1,
        hb2, cert_stA0Rk, cert_stA0Cks]
  have hγ_seed1 : gamma interp S (gClean g) (kdfCk stA0Clean.cks).2 = lit_seed1 := by
    unfold kdfCk
    dsimp only
    rw [gamma_hmac_real S (gClean g) hReal, hγ_stA0Cks, hb1, cert_seed1]
  have hγ_stA1Cks : gamma interp S (gClean g) (stA1Clean 64).cks = lit_stA1Cks := by
    unfold stA1Clean localEncState kdfCk
    dsimp only
    rw [gamma_hmac_real S (gClean g) hReal, hγ_stA0Cks, hb2, cert_stA1Cks]
  have hγ_seed2 : gamma interp S (gClean g) (kdfCk (stA1Clean 64).cks).2 = lit_seed2 := by
    unfold kdfCk
    dsimp only
    rw [gamma_hmac_real S (gClean g) hReal, hγ_stA1Cks, hb1, cert_seed2]
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by
    unfold stA0Clean localAliceStartState; dsimp only; rw [hlen]
  have hγ_dhSelfA : gamma interp S (gClean g)
      (DY.X25519.agree (msg1Clean 64).ratchetKey stA0Clean.dhs) = lit_dhSelfA := by
    change gamma interp S (gClean g) (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs) = _
    rw [hdhsA_eq, gamma_agree_dhPk_real S (gClean g) hc hReal
      (by rw [hγ_dhsSk]; decide +kernel) (by rw [hγ_dhsSk]; decide +kernel),
      hγ_dhsSk, cert_dhsAPk, cert_dhSelfA]
  have hγ_selfASeed : gamma interp S (gClean g)
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 =
      lit_selfASeed := by
    unfold kdfCk createChain DY.Libsignal.TripleRatchet.kdfRk
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1]
    rw [gamma_hmac_real S (gClean g) hReal, gamma_hmac_real S (gClean g) hReal,
        gamma_hmac_real S (gClean g) hReal, gamma_concat, gamma_concat,
        gamma_hmac_real S (gClean g) hReal, gamma_hmac_real S (gClean g) hReal, gamma_concat,
        hγ_stA0Rk, hγ_dhSelfA, cert_selfAPrk, hγ_wrLbl, hb1, hb2,
        cert_selfARk, cert_selfACkr, cert_selfASeed]
  exact ⟨hγ_seed1, hγ_seed2, hγ_selfASeed⟩

private theorem extraLeavesDisjoint_of_safeBytes
    {shapeFn : Nat → DY.Bytes} {interp' : ExternInterpretation} {r0 : ProtocolSetup}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {tr0 : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 : List DY.Bytes}
    (hPref : ∀ t ∈ prefixTerms r0 tr0 vis0, SafeBytesMemo shapeFn interp' S0 (gClean g) t)
    (hNew : ∀ t ∈ newTerms0, SafeBytesMemo shapeFn interp' S0 (gClean g) t)
    (hPt1 : gamma interp' S0 (gClean g) (randTerm 31 32) = bs_pt1)
    (hPt2 : gamma interp' S0 (gClean g) (randTerm 38 32) = bs_pt2)
    (hSts : ∀ ls ∈ storedStates r0 tr0,
      List.IsSuffix [0x01#8, 0x00#8]
        (gamma interp' S0 (gClean g) (stateAnchorPair ls).1 ++
         gamma interp' S0 (gClean g) (stateAnchorPair ls).2)) :
    ExtraLeavesDisjoint interp' r0 S0 (gClean g) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) := by
  have hb := skr_extra_disjoint_bool
  have hlen8 := skr_extra_len8_bool
  unfold shiftExtraLeavesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hb
  have h_e_len8 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, 8 ≤ e.2.2.length := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp hlen8 e he)
  have h_e_ne_c : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, ∀ c ∈ cleanMasterCsLit, e.2.2 ≠ c.bytes :=
    fun e he c hc => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) c hc)
  have h_e_no_0100 : ∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix [0x01#8, 0x00#8] e.2.2 := by
    intro e he hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) [0x01#8, 0x00#8] (by simp)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  have h_c_inj : ∀ c ∈ cleanMasterCsLit, c.ai = true →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 c.bytes) ∧
      (¬ List.IsSuffix [0x01#8, 0x00#8] c.bytes) ∧
      c.bytes.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc hai
    have h1 := List.all_eq_true.mp hInjEx c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 [0x01#8, 0x00#8] (by simp)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he y hy
    have hsb : SafeBytesEntry shapeFn y := by
      rcases List.mem_append.mp hy with h1 | h2
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp h1; exact hPref t ht y hmy
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp h2; exact hNew t ht y hmy
    rcases hsb with hreal | ⟨c, hc, hcb, _⟩
    · rcases hreal with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc, hcov⟩
      · have := h_e_len8 e he; intro heq; rw [heq] at this; omega
      · have := h_e_len8 e he; intro heq; rw [heq] at this; omega
      · intro heq; rw [← heq] at hsfx; exact h_e_no_0100 e he hsfx
      · rw [cleanMasterCs_eq_lit] at hc; rw [← hcov.1]; exact h_e_ne_c e he c hc
    · rw [← hcb]; exact h_e_ne_c e he c hc
  · intro e he ls hls hsub
    exact h_e_no_0100 e he (List.IsSuffix.trans (hSts ls hls) hsub)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
      exact absurd hdrop h
  · intro e he
    have h1 := List.all_eq_true.mp hExLit e he
    simp only [Bool.and_eq_true] at h1
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    have hsb := hNew t ht y hmy
    have hcov_c : ∃ c ∈ cleanMasterCsLit, c.bytes = y.2.2 ∧ c.ai = true := by
      rcases hsb with hreal | ⟨c, hc, hcb, hai, _⟩
      · rcases hreal with ⟨hpt, _⟩ | ⟨hnai, _⟩ | ⟨c, hc, hcov⟩
        · have hyb : y.2.2 = gamma interp' S0 (gClean g) y.1 :=
            (memo_entry_inv interp' S0 (gClean g) t y.1 y.2.1 y.2.2 hmy).1
          simp only [cleanPts, List.mem_cons, List.not_mem_nil, or_false] at hpt
          rcases hpt with h31 | h38
          · rw [h31, hPt1] at hyb
            obtain ⟨c, hc, hcond⟩ := List.any_eq_true.mp skr_pt1_in_master
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨c, hc, hcond.2.trans hyb.symm, hcond.1⟩
          · rw [h38, hPt2] at hyb
            obtain ⟨c, hc, hcond⟩ := List.any_eq_true.mp skr_pt2_in_master
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨c, hc, hcond.2.trans hyb.symm, hcond.1⟩
        · rw [hnai] at hinj; cases hinj
        · rw [cleanMasterCs_eq_lit] at hc
          exact ⟨c, hc, hcov.1, hcov.2.1 hinj⟩
      · exact ⟨c, hc, hcb, hai hinj⟩
    obtain ⟨c, hc, hcb, hai⟩ := hcov_c
    obtain ⟨hno_e, hno_0100, hne1, hne_name⟩ := h_c_inj c hc hai
    rw [← hcb]
    exact ⟨hno_e, fun ls hls hsub => hno_0100 (List.IsSuffix.trans (hSts ls hls) hsub), hne1, hne_name⟩

private theorem safeBytes_ev3_bundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    (∀ t ∈ prefixTerms r (tr3Clean 64 64) (vis3Clean 64 64),
      SafeBytesMemo (cleanShapeFn interp S g) interp S (gClean g) t) ∧
    (∀ t ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (tr3Clean 64 64) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)),
      SafeBytesMemo (cleanShapeFn interp S g) interp S (gClean g) t) ∧
    (∀ ls ∈ storedStates r (tr3Clean 64 64),
      List.IsSuffix [0x01#8, 0x00#8]
        (gamma interp S (gClean g) (stateAnchorPair ls).1 ++
         gamma interp S (gClean g) (stateAnchorPair ls).2)) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hsa0, hsa1, hsa2, _, _⟩ := safeMemoReal_allStates hb
  have hsec := safeMemoReal_storedSecrets_tr3Clean hb
  obtain ⟨_, hγ_seed2, _⟩ := seed_gammas_clean hc hReal hSpqr hp hsetup
  have hserA_g : gamma interp S (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans lit_serIkA_eq_dag.symm
  have hserB_g : gamma interp S (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans lit_serIkB_eq_dag.symm
  have hγ_zero : gamma interp S (gClean g) DY.Spqr.zeroKey = List.replicate 32 0x00#8 := by
    unfold DY.Spqr.zeroKey; rw [gamma_literalToBytes_eq]; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine safeBytes_of_safeMemoReal ?_
    unfold prefixTerms principalTerms at ht
    rcases List.mem_append.mp ht with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [sendTerms_vis3Clean] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hb.ek.2
          · exact hb.ct.2
          · exact hb.m1.2
          · exact hb.ek.2
          · exact hb.ct.2
          · exact hb.m2.2
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr3Clean_eq] at hst_mem
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
          rcases hst_mem with rfl | rfl | rfl
          · exact hsa0
          · exact hsa1
          · exact hsa2
      · exact hsec t hs_mem
    · rw [plaintextTerms_vis3Clean] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact hb.pt1.2
      · exact hb.pt2.2
  · intro t ht
    obtain ⟨_, hbt⟩ := bobTrials_c2_eq_skr (tr := tr3Clean 64 64) hp
    rw [hbt] at ht
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht_trial
    · exact safeBytes_of_safeMemoReal hb.ek.2
    · exact safeBytes_of_safeMemoReal hb.ct.2
    · exact safeBytes_of_safeMemoReal hb.m2.2
    · refine safeBytes_trialTerms ?_ (safeBytes_of_safeMemoReal hb.ct2.2) ?_ t ht_trial
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact safeBytes_of_safeMemoReal hb.keysRk.2
        · exact safeBytes_of_safeMemoReal hb.keysCk.2
        · exact safeBytes_of_safeMemoReal hb.keysPqr.2
        · exact safeBytes_of_safeMemoReal hb.stA0Cks.2
        · exact safeBytes_of_safeMemoReal hb.stA2Cks.2
        · exact safeBytes_of_safeMemoReal hb.seed1.2
      · intro seed hseed salt hsalt
        injection hseed with hseed_eq; subst hseed_eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact safeBytes_trialGroup hReal hγ_zero (safeBytes_of_safeMemoReal hb.zero32.2)
            hγ_seed2 (safeBytes_of_safeMemoReal hb.seed2.2)
            hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
            hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
            hb.wire2.1 (safeBytes_of_safeMemoReal hb.wire2.2)
            cert_tg60_prk cert_tg60_ck cert_tg60_mk cert_tg60_iv cert_tg60_fmac
            (fun c hc => by
              unfold cleanMasterCsLit
              exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ hc))))))))
        · exact safeBytes_trialGroup hReal hb.salt1.1 (safeBytes_of_safeMemoReal hb.salt1.2)
            hγ_seed2 (safeBytes_of_safeMemoReal hb.seed2.2)
            hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
            hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
            hb.wire2.1 (safeBytes_of_safeMemoReal hb.wire2.2)
            cert_tg66_prk cert_tg66_ck cert_tg66_mk cert_tg66_iv cert_tg66_fmac
            (fun c hc => by
              unfold cleanMasterCsLit
              exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ hc)))))))
        · exact safeBytes_trialGroup hReal hb.salt2.1 (safeBytes_of_safeMemoReal hb.salt2.2)
            hγ_seed2 (safeBytes_of_safeMemoReal hb.seed2.2)
            hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
            hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
            hb.wire2.1 (safeBytes_of_safeMemoReal hb.wire2.2)
            cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv cert_tg45_fmac
            (fun c hc => by
              unfold cleanMasterCsLit
              exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))))))
  · intro ls hls
    rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr3Clean_eq] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    refine anchor_has_suffix_0100 interp S (gClean g) ls ?_
    rcases hls with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem extraLeavesDisjoint_ev3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    ExtraLeavesDisjoint interp r S (gClean g) (tr3Clean 64 64) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (tr3Clean 64 64) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hPref, hNew, hSts⟩ := safeBytes_ev3_bundle hc hReal hSpqr hp hsetup
  exact extraLeavesDisjoint_of_safeBytes hPref hNew hb.pt1.1 hb.pt2.1 hSts

private theorem safeBytes_c1_bundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    (∀ t ∈ prefixTerms r tr vis,
      SafeBytesMemo (cleanShapeFn interp S g) interp S (gClean g) t) ∧
    (∀ t ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      SafeBytesMemo (cleanShapeFn interp S g) interp S (gClean g) t) ∧
    (∀ ls ∈ storedStates r tr,
      List.IsSuffix [0x01#8, 0x00#8]
        (gamma interp S (gClean g) (stateAnchorPair ls).1 ++
         gamma interp S (gClean g) (stateAnchorPair ls).2)) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hsa0, hsa1, hsa2, hsb3, hsb4⟩ := safeMemoReal_allStates hb
  have hsec := safeMemoReal_storedSecrets_tr3Clean hb
  obtain ⟨hγ_seed1, _, hγ_selfASeed⟩ := seed_gammas_clean hc hReal hSpqr hp hsetup
  have hserA_g : gamma interp S (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans lit_serIkA_eq_dag.symm
  have hserB_g : gamma interp S (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans lit_serIkB_eq_dag.symm
  have hγ_zero : gamma interp S (gClean g) DY.Spqr.zeroKey = List.replicate 32 0x00#8 := by
    unfold DY.Spqr.zeroKey; rw [gamma_literalToBytes_eq]; decide +kernel
  have hcases := whisperTrials_c1_cases hc hReal hSpqr hp hsetup havail hsk
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine safeBytes_of_safeMemoReal ?_
    unfold prefixTerms principalTerms at ht
    rcases List.mem_append.mp ht with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [hsend] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hb.ek.2
          · exact hb.ct.2
          · exact hb.m1.2
          · exact hb.ek.2
          · exact hb.ct.2
          · exact hb.m2.2
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hst_mem
          obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_mem
          rcases hst ls hls_mem with rfl | rfl | rfl | rfl | rfl
          · exact hsa0
          · exact hsa1
          · exact hsa2
          · exact hsb3
          · exact hsb4
      · rw [hsec_eq] at hs_mem; exact hsec t hs_mem
    · rw [hpt] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact hb.pt1.2
      · exact hb.pt2.2
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | htr_mem
    · exact safeBytes_of_safeMemoReal hb.m1.2
    · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
      rcases hcases ctx hctx with
        ⟨hpIk, hmIk, hextra_eq, hseed_eq⟩ |
        ⟨hextra_eq, hseed_eq⟩ |
        ⟨hpIk, hmIk, hextra_eq, hseed_eq⟩
      · refine safeBytes_trialTerms ?_ (safeBytes_of_safeMemoReal hb.ct1.2) ?_ t ht_ctx
        · intro u hu
          rcases hextra_eq with hex1 | hex2
          · rw [hex1] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact safeBytes_of_safeMemoReal hb.selfARk.2
            · exact safeBytes_of_safeMemoReal hb.selfACkr.2
            · exact safeBytes_of_safeMemoReal hb.selfACk1.2
          · rw [hex2] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact safeBytes_of_safeMemoReal hb.selfACkr.2
            · exact safeBytes_of_safeMemoReal hb.selfACk1.2
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs_eq; subst hs_eq
          rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeBytes_trialGroup hReal hγ_zero (safeBytes_of_safeMemoReal hb.zero32.2)
              hγ_selfASeed (safeBytes_of_safeMemoReal hb.selfASeed.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))))
          · exact safeBytes_trialGroup hReal hb.salt1.1 (safeBytes_of_safeMemoReal hb.salt1.2)
              hγ_selfASeed (safeBytes_of_safeMemoReal hb.selfASeed.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ hc)))))
          · exact safeBytes_trialGroup hReal hb.salt2.1 (safeBytes_of_safeMemoReal hb.salt2.2)
              hγ_selfASeed (safeBytes_of_safeMemoReal hb.selfASeed.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ hc))))
      · refine safeBytes_trialTerms ?_ (safeBytes_of_safeMemoReal hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hextra_eq] at hu; rcases List.mem_singleton.mp hu with rfl
          exact safeBytes_of_safeMemoReal hb.stA2Cks.2
        · intro _ hs; rw [hseed_eq] at hs; cases hs
      · refine safeBytes_trialTerms ?_ (safeBytes_of_safeMemoReal hb.ct1.2) ?_ t ht_ctx
        · intro u hu; rw [hextra_eq] at hu; cases hu
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs_eq; subst hs_eq
          rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact safeBytes_trialGroup hReal hγ_zero (safeBytes_of_safeMemoReal hb.zero32.2)
              hγ_seed1 (safeBytes_of_safeMemoReal hb.seed1.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv cert_tg90_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc)))
          · exact safeBytes_trialGroup hReal hb.salt1.1 (safeBytes_of_safeMemoReal hb.salt1.2)
              hγ_seed1 (safeBytes_of_safeMemoReal hb.seed1.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))))))))
          · exact safeBytes_trialGroup hReal hb.salt2.1 (safeBytes_of_safeMemoReal hb.salt2.2)
              hγ_seed1 (safeBytes_of_safeMemoReal hb.seed1.2)
              hserA_g (safeBytes_of_safeMemoReal hb.serIkA.2)
              hserB_g (safeBytes_of_safeMemoReal hb.serIkB.2)
              hb.wire1.1 (safeBytes_of_safeMemoReal hb.wire1.2)
              cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv cert_tg96_fmac
              (fun c hc => by
                unfold cleanMasterCsLit
                exact List.mem_append_right _ (List.mem_append_right _ hc))
  · intro ls hls
    rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hls
    exact anchor_has_suffix_0100 interp S (gClean g) ls (hst ls hls)

theorem extraLeavesDisjoint_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ExtraLeavesDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hPref, hNew, hSts⟩ :=
    safeBytes_c1_bundle hc hReal hSpqr hp hsetup hpt hsend hst hsec_eq havail hsk
  exact extraLeavesDisjoint_of_safeBytes hPref hNew hb.pt1.1 hb.pt2.1 hSts

/-! ## 4b. `DhKeysDisjoint` for `dhKeysSkr5` (Call 3 & Calls 4–5 `¬ dhsB ≤ dhsA`) and `dhKeysSkr6` (`dhsB ≤ dhsA`) -/

private theorem noCandCol_cleanMasterCsLit :
    noCandCollisionHsBool cleanMasterCsLit cleanMasterCsLit [[0x01#8, 0x00#8]] = true := by
  have h := masterCandOk_cleanMasterCs
  rw [cleanMasterCs_eq_lit] at h
  unfold masterCandOk at h
  rw [withForcedList_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at h
  exact h.2

private theorem candPairSafe_cleanMaster {c₁ c₂ : CandEntry}
    (hc₁ : c₁ ∈ cleanMasterCsLit) (hc₂ : c₂ ∈ cleanMasterCsLit) (hb : c₁.bytes = c₂.bytes) :
    candPairSafe c₁ c₂ = true := by
  have h := noCandCol_cleanMasterCsLit
  unfold noCandCollisionHsBool at h
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq, Bool.and_eq_true] at h
  have hbuck : c₂ ∈ trieBucket
      ((cleanMasterCsLit ++ cleanMasterCsLit).foldl
        (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
      (firstTwoBytesKey c₁.bytes) := by
    rw [hb]
    exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
      (Or.inl (List.mem_append_left _ hc₂))
  exact List.all_eq_true.mp (List.all_eq_true.mp h.2 c₁ hc₁) c₂ hbuck

private theorem no_0100_cleanMaster {c : CandEntry}
    (hc : c ∈ cleanMasterCsLit) (hai : c.ai = true) :
    ¬ List.IsSuffix [0x01#8, 0x00#8] c.bytes := by
  have h := noCandCol_cleanMasterCsLit
  unfold noCandCollisionHsBool at h
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1 c hc
  simp only [hai, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true] at h1
  intro hsub
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  exact h1 hdrop

private theorem dhPk5_cands_meta :
    cleanMasterCsLit.all (fun c =>
      (c.bytes != lit_ikAPk && c.bytes != lit_ikBPk && c.bytes != lit_spkBPk &&
       c.bytes != lit_ekPk && c.bytes != lit_dhsAPk) ||
      (c.ai && !c.isPt && decide (8 ≤ c.bytes.length) &&
       decide (c.shapeTag ≠ 0) && decide (c.shapeTag ≤ 18))) = true := by
  rfl_kernel

private theorem dhsBPk_in_master_lit :
    mkAi 18 lit_dhsBPk ∈ cleanMasterCsLit := by
  unfold cleanMasterCsLit
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (by simp))))

private theorem dhsBPk_ne_dhPk5 :
    lit_dhsBPk ≠ lit_ikAPk ∧ lit_dhsBPk ≠ lit_ikBPk ∧ lit_dhsBPk ≠ lit_spkBPk ∧
    lit_dhsBPk ≠ lit_ekPk ∧ lit_dhsBPk ≠ lit_dhsAPk := by
  decide +kernel

private theorem dhsBPk_not_suffix_0100 : ¬ List.IsSuffix [0x01#8, 0x00#8] lit_dhsBPk := by
  intro hsub
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  have hne : lit_dhsBPk.drop (lit_dhsBPk.length - 2) ≠ [0x01#8, 0x00#8] := by decide +kernel
  exact hne hdrop

private theorem self_mem_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp) {sk : DY.Bytes}
    (hsk32 : (gamma interp S g sk).length = 32) :
    (DY.DiffieHellman.dhPk sk,
     (gamma' interp S g (DY.DiffieHellman.dhPk sk)).shape,
     gamma interp S g (DY.DiffieHellman.dhPk sk)) ∈
      (gamma' interp S g (DY.DiffieHellman.dhPk sk)).memo := by
  have h := gamma'_dhPk_real S g hReal hsk32
  unfold gamma
  rw [h]
  exact List.mem_cons_self

private theorem mem_serializedIk_memo {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pk : DY.Bytes} {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g pk).memo) :
    x ∈ (gamma' interp S g (DY.Libsignal.PQXDH.serializedIk pk)).memo := by
  unfold DY.Libsignal.PQXDH.serializedIk DY.Libsignal.PQXDH.encodeEC
  rw [gamma'_concat]
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr hx)

private theorem dhPk5_covered {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    ∀ s ∈ dhKeysSkr5,
      ∃ c ∈ cleanMasterCsLit,
        c.ai = true ∧ c.isPt = false ∧ 8 ≤ c.bytes.length ∧
        c.shapeTag ≠ 0 ∧ c.shapeTag ≤ 18 ∧
        EntryCovered cleanPts (cleanShapeFn interp S g) c
          (DY.DiffieHellman.dhPk s,
           (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk s)).shape,
           gamma interp S (gClean g) (DY.DiffieHellman.dhPk s)) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have extract : ∀ {sk : DY.Bytes} {litPk : HwBytes}
      (hMem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs
        (DY.DiffieHellman.dhPk sk,
         (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk sk)).shape,
         gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk)))
      (hγ : gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk) = litPk)
      (hLit : litPk = lit_ikAPk ∨ litPk = lit_ikBPk ∨ litPk = lit_spkBPk ∨
              litPk = lit_ekPk ∨ litPk = lit_dhsAPk),
      ∃ c ∈ cleanMasterCsLit,
        c.ai = true ∧ c.isPt = false ∧ 8 ≤ c.bytes.length ∧
        c.shapeTag ≠ 0 ∧ c.shapeTag ≤ 18 ∧
        EntryCovered cleanPts (cleanShapeFn interp S g) c
          (DY.DiffieHellman.dhPk sk,
           (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk sk)).shape,
           gamma interp S (gClean g) (DY.DiffieHellman.dhPk sk)) := by
    intro sk litPk hMem hγ hLit
    have hlen32 : litPk.length = 32 := by
      rcases hLit with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hno0100 : ¬ List.IsSuffix [0x01#8, 0x00#8] litPk := by
      intro hsub
      obtain ⟨_, hdrop⟩ := suffix_drop_eq hsub
      have hne : litPk.drop (litPk.length - 2) ≠ [0x01#8, 0x00#8] := by
        rcases hLit with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      exact hne hdrop
    rcases hMem with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c, hc_mem, hcov⟩
    · rw [hγ, hlen32] at hlt; omega
    · rw [hγ, hlen32] at hlt; omega
    · rw [hγ] at hsfx; exact absurd hsfx hno0100
    · rw [cleanMasterCs_eq_lit] at hc_mem
      have hmeta := List.all_eq_true.mp dhPk5_cands_meta c hc_mem
      have hcb : c.bytes = litPk := hcov.1.trans hγ
      have hneg : (c.bytes != lit_ikAPk && c.bytes != lit_ikBPk && c.bytes != lit_spkBPk &&
          c.bytes != lit_ekPk && c.bytes != lit_dhsAPk) = false := by
        rw [hcb]
        rcases hLit with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hneg, Bool.false_or] at hmeta
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmeta
      exact ⟨c, hc_mem, hmeta.1.1.1.1, hmeta.1.1.1.2, hmeta.1.1.2, hmeta.1.2, hmeta.2, hcov⟩
  have hγ_ikA : gamma interp S (gClean g) ikASkClean = setup.aliceId := hb.ikASk.1
  have hγ_ikB : gamma interp S (gClean g) ikBSkClean = setup.bobId := hb.ikBSk.1
  have hγ_spk : gamma interp S (gClean g) spkBSkClean = setup.spk := hb.spkBSk.1
  have hγ_ekSk : gamma interp S (gClean g) (randTerm 22 32) = dagBytes 67 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_dhsSk : gamma interp S (gClean g) (randTerm 24 32) = dagBytes 72 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  intro s hs
  simp only [dhKeysSkr5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · have hmem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs _ :=
      hb.serIkA.2 _ (by
        rw [stA0Clean_eq_pure]
        exact mem_serializedIk_memo (self_mem_dhPk hReal (by rw [hγ_ikA]; decide +kernel)))
    exact extract hmem
      (by rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikA]; decide +kernel), hγ_ikA, cert_ikAPk])
      (Or.inl rfl)
  · have hmem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs _ :=
      hb.serIkB.2 _ (by
        rw [stA0Clean_eq_pure]
        exact mem_serializedIk_memo (self_mem_dhPk hReal (by rw [hγ_ikB]; decide +kernel)))
    exact extract hmem
      (by rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikB]; decide +kernel), hγ_ikB, cert_ikBPk])
      (Or.inr (Or.inl rfl))
  · have hmem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs _ :=
      hb.spkBPk.2 _ (self_mem_dhPk hReal (by rw [hγ_spk]; decide +kernel))
    exact extract hmem (hb.spkBPk.1.trans lit_spkBPk_eq_dag.symm)
      (Or.inr (Or.inr (Or.inl rfl)))
  · have hmem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs _ :=
      hb.ek.2 _ (by
        rw [oClean_eq_pure]
        exact self_mem_dhPk hReal (by rw [hγ_ekSk]; decide +kernel))
    exact extract hmem
      (by rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ekSk]; decide +kernel), hγ_ekSk, cert_ekPk])
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hmem : SafeEntryReal cleanPts (cleanShapeFn interp S g) cleanMasterCs _ :=
      hb.dhsAPk.2 _ (by
        rw [stA0Clean_eq_pure]; dsimp only [stA0CleanPure]
        exact self_mem_dhPk hReal (by rw [hγ_dhsSk]; decide +kernel))
    exact extract hmem
      (by rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_dhsSk]; decide +kernel), hγ_dhsSk, cert_dhsAPk])
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem cand_ai_disjoint_skr {c : CandEntry}
    (hc : c ∈ cleanMasterCsLit) (hai : c.ai = true) :
    (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 c.bytes) ∧
    (¬ List.IsSuffix [0x01#8, 0x00#8] c.bytes) ∧
    c.bytes.length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
  have hb := skr_extra_disjoint_bool
  unfold shiftExtraLeavesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  have h1 := List.all_eq_true.mp hb.2 c hc
  simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨fun e he hsub => ?_, fun hsub => ?_, bne_iff_ne.mp h1.1.2,
    fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · have h2 := List.all_eq_true.mp h1.1.1.1 e he
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop
  · have h2 := List.all_eq_true.mp h1.1.1.2 [0x01#8, 0x00#8] (by simp)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop

private theorem dhKeysDisjoint5_of_safeBytes
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {g : Ghost} {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 : List DY.Bytes}
    (hPref : ∀ t ∈ prefixTerms r0 tr0 vis0, SafeBytesMemo (cleanShapeFn interp' S0 g) interp' S0 (gClean g) t)
    (hNew : ∀ t ∈ newTerms0, SafeBytesMemo (cleanShapeFn interp' S0 g) interp' S0 (gClean g) t)
    (hDhCov5 : ∀ s ∈ dhKeysSkr5,
      ∃ c ∈ cleanMasterCsLit,
        c.ai = true ∧ c.isPt = false ∧ 8 ≤ c.bytes.length ∧
        c.shapeTag ≠ 0 ∧ c.shapeTag ≤ 18 ∧
        EntryCovered cleanPts (cleanShapeFn interp' S0 g) c
          (DY.DiffieHellman.dhPk s,
           (gamma' interp' S0 (gClean g) (DY.DiffieHellman.dhPk s)).shape,
           gamma interp' S0 (gClean g) (DY.DiffieHellman.dhPk s)))
    (hSts : ∀ ls ∈ storedStates r0 tr0,
      List.IsSuffix [0x01#8, 0x00#8]
        (gamma interp' S0 (gClean g) (stateAnchorPair ls).1 ++
         gamma interp' S0 (gClean g) (stateAnchorPair ls).2)) :
    DhKeysDisjoint interp' r0 S0 (gClean g) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr5 := by
  have hPairEq : ∀ {c₁ c₂ : CandEntry}, c₁ ∈ cleanMasterCsLit → c₂ ∈ cleanMasterCsLit →
      c₁.ai = true → c₁.isPt = false → c₁.bytes = c₂.bytes →
      c₁.shapeTag ≠ 0 ∧ c₁.shapeTag = c₂.shapeTag := by
    intro c₁ c₂ hc₁ hc₂ hai₁ hnpt₁ hcb
    have hs := candPairSafe_cleanMaster hc₁ hc₂ hcb
    unfold candPairSafe at hs
    simp only [hai₁, hnpt₁, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.beq_eq,
      decide_eq_true_eq] at hs
    rcases hs with hne | htag
    · exact absurd hcb hne
    · exact htag
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hlen8, hnz₁, hle18, hcov₁⟩ := hDhCov5 s hs
    have hsb : SafeBytesEntry (cleanShapeFn interp' S0 g) y := by
      rw [List.flatMap_append] at hy
      rcases List.mem_append.mp hy with h1 | h2
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp h1; exact hPref t ht y hmy
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp h2; exact hNew t ht y hmy
    have hcb₁ : c₁.bytes = gamma interp' S0 (gClean g) (DY.DiffieHellman.dhPk s) := hcov₁.1
    rcases hsb with hreal | ⟨c₂, hc₂, hcb₂, _, htag₂⟩
    · rcases hreal with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨c₂, hc₂, hcov₂⟩
      · rw [← hbytes, ← hcb₁] at hlt; omega
      · rw [← hbytes, ← hcb₁] at hlt; omega
      · rw [← hbytes, ← hcb₁] at hsfx
        exact absurd hsfx (no_0100_cleanMaster hc₁ hai₁)
      · rw [cleanMasterCs_eq_lit] at hc₂
        have ⟨hnz, hteq⟩ := hPairEq hc₁ hc₂ hai₁ hnpt₁ (hcb₁.trans (hbytes.trans hcov₂.1.symm))
        exact (hcov₁.2.2.1 hnz).trans (hteq ▸ (hcov₂.2.2.1 (hteq ▸ hnz)).symm)
    · have ⟨_, hteq⟩ := hPairEq hc₁ hc₂ hai₁ hnpt₁ (hcb₁.trans (hbytes.trans hcb₂.symm))
      omega
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, _, _, _, hcov₁⟩ := hDhCov5 s₁ hs₁
    obtain ⟨c₂, hc₂, _, _, _, _, _, hcov₂⟩ := hDhCov5 s₂ hs₂
    have ⟨hnz, hteq⟩ := hPairEq hc₁ hc₂ hai₁ hnpt₁ (hcov₁.1.trans (hbytes.trans hcov₂.1.symm))
    exact (hcov₁.2.2.1 hnz).trans (hteq ▸ (hcov₂.2.2.1 (hteq ▸ hnz)).symm)
  · intro s hs
    obtain ⟨c₁, hc₁, hai₁, _, _, _, _, hcov₁⟩ := hDhCov5 s hs
    obtain ⟨h1, h2, h3, h4⟩ := cand_ai_disjoint_skr hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4
    exact ⟨h1, fun ls hls hsub => h2 (List.IsSuffix.trans (hSts ls hls) hsub), h3, h4⟩

theorem dhKeysDisjoint_ev3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    DhKeysDisjoint interp r S (gClean g) (tr3Clean 64 64) (vis3Clean 64 64)
      ([oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (tr3Clean 64 64) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg2Clean 64 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr5 := by
  obtain ⟨hPref, hNew, hSts⟩ := safeBytes_ev3_bundle hc hReal hSpqr hp hsetup
  exact dhKeysDisjoint5_of_safeBytes hPref hNew (dhPk5_covered hc hReal hSpqr hp hsetup) hSts

theorem dhKeysDisjoint_c1_real_of_not_le {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    DhKeysDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr5 := by
  obtain ⟨hPref, hNew, hSts⟩ :=
    safeBytes_c1_bundle hc hReal hSpqr hp hsetup hpt hsend hst hsec_eq havail hsk
  exact dhKeysDisjoint5_of_safeBytes hPref hNew (dhPk5_covered hc hReal hSpqr hp hsetup) hSts

/-! ### `NoBytes lit_dhsBPk` for `dhKeysSkr6` when `dhsBClean ≤ stA0Clean.dhs` -/

private def NoBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (target : HwBytes) (t : DY.Bytes) : Prop :=
  ∀ y ∈ (gamma' interp S g t).memo, y.2.2 ≠ target

private theorem noBytes_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {ts sz : Nat}
    (hsz : sz ≠ 0) (hne : gamma interp S g (randTerm ts sz) ≠ target) :
    NoBytes interp S g target (randTerm ts sz) := by
  intro y hy
  rw [gamma'_randTerm_nz interp S g hsz] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy
  rw [← gamma_randTerm_nz interp S g hsz]; exact hne

private theorem noBytes_lit_len {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {ba : ByteArray}
    (hne : (DY.Libsignal.Composed.Refinement.ofByteArray ba).length ≠ target.length) :
    NoBytes interp S g target (DY.Literal.literalToBytes ba) := by
  intro y hy heq
  rw [gamma'_literalToBytes] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact hne (congrArg List.length heq)

private theorem noBytes_lit_ne {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {ba : ByteArray}
    (hne : DY.Libsignal.Composed.Refinement.ofByteArray ba ≠ target) :
    NoBytes interp S g target (DY.Literal.literalToBytes ba) := by
  intro y hy
  rw [gamma'_literalToBytes] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; exact hne

private theorem noBytes_concat_len {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {a b : DY.Bytes}
    (ha : NoBytes interp S g target a) (hb : NoBytes interp S g target b)
    (hlen : (gamma interp S g a).length + (gamma interp S g b).length ≠ target.length) :
    NoBytes interp S g target (DY.Concat.concat a b) := by
  intro y hy
  rw [gamma'_concat] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · intro heq; have h := congrArg List.length heq
    rw [List.length_append] at h; exact hlen h
  · exact ha y h1
  · exact hb y h2

private theorem noBytes_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (hReal : RealPrimsMatch interp) {sk : DY.Bytes}
    (hsk32 : (gamma interp S g sk).length = 32)
    (hsk : NoBytes interp S g target sk)
    (hpk : x25519PubBytesFast (gamma interp S g sk) ≠ target) :
    NoBytes interp S g target (DY.DiffieHellman.dhPk sk) := by
  intro y hy
  rw [gamma'_dhPk_real S g hReal hsk32] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact hpk
  · exact hsk y h1

private theorem noBytes_agree_both {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (_hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes}
    (h1 : (gamma interp S g sk1).length = 32) (h2 : (gamma interp S g sk2).length = 32)
    (hnb1 : NoBytes interp S g target sk1) (hnb2 : NoBytes interp S g target sk2)
    (hnbPk1 : NoBytes interp S g target (DY.DiffieHellman.dhPk sk1))
    (hnbPk2 : NoBytes interp S g target (DY.DiffieHellman.dhPk sk2))
    (hne : gamma interp S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1) ≠ target) :
    NoBytes interp S g target (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1) := by
  intro y hy
  have hpk1_len : (gamma interp S g (DY.DiffieHellman.dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal h1]; exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _
  have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal h2]; exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _
  have hnorm : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1 =
      if sk1 ≤ sk2 then
        ({ pk := DY.DiffieHellman.dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    unfold DY.Libsignal.PQXDH.agree
    rw [x25519Key_dhPk_eq]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    rw [show (DY.DiffieHellman.dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ from
      DY.BytesView.view_pack _]
    rfl
  rw [hnorm] at hy hne
  by_cases hle : sk1 ≤ sk2
  · simp only [hle, ↓reduceIte] at hy hne
    rw [gamma'_dh_pack_real S g hReal hpk2_len h1] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h | h
    · unfold gamma at hne; rw [gamma'_dh_pack_real S g hReal hpk2_len h1] at hne; exact hne
    · exact hnbPk2 y h
    · exact hnb1 y h
  · simp only [hle, ↓reduceIte] at hy hne
    rw [gamma'_dh_pack_real S g hReal hpk1_len h2] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h | h
    · unfold gamma at hne; rw [gamma'_dh_pack_real S g hReal hpk1_len h2] at hne; exact hne
    · exact hnbPk1 y h
    · exact hnb2 y h

private theorem noBytes_agree_of_le {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (hReal : RealPrimsMatch interp)
    {sk1 sk2 : DY.Bytes} (hle : sk1 ≤ sk2)
    (h1 : (gamma interp S g sk1).length = 32) (h2 : (gamma interp S g sk2).length = 32)
    (hnb1 : NoBytes interp S g target sk1)
    (hnbPk2 : NoBytes interp S g target (DY.DiffieHellman.dhPk sk2))
    (hne : x25519DhBytesFast (gamma interp S g sk1) (gamma interp S g (DY.DiffieHellman.dhPk sk2)) ≠ target) :
    NoBytes interp S g target (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1) := by
  intro y hy
  have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal h2]; exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast_length _
  have hnorm : DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk sk2) sk1 =
      ({ pk := DY.DiffieHellman.dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    unfold DY.Libsignal.PQXDH.agree
    rw [x25519Key_dhPk_eq]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    rw [show (DY.DiffieHellman.dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ from
      DY.BytesView.view_pack _]
    simp only [hle, ↓reduceIte]; rfl
  rw [hnorm, gamma'_dh_pack_real S g hReal hpk2_len h1] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h
  · exact hne
  · exact hnbPk2 y h
  · exact hnb1 y h

private theorem noBytes_hmac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (hReal : RealPrimsMatch interp) {k d : DY.Bytes}
    (hk : NoBytes interp S g target k) (hd : NoBytes interp S g target d)
    (hne : hmacSha256Fast (gamma interp S g k) (gamma interp S g d) ≠ target) :
    NoBytes interp S g target (DY.Libsignal.TripleRatchet.hmac k d) := by
  intro y hy
  unfold DY.Libsignal.TripleRatchet.hmac at hy
  rw [gamma'_kdfExtract_real S g hReal] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hne
  · exact hk y h1
  · exact hd y h2

private theorem noBytes_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {a : DY.Bytes}
    (ha : NoBytes interp S g target a) (hlen : 8 < target.length) :
    NoBytes interp S g target (DY.Trunc.trunc8 a) := by
  intro y hy
  rw [gamma'_trunc8] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · intro heq; have h := congrArg List.length heq; rw [List.length_take] at h; omega
  · exact ha y h1

private theorem noBytes_symEnc_len {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (hReal : RealPrimsMatch interp) {k iv m : DY.Bytes}
    (hk32 : (gamma interp S g k).length = 32) (hiv16 : 16 ≤ (gamma interp S g iv).length)
    (hk : NoBytes interp S g target k) (hiv : NoBytes interp S g target iv)
    (hm : NoBytes interp S g target m)
    (hlen : (gamma interp S g (DY.SymEnc.symEnc k iv m)).length ≠ target.length) :
    NoBytes interp S g target (DY.SymEnc.symEnc k iv m) := by
  intro y hy
  rw [gamma'_symEnc_real S g hReal hk32 hiv16] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2 | h3
  · intro heq
    have hγ : gamma interp S g (DY.SymEnc.symEnc k iv m) = target := by
      unfold gamma; rw [gamma'_symEnc_real S g hReal hk32 hiv16]; exact heq
    exact hlen (congrArg List.length hγ)
  · exact hk y h1
  · exact hiv y h2
  · exact hm y h3

private theorem noBytes_trWireMsg_len {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {v : UInt8} {rk ct pq : DY.Bytes} {c pc : UInt32}
    {ev : DY.TrWire.EncodingVariation}
    (hrk : NoBytes interp S g target rk) (hct : NoBytes interp S g target ct)
    (hpq : NoBytes interp S g target pq)
    (hlen : (gamma interp S g (DY.TrWire.trWireMsg v rk c pc ct pq ev)).length ≠ target.length) :
    NoBytes interp S g target (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  intro y hy
  rw [gamma'_trWireMsg] at hy
  simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2 | h3
  · intro heq
    have hγ : gamma interp S g (DY.TrWire.trWireMsg v rk c pc ct pq ev) = target := by
      unfold gamma; rw [gamma'_trWireMsg]; exact heq
    exact hlen (congrArg List.length hγ)
  · exact hrk y h1
  · exact hct y h2
  · exact hpq y h3

private theorem noBytes_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {sk : DY.Bytes}
    (hsk : NoBytes interp S g target sk) :
    NoBytes interp S g target (DY.PQKem.kemPk sk) := by
  intro y hy
  rw [gamma'_kemPk] at hy
  simp only [DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hy
  exact hsk y hy

private theorem noBytes_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {a p : DY.Bytes}
    (ha : NoBytes interp S g target a) (hp : NoBytes interp S g target p) :
    NoBytes interp S g target (DY.Spqr.spqrInit a p) := by
  intro y hy
  unfold gamma' DY.Spqr.spqrInit at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S)
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit,
    DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact ha y h1
  · exact hp y h2

private theorem noBytes_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {a p i : DY.Bytes}
    (ha : NoBytes interp S g target a) (hp : NoBytes interp S g target p)
    (hi : NoBytes interp S g target i) :
    NoBytes interp S g target (DY.Spqr.spqrChainKey a p i) := by
  intro y hy
  unfold gamma' DY.Spqr.spqrChainKey at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey,
    DY.Libsignal.Composed.Refinement.spqrKeyNode, DY.Libsignal.Composed.Refinement.opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2 | h3
  · exact ha y h1
  · exact hp y h2
  · exact hi y h3

private theorem noBytes_spqrSend_init {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {a p coins : DY.Bytes}
    (ht32 : target.length = 32)
    (ha : NoBytes interp S g target a) (hp : NoBytes interp S g target p)
    (hc : NoBytes interp S g target coins) :
    NoBytes interp S g target (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) coins).1 ∧
    NoBytes interp S g target (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) coins).2.1 ∧
    NoBytes interp S g target (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) coins).2.2 := by
  have hst := noBytes_spqrInit ha hp
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · unfold gamma' DY.Spqr.spqrSend at hy
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
    simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState,
      DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    rcases hy with h1 | h2; exact hst y h1; exact hc y h2
  · unfold DY.Spqr.spqrSend DY.Spqr.spqrInit
    dsimp only
    rw [DY.BytesView.view_pack]
    exact noBytes_spqrChainKey ha hp (noBytes_lit_len (by rw [ht32]; decide))
  · unfold gamma' DY.Spqr.spqrSend at hy
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
    simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg,
      DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    rcases hy with h1 | h2; exact hst y h1; exact hc y h2

private theorem noBytes_spqrSend_step {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {st coins : DY.Bytes}
    (hnone : st.view? DY.Spqr.InitState.SubF = none)
    (hst : NoBytes interp S g target st) (hc : NoBytes interp S g target coins) :
    NoBytes interp S g target (DY.Spqr.spqrSend st coins).1 ∧
    NoBytes interp S g target (DY.Spqr.spqrSend st coins).2.1 ∧
    NoBytes interp S g target (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · unfold gamma' DY.Spqr.spqrSend at hy
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
    simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState,
      DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    rcases hy with h1 | h2; exact hst y h1; exact hc y h2
  · unfold gamma' DY.Spqr.spqrSend at hy
    dsimp only at hy
    rw [hnone] at hy
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
    simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey,
      DY.Libsignal.Composed.Refinement.spqrKeyNode, DY.Libsignal.Composed.Refinement.opaqueNode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with h1 | h2; exact hst y h1; exact hc y h2
  · unfold gamma' DY.Spqr.spqrSend at hy
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
    simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg,
      DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    rcases hy with h1 | h2; exact hst y h1; exact hc y h2

private theorem noBytes_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} {st msg : DY.Bytes}
    (hst : NoBytes interp S g target st) (hm : NoBytes interp S g target msg) :
    NoBytes interp S g target (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  intro y hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S)
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hy
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState,
    DY.Libsignal.Composed.Refinement.opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2
  · exact hst y h1
  · exact hm y h2

private theorem noBytes_concatPrefixes_gt32 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (ht32 : target.length = 32)
    {ps : List DY.Bytes} {s : DY.Bytes}
    (hps : ∀ p ∈ ps, 1 ≤ (gamma interp S g p).length ∧ NoBytes interp S g target p)
    (hs_len : 32 ≤ (gamma interp S g s).length) (hs : NoBytes interp S g target s) :
    NoBytes interp S g target (_root_.Comparse.concatPrefixes ps s) ∧
    32 ≤ (gamma interp S g (_root_.Comparse.concatPrefixes ps s)).length := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ⟨hs, hs_len⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    have ⟨hp_len, hp_nb⟩ := hps p List.mem_cons_self
    have ⟨ih_nb, ih_len⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine ⟨noBytes_concat_len hp_nb ih_nb (by omega), ?_⟩
    rw [gamma_concat, List.length_append]; omega

private theorem ofByteArray_len (ba : ByteArray) :
    (DY.Libsignal.Composed.Refinement.ofByteArray ba).length = ba.size := by
  unfold DY.Libsignal.Composed.Refinement.ofByteArray
  rw [List.length_map, Array.length_toList]; rfl

private theorem noBytes_uint32_small {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (ht32 : target.length = 32) {n : UInt32}
    (hn : n = 0 ∨ n = 1 ∨ n = 2) :
    ∀ t ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize n,
      (gamma interp S g t).length ≤ 4 ∧ NoBytes interp S g target t := by
  obtain ⟨bu, hlen, _, hser⟩ := uint32_serialize_singleton_head n hn
  rw [hser]
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  refine ⟨by rw [gamma_literalToBytes_eq, ofByteArray_len]; exact Nat.le_of_eq hlen,
    noBytes_lit_len (by rw [ofByteArray_len]; omega)⟩

private theorem noBytes_slowNat_small {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (ht32 : target.length = 32) {n : Nat}
    (hn : n = 0 ∨ n = 1 ∨ n = 2) :
    ∀ t ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n,
      (gamma interp S g t).length ≤ 1 ∧ NoBytes interp S g target t := by
  obtain ⟨bT, _, hbT, hserT⟩ := bool_serialize_singleton_head true
  obtain ⟨bF, _, hbF, hserF⟩ := bool_serialize_singleton_head false
  have hT : (gamma interp S g (DY.Literal.literalToBytes bT)).length ≤ 1 ∧
      NoBytes interp S g target (DY.Literal.literalToBytes bT) := by
    refine ⟨by rw [gamma_literalToBytes_eq, hbT]; decide,
      noBytes_lit_len (by rw [hbT, ht32]; decide)⟩
  have hF : (gamma interp S g (DY.Literal.literalToBytes bF)).length ≤ 1 ∧
      NoBytes interp S g target (DY.Literal.literalToBytes bF) := by
    refine ⟨by rw [gamma_literalToBytes_eq, hbF]; decide,
      noBytes_lit_len (by rw [hbF, ht32]; decide)⟩
  rcases hn with rfl | rfl | rfl
  · rw [slowNat_serialize_zero, hserF]; intro t ht; rcases List.mem_singleton.mp ht with rfl; exact hF
  · rw [slowNat_serialize_succ, slowNat_serialize_zero, hserT, hserF]
    intro t ht; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl; exact hT; exact hF
  · rw [slowNat_serialize_succ, slowNat_serialize_succ, slowNat_serialize_zero, hserT, hserF]
    intro t ht; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl; exact hT; exact hT; exact hF

private theorem noBytes_recvTail_small {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {target : HwBytes} (ht32 : target.length = 32) {c : RecvChain}
    (hi : c.index = 0 ∨ c.index = 1 ∨ c.index = 2) (hr : c.rIdx = 1 ∨ c.rIdx = 2) :
    NoBytes interp S g target (recvTailTerm c) := by
  obtain ⟨bu, hlen_u, _, hser_u⟩ := uint32_serialize_singleton_head c.index hi
  obtain ⟨bT, _, hbT, hser_T⟩ := bool_serialize_singleton_head true
  obtain ⟨bF, _, hbF, hser_F⟩ := bool_serialize_singleton_head false
  have hγu : (gamma interp S g (DY.Literal.literalToBytes bu)).length = 4 := by
    rw [gamma_literalToBytes_eq, ofByteArray_len]; exact hlen_u
  have hγT : (gamma interp S g (DY.Literal.literalToBytes bT)).length = 1 := by
    rw [gamma_literalToBytes_eq, hbT]; rfl
  have hγF : (gamma interp S g (DY.Literal.literalToBytes bF)).length = 1 := by
    rw [gamma_literalToBytes_eq, hbF]; rfl
  have hγE : (gamma interp S g (Comparse.BytesLike.empty : DY.Bytes)).length = 0 := by
    change (gamma interp S g (DY.Literal.literalToBytes ByteArray.empty)).length = 0
    rw [gamma_literalToBytes_eq]; rfl
  have hnbU : NoBytes interp S g target (DY.Literal.literalToBytes bu) :=
    noBytes_lit_len (by rw [ofByteArray_len]; omega)
  have hnbT : NoBytes interp S g target (DY.Literal.literalToBytes bT) :=
    noBytes_lit_len (by rw [hbT, ht32]; decide)
  have hnbF : NoBytes interp S g target (DY.Literal.literalToBytes bF) :=
    noBytes_lit_len (by rw [hbF, ht32]; decide)
  have hnbE : NoBytes interp S g target (Comparse.BytesLike.empty : DY.Bytes) :=
    noBytes_lit_len (ba := ByteArray.empty) (by simp [DY.Libsignal.Composed.Refinement.ofByteArray, ht32])
  unfold recvTailTerm
  rcases hr with hr1 | hr2
  · rw [hser_u, hr1, slowNat_serialize_succ 0, slowNat_serialize_zero, hser_T, hser_F]
    simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    refine noBytes_concat_len hnbU
      (noBytes_concat_len hnbT (noBytes_concat_len hnbF hnbE (by omega))
        (by rw [gamma_concat, List.length_append]; omega))
      (by rw [gamma_concat, gamma_concat, List.length_append, List.length_append]; omega)
  · rw [hser_u, hr2, slowNat_serialize_succ 1, slowNat_serialize_succ 0, slowNat_serialize_zero,
        hser_T, hser_F]
    simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    refine noBytes_concat_len hnbU
      (noBytes_concat_len hnbT
        (noBytes_concat_len hnbT (noBytes_concat_len hnbF hnbE (by omega))
          (by rw [gamma_concat, List.length_append]; omega))
        (by rw [gamma_concat, gamma_concat, List.length_append, List.length_append]; omega))
      (by rw [gamma_concat, gamma_concat, gamma_concat,
            List.length_append, List.length_append, List.length_append]; omega)

private theorem noBytes_trMsgKeys_mac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (hReal : RealPrimsMatch interp)
    {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hsalt : gamma interp S g salt = bsSalt) (hnbSalt : NoBytes interp S g lit_dhsBPk salt)
    (hseed : gamma interp S g seed = bsSeed) (hnbSeed : NoBytes interp S g lit_dhsBPk seed)
    (ha : gamma interp S g a = bsA) (hnbA : NoBytes interp S g lit_dhsBPk a)
    (hb : gamma interp S g b = bsB) (hnbB : NoBytes interp S g lit_dhsBPk b)
    (hw : gamma interp S g w = bsW) (hnbW : NoBytes interp S g lit_dhsBPk w)
    (hbw_len : bsB.length + bsW.length ≠ 32)
    (habw_len : bsA.length + (bsB.length + bsW.length) ≠ 32)
    (hprk : hmacSha256Fast bsSalt bsSeed = prk) (hprk_ne : prk ≠ lit_dhsBPk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck) (hck_ne : ck ≠ lit_dhsBPk)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk) (hmk_ne : mk ≠ lit_dhsBPk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv) (hiv_ne : iv ≠ lit_dhsBPk)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac) (hfmac_ne : fmac ≠ lit_dhsBPk)
    (hck32 : ck.length = 32 := by decide +kernel) (hmk32 : mk.length = 32 := by decide +kernel) :
    NoBytes interp S g lit_dhsBPk (trMsgKeys salt seed).cipherKey ∧
    NoBytes interp S g lit_dhsBPk (trMsgKeys salt seed).macKey ∧
    NoBytes interp S g lit_dhsBPk (trMsgKeys salt seed).iv ∧
    NoBytes interp S g lit_dhsBPk (computeMac (trMsgKeys salt seed).macKey a b w) := by
  have ht32 : lit_dhsBPk.length = 32 := by decide +kernel
  have hwmk_g : gamma interp S g (lit "WhisperMessageKeys") = wmkLblFast := wmk_lit_bytes interp S g
  have hwmk_nb : NoBytes interp S g lit_dhsBPk (lit "WhisperMessageKeys") :=
    noBytes_lit_len (by
      have := hwmk_g; unfold lit at this; rw [gamma_literalToBytes_eq] at this
      rw [this, ht32]; decide +kernel)
  have hb1_g : gamma interp S g (litByte 1) = [0x01#8] := gamma_litByte_eq interp S g 1
  have hb2_g : gamma interp S g (litByte 2) = [0x02#8] := gamma_litByte_eq interp S g 2
  have hb3_g : gamma interp S g (litByte 3) = [0x03#8] := gamma_litByte_eq interp S g 3
  have hb1_nb : NoBytes interp S g lit_dhsBPk (litByte 1) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hb2_nb : NoBytes interp S g lit_dhsBPk (litByte 2) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hb3_nb : NoBytes interp S g lit_dhsBPk (litByte 3) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hw1_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
      wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1_g]
  have hw2_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
      wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2_g]
  have hw3_g : gamma interp S g (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
      wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3_g]
  have hw1_nb := noBytes_concat_len hwmk_nb hb1_nb (by rw [hwmk_g, hb1_g, ht32]; decide +kernel)
  have hw2_nb := noBytes_concat_len hwmk_nb hb2_nb (by rw [hwmk_g, hb2_g, ht32]; decide +kernel)
  have hw3_nb := noBytes_concat_len hwmk_nb hb3_nb (by rw [hwmk_g, hb3_g, ht32]; decide +kernel)
  unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hkdfBlock2
    DY.Libsignal.TripleRatchet.hkdfBlock3 computeMac
  dsimp only
  have hprk_g : gamma interp S g (DY.Libsignal.TripleRatchet.hmac salt seed) = prk := by
    rw [gamma_hmac_real S g hReal, hsalt, hseed, hprk]
  have hprk_nb := noBytes_hmac hReal hnbSalt hnbSeed (by rw [hsalt, hseed, hprk]; exact hprk_ne)
  have hck_g : gamma interp S g (DY.Libsignal.TripleRatchet.hmac
      (DY.Libsignal.TripleRatchet.hmac salt seed)
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))) = ck := by
    rw [gamma_hmac_real S g hReal, hprk_g, hw1_g, hck]
  have hck_nb := noBytes_hmac hReal hprk_nb hw1_nb (by rw [hprk_g, hw1_g, hck]; exact hck_ne)
  have hcc2_nb := noBytes_concat_len hck_nb hw2_nb (by
    rw [hck_g, hw2_g, ht32]
    have h19 : (wmkLblFast ++ [0x02#8]).length = 19 := by decide +kernel
    omega)
  have hmk_g : gamma interp S g (DY.Libsignal.TripleRatchet.hmac
      (DY.Libsignal.TripleRatchet.hmac salt seed)
      (DY.Concat.concat
        (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.hmac salt seed)
          (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))) = mk := by
    rw [gamma_hmac_real S g hReal, hprk_g, gamma_concat, hck_g, hw2_g, hmk]
  have hmk_nb := noBytes_hmac hReal hprk_nb hcc2_nb
    (by rw [hprk_g, gamma_concat, hck_g, hw2_g, hmk]; exact hmk_ne)
  have hcc3_nb := noBytes_concat_len hmk_nb hw3_nb (by
    rw [hmk_g, hw3_g, ht32]
    have h19 : (wmkLblFast ++ [0x03#8]).length = 19 := by decide +kernel
    omega)
  have hiv_nb := noBytes_hmac hReal hprk_nb hcc3_nb
    (by rw [hprk_g, gamma_concat, hmk_g, hw3_g, hiv]; exact hiv_ne)
  have hbw_nb := noBytes_concat_len hnbB hnbW (by rw [hb, hw, ht32]; exact hbw_len)
  have habw_nb := noBytes_concat_len hnbA hbw_nb
    (by rw [ha, gamma_concat, List.length_append, hb, hw, ht32]; exact habw_len)
  have hfmac_nb := noBytes_hmac hReal hmk_nb habw_nb
    (by rw [hmk_g, gamma_concat, gamma_concat, ha, hb, hw, hfmac]; exact hfmac_ne)
  exact ⟨hck_nb, hmk_nb, hiv_nb, noBytes_trunc8 hfmac_nb (by omega)⟩

private def clean32bLits : List HwBytes :=
  [setup.aliceId, setup.bobId, setup.spk, dagBytes 67, dagBytes 69, dagBytes 71, dagBytes 72,
   dagBytes 127, List.replicate 32 0x00#8, List.replicate 32 0xff#8,
   lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk,
   lit_dh1, lit_dh2, lit_dh3, lit_dhInit, lit_dhBob, lit_dhSelfA,
   lit_pqPrk, lit_keysRk, lit_keysCk, lit_keysPqr,
   lit_stA0Prk, lit_stA0Rk, lit_stA0Cks, lit_seed1, lit_stA1Cks, lit_seed2, lit_stA2Cks,
   lit_stBPrk, lit_rkB3, lit_cksB3,
   lit_selfAPrk, lit_selfARk, lit_selfACkr, lit_selfASeed, lit_selfACk1,
   lit_tg36_prk, lit_tg36_ck, lit_tg36_mk, lit_tg36_iv, lit_tg36_fmac,
   lit_tg45_prk, lit_tg45_ck, lit_tg45_mk, lit_tg45_iv, lit_tg45_fmac,
   lit_tg72_prk, lit_tg72_ck, lit_tg72_mk, lit_tg72_iv, lit_tg72_fmac,
   lit_tg78_prk, lit_tg78_ck, lit_tg78_mk, lit_tg78_iv, lit_tg78_fmac,
   lit_tg84_prk, lit_tg84_ck, lit_tg84_mk, lit_tg84_iv, lit_tg84_fmac,
   lit_tg90_prk, lit_tg90_ck, lit_tg90_mk, lit_tg90_iv, lit_tg90_fmac,
   lit_tg96_prk, lit_tg96_ck, lit_tg96_mk, lit_tg96_iv, lit_tg96_fmac]

private theorem dhsBPk_ne_clean32b_bool :
    clean32bLits.all (fun x => x != lit_dhsBPk) = true := by
  rfl_kernel

private theorem ne_dhsBPk_of_mem {x : HwBytes} (hx : x ∈ clean32bLits) : x ≠ lit_dhsBPk :=
  bne_iff_ne.mp (List.all_eq_true.mp dhsBPk_ne_clean32b_bool x hx)

private theorem noBytes_dhsBPk_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hle : dhsBClean ≤ stA0Clean.dhs)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ∀ t ∈ prefixTerms r tr vis ++
        (m1Clean 64 ::
          (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
            (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64))),
      NoBytes interp S (gClean g) lit_dhsBPk t := by
  have ht32 : lit_dhsBPk.length = 32 := by decide +kernel
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hγ_seed1, hγ_seed2, hγ_selfASeed⟩ := seed_gammas_clean hc hReal hSpqr hp hsetup
  have hlen := setupTrace_r0_len
  -- Core leaf gammas and `NoBytes`
  have hγ_ikA : gamma interp S (gClean g) ikASkClean = setup.aliceId := hb.ikASk.1
  have hγ_ikB : gamma interp S (gClean g) ikBSkClean = setup.bobId := hb.ikBSk.1
  have hγ_spk : gamma interp S (gClean g) spkBSkClean = setup.spk := hb.spkBSk.1
  have hγ_pqsk : gamma interp S (gClean g) pqskBClean = bs_pqskB := hb.pqskB.1
  have hγ_ekSk : gamma interp S (gClean g) (randTerm 22 32) = dagBytes 67 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_ent : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_dhsA : gamma interp S (gClean g) (randTerm 24 32) = dagBytes 72 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_dhsB : gamma interp S (gClean g) dhsBClean = dagBytes 127 := hb.dhsBSk.1
  have hγ_pt1 : gamma interp S (gClean g) (randTerm 31 32) = bs_pt1 := hb.pt1.1
  have hγ_pt2 : gamma interp S (gClean g) (randTerm 38 32) = bs_pt2 := hb.pt2.1
  have hγ_c1 : gamma interp S (gClean g) (randTerm 32 64) = ev1.coins.take 64 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hγ_c2 : gamma interp S (gClean g) (randTerm 39 64) = ev2.coins.take 64 :=
    gamma_randTerm_nz interp S (gClean g) (by decide)
  have hnb_ikA : NoBytes interp S (gClean g) lit_dhsBPk ikASkClean :=
    noBytes_randTerm (by decide) (by rw [hγ_ikA]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ikB : NoBytes interp S (gClean g) lit_dhsBPk ikBSkClean :=
    noBytes_randTerm (by decide) (by rw [hγ_ikB]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_spk : NoBytes interp S (gClean g) lit_dhsBPk spkBSkClean :=
    noBytes_randTerm (by decide) (by rw [hγ_spk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_pqsk : NoBytes interp S (gClean g) lit_dhsBPk pqskBClean :=
    noBytes_randTerm (by decide) (by
      intro heq; have h := congrArg List.length (hγ_pqsk.symm.trans heq)
      rw [ht32] at h; exact absurd h (by decide +kernel))
  have hnb_ekSk : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 22 32) :=
    noBytes_randTerm (by decide) (by rw [hγ_ekSk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ent : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 23 32) :=
    noBytes_randTerm (by decide) (by rw [hγ_ent]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dhsA : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 24 32) :=
    noBytes_randTerm (by decide) (by rw [hγ_dhsA]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dhsB : NoBytes interp S (gClean g) lit_dhsBPk dhsBClean :=
    noBytes_randTerm (by decide) (by
      change gamma interp S (gClean g) dhsBClean ≠ lit_dhsBPk
      rw [hγ_dhsB]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_pt1 : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 31 32) :=
    noBytes_randTerm (by decide) (by
      intro heq; have h := congrArg List.length (hγ_pt1.symm.trans heq)
      rw [ht32] at h; exact absurd h (by decide +kernel))
  have hnb_pt2 : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 38 32) :=
    noBytes_randTerm (by decide) (by
      intro heq; have h := congrArg List.length (hγ_pt2.symm.trans heq)
      rw [ht32] at h; exact absurd h (by decide +kernel))
  have hnb_c1 : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 32 64) :=
    noBytes_randTerm (by decide) (by
      intro heq; have h := congrArg List.length (hγ_c1.symm.trans heq)
      rw [ht32] at h; exact absurd h (by decide +kernel))
  have hnb_c2 : NoBytes interp S (gClean g) lit_dhsBPk (randTerm 39 64) :=
    noBytes_randTerm (by decide) (by
      intro heq; have h := congrArg List.length (hγ_c2.symm.trans heq)
      rw [ht32] at h; exact absurd h (by decide +kernel))
  -- DH public keys (`dhKeysSkr5`)
  have hγ_ikAPk : gamma interp S (gClean g) ikAPkClean = lit_ikAPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikA]; decide +kernel), hγ_ikA, cert_ikAPk]
  have hγ_ikBPk : gamma interp S (gClean g) ikBPkClean = lit_ikBPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikB]; decide +kernel), hγ_ikB, cert_ikBPk]
  have hγ_spkPk : gamma interp S (gClean g) spkBPkClean = lit_spkBPk :=
    hb.spkBPk.1.trans lit_spkBPk_eq_dag.symm
  have hγ_ekPk : gamma interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 22 32)) = lit_ekPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ekSk]; decide +kernel), hγ_ekSk, cert_ekPk]
  have hγ_dhsAPk : gamma interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 24 32)) = lit_dhsAPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_dhsA]; decide +kernel), hγ_dhsA, cert_dhsAPk]
  have hnb_ikAPk : NoBytes interp S (gClean g) lit_dhsBPk (DY.DiffieHellman.dhPk ikASkClean) :=
    noBytes_dhPk hReal (by rw [hγ_ikA]; decide +kernel) hnb_ikA
      (by rw [hγ_ikA, cert_ikAPk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ikBPk : NoBytes interp S (gClean g) lit_dhsBPk (DY.DiffieHellman.dhPk ikBSkClean) :=
    noBytes_dhPk hReal (by rw [hγ_ikB]; decide +kernel) hnb_ikB
      (by rw [hγ_ikB, cert_ikBPk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_spkPk : NoBytes interp S (gClean g) lit_dhsBPk (DY.DiffieHellman.dhPk spkBSkClean) :=
    noBytes_dhPk hReal (by rw [hγ_spk]; decide +kernel) hnb_spk
      (by rw [hγ_spk, cert_spkBPk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ekPk : NoBytes interp S (gClean g) lit_dhsBPk (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
    noBytes_dhPk hReal (by rw [hγ_ekSk]; decide +kernel) hnb_ekSk
      (by rw [hγ_ekSk, cert_ekPk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dhsAPk : NoBytes interp S (gClean g) lit_dhsBPk (DY.DiffieHellman.dhPk (randTerm 24 32)) :=
    noBytes_dhPk hReal (by rw [hγ_dhsA]; decide +kernel) hnb_dhsA
      (by rw [hγ_dhsA, cert_dhsAPk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  -- Literals
  have hγ_zero : gamma interp S (gClean g) DY.Libsignal.TripleRatchet.zeroSalt =
      List.replicate 32 0x00#8 := by
    unfold DY.Libsignal.TripleRatchet.zeroSalt; rw [gamma_literalToBytes_eq]; decide +kernel
  have hγ_zeroSpqr : gamma interp S (gClean g) DY.Spqr.zeroKey = List.replicate 32 0x00#8 := by
    unfold DY.Spqr.zeroKey; rw [gamma_literalToBytes_eq]; decide +kernel
  have hγ_disc : gamma interp S (gClean g) DY.Libsignal.PQXDH.discontinuity =
      List.replicate 32 0xff#8 := by
    unfold DY.Libsignal.PQXDH.discontinuity; rw [gamma_literalToBytes_eq]; decide +kernel
  have hγ_pqLbl : gamma interp S (gClean g) DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLblFast := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel lit
    rw [gamma_literalToBytes_eq, toUTF8_eq_utf8Encode]; decide +kernel
  have hγ_wrLbl : gamma interp S (gClean g) (lit "WhisperRatchet") = wrLblFast := by
    unfold lit; rw [gamma_literalToBytes_eq, toUTF8_eq_utf8Encode]; decide +kernel
  have hb1 : gamma interp S (gClean g) (litByte 1) = [0x01#8] := gamma_litByte_eq interp S (gClean g) 1
  have hb2 : gamma interp S (gClean g) (litByte 2) = [0x02#8] := gamma_litByte_eq interp S (gClean g) 2
  have hb3 : gamma interp S (gClean g) (litByte 3) = [0x03#8] := gamma_litByte_eq interp S (gClean g) 3
  have hnb_zero : NoBytes interp S (gClean g) lit_dhsBPk DY.Libsignal.TripleRatchet.zeroSalt :=
    noBytes_lit_ne (by
      rw [← gamma_literalToBytes_eq interp S (gClean g)]
      change gamma interp S (gClean g) DY.Libsignal.TripleRatchet.zeroSalt ≠ lit_dhsBPk
      rw [hγ_zero]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_zeroSpqr : NoBytes interp S (gClean g) lit_dhsBPk DY.Spqr.zeroKey :=
    noBytes_lit_ne (by
      rw [← gamma_literalToBytes_eq interp S (gClean g)]
      change gamma interp S (gClean g) DY.Spqr.zeroKey ≠ lit_dhsBPk
      rw [hγ_zeroSpqr]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_disc : NoBytes interp S (gClean g) lit_dhsBPk DY.Libsignal.PQXDH.discontinuity :=
    noBytes_lit_ne (by
      rw [← gamma_literalToBytes_eq interp S (gClean g)]
      change gamma interp S (gClean g) DY.Libsignal.PQXDH.discontinuity ≠ lit_dhsBPk
      rw [hγ_disc]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_pqLbl : NoBytes interp S (gClean g) lit_dhsBPk DY.Libsignal.PQXDH.pqxdhLabel :=
    noBytes_lit_len (by
      have := hγ_pqLbl; unfold DY.Libsignal.PQXDH.pqxdhLabel lit at this
      rw [gamma_literalToBytes_eq] at this; rw [this, ht32]; decide +kernel)
  have hnb_wrLbl : NoBytes interp S (gClean g) lit_dhsBPk (lit "WhisperRatchet") :=
    noBytes_lit_len (by
      have := hγ_wrLbl; unfold lit at this
      rw [gamma_literalToBytes_eq] at this; rw [this, ht32]; decide +kernel)
  have hnb_b1 : NoBytes interp S (gClean g) lit_dhsBPk (litByte 1) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hnb_b2 : NoBytes interp S (gClean g) lit_dhsBPk (litByte 2) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hnb_b3 : NoBytes interp S (gClean g) lit_dhsBPk (litByte 3) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hnb_ec : NoBytes interp S (gClean g) lit_dhsBPk (DY.Libsignal.PQXDH.litByte DY.Libsignal.PQXDH.ecKeyType) :=
    noBytes_lit_len (by rw [ht32]; decide)
  have hnb_spqrA2B : NoBytes interp S (gClean g) lit_dhsBPk spqrA2B :=
    noBytes_lit_len (by rw [ht32]; decide +kernel)
  have hnb_spqrB2A : NoBytes interp S (gClean g) lit_dhsBPk spqrB2A :=
    noBytes_lit_len (by rw [ht32]; decide +kernel)
  -- `serializedIk`
  have hserA_g : gamma interp S (gClean g) stA0Clean.myIk = [0x05#8] ++ lit_ikAPk :=
    hb.serIkA.1.trans lit_serIkA_eq_dag.symm
  have hserB_g : gamma interp S (gClean g) stA0Clean.peerIk = [0x05#8] ++ lit_ikBPk :=
    hb.serIkB.1.trans lit_serIkB_eq_dag.symm
  have hnb_serIkA : NoBytes interp S (gClean g) lit_dhsBPk stA0Clean.myIk := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure DY.Libsignal.PQXDH.serializedIk DY.Libsignal.PQXDH.encodeEC
    refine noBytes_concat_len hnb_ec hnb_ikAPk ?_
    have h5 : (gamma interp S (gClean g) (DY.Libsignal.PQXDH.litByte DY.Libsignal.PQXDH.ecKeyType)).length = 1 := by
      unfold DY.Libsignal.PQXDH.litByte; rw [gamma_literalToBytes_eq]; rfl
    rw [h5]; change 1 + (gamma interp S (gClean g) ikAPkClean).length ≠ lit_dhsBPk.length
    rw [hγ_ikAPk, ht32]; decide +kernel
  have hnb_serIkB : NoBytes interp S (gClean g) lit_dhsBPk stA0Clean.peerIk := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure DY.Libsignal.PQXDH.serializedIk DY.Libsignal.PQXDH.encodeEC
    refine noBytes_concat_len hnb_ec hnb_ikBPk ?_
    have h5 : (gamma interp S (gClean g) (DY.Libsignal.PQXDH.litByte DY.Libsignal.PQXDH.ecKeyType)).length = 1 := by
      unfold DY.Libsignal.PQXDH.litByte; rw [gamma_literalToBytes_eq]; rfl
    rw [h5]; change 1 + (gamma interp S (gClean g) ikBPkClean).length ≠ lit_dhsBPk.length
    rw [hγ_ikBPk, ht32]; decide +kernel
  -- Kyber PK, CT, SS
  have hγ_pqpk : gamma interp S (gClean g) pqpkBClean = setup.kyberPk := by
    have h6 := hsetup.2.1 r.pqpkPubTerm (by simp)
    unfold ProtocolSetup.pqpkPubTerm at h6
    rw [hp.hpqpkPub, setupPublic_eq_of_fits hp 6, setupPublic_r0_6] at h6
    have heq : gamma interp S (gClean g) pqpkBClean = gamma interp S g pqpkBClean := by
      unfold gamma gamma' pqpkBClean pqskBClean
      change ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean g))).bytes =
        ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) _,
          DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) _]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
        DY.Libsignal.Composed.Refinement.opaqueNode]
      have hr16 : gamma interp S (gClean g) (randTerm 16 64) = gamma interp S g (randTerm 16 64) := by
        rw [gamma_randTerm_nz interp S (gClean g) (by decide),
            gamma_randTerm_nz interp S g (by decide), gClean_σ_lt22 g (by decide)]
      change S.kemPk (gamma interp S (gClean g) (randTerm 16 64)) =
        S.kemPk (gamma interp S g (randTerm 16 64))
      rw [hr16]
    rw [heq, h6]
  have hnb_pqpk : NoBytes interp S (gClean g) lit_dhsBPk pqpkBClean := noBytes_kemPk hnb_pqsk
  have hnb_ct : NoBytes interp S (gClean g) lit_dhsBPk oClean.ct := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement
    dsimp only
    intro y hy
    rw [gamma'_kemEncap_fst_real S (gClean g) hReal
      (by rw [hγ_pqpk]; decide +kernel) (by rw [hγ_ent]; decide +kernel)
      (by rw [hγ_pqpk, hγ_ent]; exact cert_kyber_enc)] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · intro heq; have h := congrArg List.length heq; dsimp only at h; rw [ht32] at h; exact absurd h (by decide +kernel)
    · exact hnb_pqpk y h1
    · exact hnb_ent y h2
  have hγ_kemSs : gamma interp S (gClean g) (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 =
      dagBytes 71 :=
    congrArg ConcretizedTerm.bytes (gamma'_kemEncap_snd_real S (gClean g) hReal
      (by rw [hγ_pqpk]; decide +kernel) (by rw [hγ_ent]; decide +kernel)
      (by rw [hγ_pqpk, hγ_ent]; exact cert_kyber_enc))
  have hnb_kemSs : NoBytes interp S (gClean g) lit_dhsBPk
      (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2 := by
    intro y hy
    rw [gamma'_kemEncap_snd_real S (gClean g) hReal
      (by rw [hγ_pqpk]; decide +kernel) (by rw [hγ_ent]; decide +kernel)
      (by rw [hγ_pqpk, hγ_ent]; exact cert_kyber_enc)] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | h1 | h2
    · exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp)
    · exact hnb_pqpk y h1
    · exact hnb_ent y h2
  -- DH agreements (5 symmetric + `dhBob` using `hle`)
  have hγ_dh1 : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean ikASkClean) = lit_dh1 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ikA]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_ikA, hγ_spk, cert_spkBPk, cert_dh1]
  have hγ_dh2 : gamma interp S (gClean g) (DY.X25519.agree ikBPkClean (randTerm 22 32)) = lit_dh2 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ekSk]; decide +kernel)
      (by rw [hγ_ikB]; decide +kernel), hγ_ekSk, hγ_ikB, cert_ikBPk, cert_dh2]
  have hγ_dh3 : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean (randTerm 22 32)) = lit_dh3 := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_ekSk]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_ekSk, hγ_spk, cert_spkBPk, cert_dh3]
  have hγ_dhInit : gamma interp S (gClean g) (DY.X25519.agree spkBPkClean (randTerm 24 32)) = lit_dhInit := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_dhsA]; decide +kernel)
      (by rw [hγ_spk]; decide +kernel), hγ_dhsA, hγ_spk, cert_spkBPk, cert_dhInit]
  have hγ_dhSelfA : gamma interp S (gClean g)
      (DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) (randTerm 24 32)) = lit_dhSelfA := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_dhsA]; decide +kernel)
      (by rw [hγ_dhsA]; decide +kernel), hγ_dhsA, cert_dhsAPk, cert_dhSelfA]
  have hγ_dhBob : gamma interp S (gClean g)
      (DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) dhsBClean) = lit_dhBob := by
    rw [gamma_agree_dhPk_real S (gClean g) hc hReal (by rw [hγ_dhsB]; decide +kernel)
      (by rw [hγ_dhsA]; decide +kernel), hγ_dhsB, hγ_dhsA, cert_dhsAPk, cert_dhBob]
  have hnb_dh1 := noBytes_agree_both hc hReal (by rw [hγ_ikA]; decide +kernel)
    (by rw [hγ_spk]; decide +kernel) hnb_ikA hnb_spk hnb_ikAPk hnb_spkPk
    (by rw [hγ_dh1]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dh2 := noBytes_agree_both hc hReal (by rw [hγ_ekSk]; decide +kernel)
    (by rw [hγ_ikB]; decide +kernel) hnb_ekSk hnb_ikB hnb_ekPk hnb_ikBPk
    (by rw [hγ_dh2]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dh3 := noBytes_agree_both hc hReal (by rw [hγ_ekSk]; decide +kernel)
    (by rw [hγ_spk]; decide +kernel) hnb_ekSk hnb_spk hnb_ekPk hnb_spkPk
    (by rw [hγ_dh3]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dhInit := noBytes_agree_both hc hReal (by rw [hγ_dhsA]; decide +kernel)
    (by rw [hγ_spk]; decide +kernel) hnb_dhsA hnb_spk hnb_dhsAPk hnb_spkPk
    (by rw [hγ_dhInit]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_dhSelfA := noBytes_agree_both hc hReal (by rw [hγ_dhsA]; decide +kernel)
    (by rw [hγ_dhsA]; decide +kernel) hnb_dhsA hnb_dhsA hnb_dhsAPk hnb_dhsAPk
    (by rw [hγ_dhSelfA]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hle' : dhsBClean ≤ randTerm 24 32 := by
    have h : stA0Clean.dhs = randTerm 24 32 := by rw [stA0Clean_eq_pure]; rfl
    rwa [h] at hle
  have hnb_dhBob := noBytes_agree_of_le hReal hle' (by rw [hγ_dhsB]; decide +kernel)
    (by rw [hγ_dhsA]; decide +kernel) hnb_dhsB hnb_dhsAPk
    (by rw [hγ_dhsB, hγ_dhsAPk, cert_dhBob]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  -- PQXDH KDF (`oClean.keys.{rk, ck, pqr}`)
  have hnb_ikm : NoBytes interp S (gClean g) lit_dhsBPk
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree spkBPkClean ikASkClean)
        (DY.X25519.agree ikBPkClean (randTerm 22 32))
        (DY.X25519.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2) := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    refine noBytes_concat_len hnb_disc
      (noBytes_concat_len hnb_dh1
        (noBytes_concat_len hnb_dh2
          (noBytes_concat_len hnb_dh3 hnb_kemSs (by rw [hγ_dh3, hγ_kemSs, ht32]; decide +kernel))
          (by rw [hγ_dh2, gamma_concat, List.length_append, hγ_dh3, hγ_kemSs, ht32]; decide +kernel))
        (by rw [hγ_dh1, gamma_concat, gamma_concat, List.length_append, List.length_append,
              hγ_dh2, hγ_dh3, hγ_kemSs, ht32]; decide +kernel))
      (by rw [hγ_disc, gamma_concat, gamma_concat, gamma_concat,
            List.length_append, List.length_append, List.length_append,
            hγ_dh1, hγ_dh2, hγ_dh3, hγ_kemSs, ht32]; decide +kernel)
  have hγ_ikm : gamma interp S (gClean g)
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree spkBPkClean ikASkClean)
        (DY.X25519.agree ikBPkClean (randTerm 22 32))
        (DY.X25519.agree spkBPkClean (randTerm 22 32)) none
        (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2) =
      List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71))) := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm
    rw [gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hγ_disc, hγ_dh1, hγ_dh2, hγ_dh3, hγ_kemSs]
  have hγ_pqPrk : gamma interp S (gClean g)
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.X25519.agree spkBPkClean ikASkClean)
          (DY.X25519.agree ikBPkClean (randTerm 22 32))
          (DY.X25519.agree spkBPkClean (randTerm 22 32)) none
          (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) = lit_pqPrk := by
    rw [gamma_hmac_real S (gClean g) hReal, hγ_zero, hγ_ikm, cert_pqPrk]
  have hnb_pqPrk := noBytes_hmac hReal hnb_zero hnb_ikm
    (by rw [hγ_zero, hγ_ikm, cert_pqPrk]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_pq1 := noBytes_concat_len hnb_pqLbl hnb_b1 (by rw [hγ_pqLbl, hb1, ht32]; decide +kernel)
  have hnb_pq2 := noBytes_concat_len hnb_pqLbl hnb_b2 (by rw [hγ_pqLbl, hb2, ht32]; decide +kernel)
  have hnb_pq3 := noBytes_concat_len hnb_pqLbl hnb_b3 (by rw [hγ_pqLbl, hb3, ht32]; decide +kernel)
  have hγ_keysRk : gamma interp S (gClean g) oClean.keys.rk = lit_keysRk := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map]
    rw [gamma_hmac_real S (gClean g) hReal, show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
        gamma_concat, hγ_pqLbl, hb1, cert_keysRk]
  have hnb_keysRk : NoBytes interp S (gClean g) lit_dhsBPk oClean.keys.rk := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map]
    exact noBytes_hmac hReal hnb_pqPrk hnb_pq1
      (by rw [show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
              gamma_concat, hγ_pqLbl, hb1, cert_keysRk]
          exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hγ_keysCk : gamma interp S (gClean g) oClean.keys.ck = lit_keysCk := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map]
    rw [gamma_hmac_real S (gClean g) hReal, show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
        gamma_concat, gamma_hmac_real S (gClean g) hReal,
        show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
        gamma_concat, gamma_concat, hγ_pqLbl, hb1, hb2, cert_keysRk, cert_keysCk]
  have hnb_keysCk : NoBytes interp S (gClean g) lit_dhsBPk oClean.keys.ck := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map]
    have hrk_nb' : NoBytes interp S (gClean g) lit_dhsBPk oCleanPure.keys.rk := by
      rw [← oClean_eq_pure]; exact hnb_keysRk
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf at hrk_nb'
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map] at hrk_nb'
    have hcc := noBytes_concat_len hrk_nb' hnb_pq2 (by
      rw [gamma_hmac_real S (gClean g) hReal, show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
          gamma_concat, gamma_concat, hγ_pqLbl, hb1, hb2, cert_keysRk, ht32]; decide +kernel)
    exact noBytes_hmac hReal hnb_pqPrk hcc
      (by rw [show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
              gamma_concat, gamma_hmac_real S (gClean g) hReal,
              show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
              gamma_concat, gamma_concat, hγ_pqLbl, hb1, hb2, cert_keysRk, cert_keysCk]
          exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_keysPqr : NoBytes interp S (gClean g) lit_dhsBPk oClean.keys.pqr := by
    rw [oClean_eq_pure]; unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock3, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map]
    have hck_nb' : NoBytes interp S (gClean g) lit_dhsBPk oCleanPure.keys.ck := by
      rw [← oClean_eq_pure]; exact hnb_keysCk
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf at hck_nb'
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map] at hck_nb'
    have hck_g' : gamma interp S (gClean g) oCleanPure.keys.ck = lit_keysCk := by
      rw [← oClean_eq_pure]; exact hγ_keysCk
    unfold oCleanPure DY.Libsignal.PQXDH.aliceAgreement DY.Libsignal.PQXDH.pqxdhKdf at hck_g'
    dsimp only [DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hkdfBlock1, Option.map] at hck_g'
    have hcc := noBytes_concat_len hck_nb' hnb_pq3 (by
      rw [hck_g', gamma_concat, hγ_pqLbl, hb3, ht32]; decide +kernel)
    exact noBytes_hmac hReal hnb_pqPrk hcc (by
      rw [show gamma interp S (gClean g) _ = lit_pqPrk from hγ_pqPrk,
          gamma_concat, hck_g', gamma_concat, hγ_pqLbl, hb3, cert_keysPqr]
      exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  -- Helper for `createChain`
  have hnb_wr1 := noBytes_concat_len hnb_wrLbl hnb_b1 (by rw [hγ_wrLbl, hb1, ht32]; decide +kernel)
  have hnb_wr2 := noBytes_concat_len hnb_wrLbl hnb_b2 (by rw [hγ_wrLbl, hb2, ht32]; decide +kernel)
  have mkCreateChain : ∀ {rk dh : DY.Bytes} {bsRk bsDh prk rk' ck' : HwBytes},
      gamma interp S (gClean g) rk = bsRk → NoBytes interp S (gClean g) lit_dhsBPk rk →
      gamma interp S (gClean g) dh = bsDh → NoBytes interp S (gClean g) lit_dhsBPk dh →
      hmacSha256Fast bsRk bsDh = prk → prk ≠ lit_dhsBPk →
      hmacSha256Fast prk (wrLblFast ++ [0x01#8]) = rk' → rk' ≠ lit_dhsBPk → rk'.length = 32 →
      hmacSha256Fast prk (rk' ++ (wrLblFast ++ [0x02#8])) = ck' → ck' ≠ lit_dhsBPk →
      (gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.kdfRk rk dh).1 = rk' ∧
       NoBytes interp S (gClean g) lit_dhsBPk (DY.Libsignal.TripleRatchet.kdfRk rk dh).1) ∧
      (gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.kdfRk rk dh).2 = ck' ∧
       NoBytes interp S (gClean g) lit_dhsBPk (DY.Libsignal.TripleRatchet.kdfRk rk dh).2) := by
    intro rk dh bsRk bsDh prk rk' ck' hrk_g hrk_nb hdh_g hdh_nb hprk hprk_ne hrk' hrk'_ne hrk32 hck' hck'_ne
    unfold DY.Libsignal.TripleRatchet.kdfRk DY.Libsignal.TripleRatchet.hkdfBlock1
      DY.Libsignal.TripleRatchet.hkdfBlock2
    dsimp only
    have hp_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac rk dh) = prk := by
      rw [gamma_hmac_real S (gClean g) hReal, hrk_g, hdh_g, hprk]
    have hp_nb := noBytes_hmac hReal hrk_nb hdh_nb (by rw [hrk_g, hdh_g, hprk]; exact hprk_ne)
    have hr_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac rk dh) (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))) = rk' := by
      rw [gamma_hmac_real S (gClean g) hReal, hp_g, gamma_concat, hγ_wrLbl, hb1, hrk']
    have hr_nb := noBytes_hmac hReal hp_nb hnb_wr1
      (by rw [hp_g, gamma_concat, hγ_wrLbl, hb1, hrk']; exact hrk'_ne)
    have hcc := noBytes_concat_len hr_nb hnb_wr2 (by
      rw [hr_g, gamma_concat, hγ_wrLbl, hb2, ht32]
      have h15 : (wrLblFast ++ [0x02#8]).length = 15 := by decide +kernel
      omega)
    have hc_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac rk dh)
        (DY.Concat.concat
          (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.hmac rk dh)
            (DY.Concat.concat (lit "WhisperRatchet") (litByte 1)))
          (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))) = ck' := by
      rw [gamma_hmac_real S (gClean g) hReal, hp_g, gamma_concat, hr_g, gamma_concat, hγ_wrLbl, hb2, hck']
    have hc_nb := noBytes_hmac hReal hp_nb hcc
      (by rw [hp_g, gamma_concat, hr_g, gamma_concat, hγ_wrLbl, hb2, hck']; exact hck'_ne)
    exact ⟨⟨hr_g, hr_nb⟩, ⟨hc_g, hc_nb⟩⟩
  -- `stA0Clean`, `stA1Clean`, `stA2Clean`, `stB3Clean`, `stB4Clean` fields
  have ⟨⟨hγ_stA0Rk, hnb_stA0Rk⟩, ⟨hγ_stA0Cks, hnb_stA0Cks⟩⟩ :=
    mkCreateChain hγ_keysRk hnb_keysRk hγ_dhInit hnb_dhInit
      cert_stA0Prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      cert_stA0Rk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_stA0Cks (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hstA0_rk_eq : stA0Clean.rk = (DY.Libsignal.TripleRatchet.kdfRk oClean.keys.rk
      (DY.X25519.agree spkBPkClean (randTerm 24 32))).1 := by
    rw [stA0Clean_eq_pure, oClean_eq_pure]; rfl
  have hstA0_cks_eq : stA0Clean.cks = (DY.Libsignal.TripleRatchet.kdfRk oClean.keys.rk
      (DY.X25519.agree spkBPkClean (randTerm 24 32))).2 := by
    rw [stA0Clean_eq_pure, oClean_eq_pure]; rfl
  rw [← hstA0_rk_eq] at hγ_stA0Rk hnb_stA0Rk
  rw [← hstA0_cks_eq] at hγ_stA0Cks hnb_stA0Cks
  have hnb_stA0Sid : NoBytes interp S (gClean g) lit_dhsBPk stA0Clean.sid := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure
    refine noBytes_concat_len hnb_dhsAPk (by rw [← oClean_eq_pure]; exact hnb_keysRk) ?_
    rw [← oClean_eq_pure, hγ_dhsAPk, hγ_keysRk, ht32]; decide +kernel
  have hnb_spqrA0 : NoBytes interp S (gClean g) lit_dhsBPk stA0Clean.spqr := by
    rw [stA0Clean_eq_pure]; unfold stA0CleanPure
    exact noBytes_spqrInit (by rw [← oClean_eq_pure]; exact hnb_keysPqr) hnb_spqrA2B
  have ⟨hnb_spqrA1, hnb_salt1, hnb_pqm1⟩ :
      NoBytes interp S (gClean g) lit_dhsBPk (DY.Spqr.spqrSend stA0Clean.spqr (randTerm 32 64)).1 ∧
      NoBytes interp S (gClean g) lit_dhsBPk (DY.Spqr.spqrSend stA0Clean.spqr (randTerm 32 64)).2.1 ∧
      NoBytes interp S (gClean g) lit_dhsBPk (DY.Spqr.spqrSend stA0Clean.spqr (randTerm 32 64)).2.2 :=
    noBytes_spqrSend_init ht32 hnb_keysPqr hnb_spqrA2B hnb_c1
  have ⟨hnb_spqrA2, hnb_salt2, hnb_pqm2⟩ :=
    noBytes_spqrSend_step
      (DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
        ({ st := stA0Clean.spqr, coins := randTerm 32 64 } : DY.Spqr.SendState.SubF DY.Bytes))
      hnb_spqrA1 hnb_c2
  have hnb_spqrB0 : NoBytes interp S (gClean g) lit_dhsBPk spqrB0Clean :=
    noBytes_spqrInit hnb_keysPqr hnb_spqrB2A
  have hnb_spqrB3 : NoBytes interp S (gClean g) lit_dhsBPk (spqrB3Clean 64 64) :=
    noBytes_spqrRecvState hnb_spqrB0 hnb_pqm2
  have hnb_spqrB4 : NoBytes interp S (gClean g) lit_dhsBPk (spqrB4Clean 64 64) :=
    noBytes_spqrRecvState hnb_spqrB3 hnb_pqm1
  -- Chain ratchet steps
  have hnb_seed1 : NoBytes interp S (gClean g) lit_dhsBPk (kdfCk stA0Clean.cks).2 :=
    noBytes_hmac hReal hnb_stA0Cks hnb_b1
      (by rw [hγ_stA0Cks, hb1, cert_seed1]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hγ_stA1Cks : gamma interp S (gClean g) (stA1Clean 64).cks = lit_stA1Cks := by
    unfold stA1Clean localEncState kdfCk; dsimp only
    rw [gamma_hmac_real S (gClean g) hReal, hγ_stA0Cks, hb2, cert_stA1Cks]
  have hnb_stA1Cks : NoBytes interp S (gClean g) lit_dhsBPk (stA1Clean 64).cks :=
    noBytes_hmac hReal hnb_stA0Cks hnb_b2
      (by rw [hγ_stA0Cks, hb2, cert_stA1Cks]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_seed2 : NoBytes interp S (gClean g) lit_dhsBPk (kdfCk (stA1Clean 64).cks).2 :=
    noBytes_hmac hReal hnb_stA1Cks hnb_b1
      (by rw [hγ_stA1Cks, hb1, cert_seed2]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_stA2Cks : NoBytes interp S (gClean g) lit_dhsBPk (stA2Clean 64 64).cks :=
    noBytes_hmac hReal hnb_stA1Cks hnb_b2
      (by rw [hγ_stA1Cks, hb2, cert_stA2Cks]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  -- Bob's ratchet (`rkB3`, `cksB3`) & Alice self-ratchet (`selfARk`, `selfACkr`, `selfASeed`, `selfACk1`)
  have ⟨⟨_, hnb_rkB3⟩, ⟨_, hnb_cksB3⟩⟩ :=
    mkCreateChain hγ_stA0Rk hnb_stA0Rk hγ_dhBob hnb_dhBob
      cert_stBPrk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      cert_rkB3 (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_cksB3 (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hrkB3_eq : rkB3Clean = (DY.Libsignal.TripleRatchet.kdfRk stA0Clean.rk
      (DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) dhsBClean)).1 := by
    unfold rkB3Clean createChain; rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]
  have hcksB3_eq : cksB3Clean = (DY.Libsignal.TripleRatchet.kdfRk stA0Clean.rk
      (DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) dhsBClean)).2 := by
    unfold cksB3Clean createChain; rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]
  rw [← hrkB3_eq] at hnb_rkB3
  rw [← hcksB3_eq] at hnb_cksB3
  have ⟨⟨_, hnb_selfARk⟩, ⟨hγ_selfACkr, hnb_selfACkr⟩⟩ :=
    mkCreateChain hγ_stA0Rk hnb_stA0Rk hγ_dhSelfA hnb_dhSelfA
      cert_selfAPrk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      cert_selfARk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_selfACkr (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hselfA_eq : createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs =
      DY.Libsignal.TripleRatchet.kdfRk stA0Clean.rk
        (DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) (randTerm 24 32)) := by
    unfold createChain
    change DY.Libsignal.TripleRatchet.kdfRk stA0Clean.rk
      (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) stA0Clean.dhs) = _
    rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]
  rw [← hselfA_eq] at hnb_selfARk hγ_selfACkr hnb_selfACkr
  have hnb_selfASeed : NoBytes interp S (gClean g) lit_dhsBPk
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 :=
    noBytes_hmac hReal hnb_selfACkr hnb_b1
      (by rw [hγ_selfACkr, hb1, cert_selfASeed]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_selfACk1 : NoBytes interp S (gClean g) lit_dhsBPk
      (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 :=
    noBytes_hmac hReal hnb_selfACkr hnb_b2
      (by rw [hγ_selfACkr, hb2, cert_selfACk1]; exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  -- `msg1`, `m1`, `msg2`, `m2`: first `trMsgKeys` (3 keys), then `ct`, `wire`, `mac`, `m`!
  have mkMsgKeys : ∀ {salt seed : DY.Bytes} {bsSalt bsSeed prk ck mk iv : HwBytes},
      gamma interp S (gClean g) salt = bsSalt → NoBytes interp S (gClean g) lit_dhsBPk salt →
      gamma interp S (gClean g) seed = bsSeed → NoBytes interp S (gClean g) lit_dhsBPk seed →
      hmacSha256Fast bsSalt bsSeed = prk → prk ≠ lit_dhsBPk →
      hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck → ck ≠ lit_dhsBPk → ck.length = 32 →
      hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk → mk ≠ lit_dhsBPk → mk.length = 32 →
      hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv → iv ≠ lit_dhsBPk →
      (gamma interp S (gClean g) (trMsgKeys salt seed).cipherKey = ck ∧
       NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).cipherKey) ∧
      (gamma interp S (gClean g) (trMsgKeys salt seed).macKey = mk ∧
       NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).macKey) ∧
      (gamma interp S (gClean g) (trMsgKeys salt seed).iv = iv ∧
       NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).iv) := by
    intro salt seed bsSalt bsSeed prk ck mk iv hsalt hnbSalt hseed hnbSeed
      hprk hprk_ne hck hck_ne hck32 hmk hmk_ne hmk32 hiv hiv_ne
    have hwmk_g : gamma interp S (gClean g) (lit "WhisperMessageKeys") = wmkLblFast :=
      wmk_lit_bytes interp S (gClean g)
    have hwmk_nb : NoBytes interp S (gClean g) lit_dhsBPk (lit "WhisperMessageKeys") :=
      noBytes_lit_len (by
        have := hwmk_g; unfold lit at this; rw [gamma_literalToBytes_eq] at this
        rw [this, ht32]; decide +kernel)
    have hw1_g : gamma interp S (gClean g) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) =
        wmkLblFast ++ [0x01#8] := by rw [gamma_concat, hwmk_g, hb1]
    have hw2_g : gamma interp S (gClean g) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) =
        wmkLblFast ++ [0x02#8] := by rw [gamma_concat, hwmk_g, hb2]
    have hw3_g : gamma interp S (gClean g) (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) =
        wmkLblFast ++ [0x03#8] := by rw [gamma_concat, hwmk_g, hb3]
    have hw1_nb := noBytes_concat_len hwmk_nb hnb_b1 (by rw [hwmk_g, hb1, ht32]; decide +kernel)
    have hw2_nb := noBytes_concat_len hwmk_nb hnb_b2 (by rw [hwmk_g, hb2, ht32]; decide +kernel)
    have hw3_nb := noBytes_concat_len hwmk_nb hnb_b3 (by rw [hwmk_g, hb3, ht32]; decide +kernel)
    unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1 DY.Libsignal.TripleRatchet.hkdfBlock2
      DY.Libsignal.TripleRatchet.hkdfBlock3
    dsimp only
    have hp_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac salt seed) = prk := by
      rw [gamma_hmac_real S (gClean g) hReal, hsalt, hseed, hprk]
    have hp_nb := noBytes_hmac hReal hnbSalt hnbSeed (by rw [hsalt, hseed, hprk]; exact hprk_ne)
    have hck_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac salt seed)
        (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))) = ck := by
      rw [gamma_hmac_real S (gClean g) hReal, hp_g, hw1_g, hck]
    have hck_nb := noBytes_hmac hReal hp_nb hw1_nb (by rw [hp_g, hw1_g, hck]; exact hck_ne)
    have hcc2_nb := noBytes_concat_len hck_nb hw2_nb (by
      rw [hck_g, hw2_g, ht32]
      have h19 : (wmkLblFast ++ [0x02#8]).length = 19 := by decide +kernel
      omega)
    have hmk_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac salt seed)
        (DY.Concat.concat
          (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.hmac salt seed)
            (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
          (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))) = mk := by
      rw [gamma_hmac_real S (gClean g) hReal, hp_g, gamma_concat, hck_g, hw2_g, hmk]
    have hmk_nb := noBytes_hmac hReal hp_nb hcc2_nb
      (by rw [hp_g, gamma_concat, hck_g, hw2_g, hmk]; exact hmk_ne)
    have hcc3_nb := noBytes_concat_len hmk_nb hw3_nb (by
      rw [hmk_g, hw3_g, ht32]
      have h19 : (wmkLblFast ++ [0x03#8]).length = 19 := by decide +kernel
      omega)
    have hiv_g : gamma interp S (gClean g) (DY.Libsignal.TripleRatchet.hmac
        (DY.Libsignal.TripleRatchet.hmac salt seed)
        (DY.Concat.concat
          (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.hmac salt seed)
            (DY.Concat.concat
              (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.hmac salt seed)
                (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)))
              (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2))))
          (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)))) = iv := by
      rw [gamma_hmac_real S (gClean g) hReal, hp_g, gamma_concat, hmk_g, hw3_g, hiv]
    have hiv_nb := noBytes_hmac hReal hp_nb hcc3_nb
      (by rw [hp_g, gamma_concat, hmk_g, hw3_g, hiv]; exact hiv_ne)
    exact ⟨⟨hck_g, hck_nb⟩, ⟨hmk_g, hmk_nb⟩, ⟨hiv_g, hiv_nb⟩⟩
  -- `ct1`, `wire1`, `mac1`, `m1`
  have ⟨⟨hck1_g, hck1_nb⟩, ⟨hmk1_g, hmk1_nb⟩, ⟨hiv1_g, hiv1_nb⟩⟩ :=
    mkMsgKeys hb.salt1.1 hnb_salt1 hγ_seed1 hnb_seed1
      cert_tg36_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      cert_tg36_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_tg36_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_tg36_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ct1 : NoBytes interp S (gClean g) lit_dhsBPk (msg1Clean 64).ciphertext :=
    noBytes_symEnc_len hReal (by rw [hck1_g]; decide +kernel) (by rw [hiv1_g]; decide +kernel)
      hck1_nb hiv1_nb hnb_pt1 (by
        change (gamma interp S (gClean g) (msg1Clean 64).ciphertext).length ≠ lit_dhsBPk.length
        rw [hb.ct1.1, ht32]; decide +kernel)
  have hnb_wire1 : NoBytes interp S (gClean g) lit_dhsBPk (msg1Clean 64).wire :=
    noBytes_trWireMsg_len (by rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]; exact hnb_dhsAPk)
      hnb_ct1 hnb_pqm1 (by
        change (gamma interp S (gClean g) (msg1Clean 64).wire).length ≠ lit_dhsBPk.length
        rw [hb.wire1.1, ht32]; decide +kernel)
  have hnb_mac1 : NoBytes interp S (gClean g) lit_dhsBPk (msg1Clean 64).mac := by
    have hbw := noBytes_concat_len hnb_serIkB hnb_wire1
      (by rw [hserB_g, hb.wire1.1, ht32]; decide +kernel)
    have habw := noBytes_concat_len hnb_serIkA hbw
      (by rw [hserA_g, gamma_concat, List.length_append, hserB_g, hb.wire1.1, ht32]; decide +kernel)
    have hfmac := noBytes_hmac hReal hmk1_nb habw (by
      rw [hmk1_g, gamma_concat, gamma_concat, hserA_g, hserB_g, hb.wire1.1, cert_tg36_fmac]
      exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
    exact noBytes_trunc8 hfmac (by omega)
  have hnb_m1 : NoBytes interp S (gClean g) lit_dhsBPk (m1Clean 64) :=
    noBytes_concat_len hnb_wire1 hnb_mac1 (by
      change (gamma interp S (gClean g) (msg1Clean 64).wire).length +
        (gamma interp S (gClean g) (msg1Clean 64).mac).length ≠ lit_dhsBPk.length
      rw [hb.wire1.1, hb.mac1.1, ht32]; decide +kernel)
  -- `ct2`, `wire2`, `mac2`, `m2`
  have ⟨⟨hck2_g, hck2_nb⟩, ⟨hmk2_g, hmk2_nb⟩, ⟨hiv2_g, hiv2_nb⟩⟩ :=
    mkMsgKeys hb.salt2.1 hnb_salt2 hγ_seed2 hnb_seed2
      cert_tg45_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      cert_tg45_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_tg45_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp)) (by decide +kernel)
      cert_tg45_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
  have hnb_ct2 : NoBytes interp S (gClean g) lit_dhsBPk (msg2Clean 64 64).ciphertext :=
    noBytes_symEnc_len hReal (by rw [hck2_g]; decide +kernel) (by rw [hiv2_g]; decide +kernel)
      hck2_nb hiv2_nb hnb_pt2 (by
        change (gamma interp S (gClean g) (msg2Clean 64 64).ciphertext).length ≠ lit_dhsBPk.length
        rw [hb.ct2.1, ht32]; decide +kernel)
  have hnb_wire2 : NoBytes interp S (gClean g) lit_dhsBPk (msg2Clean 64 64).wire :=
    noBytes_trWireMsg_len (by rw [show (stA1Clean 64).dhs = randTerm 24 32 by rw [pure_eqs.2.2.2.1]; rfl]; exact hnb_dhsAPk)
      hnb_ct2 hnb_pqm2 (by
        change (gamma interp S (gClean g) (msg2Clean 64 64).wire).length ≠ lit_dhsBPk.length
        rw [hb.wire2.1, ht32]; decide +kernel)
  have hnb_mac2 : NoBytes interp S (gClean g) lit_dhsBPk (msg2Clean 64 64).mac := by
    have hbw := noBytes_concat_len hnb_serIkB hnb_wire2
      (by rw [hserB_g, hb.wire2.1, ht32]; decide +kernel)
    have habw := noBytes_concat_len hnb_serIkA hbw
      (by rw [hserA_g, gamma_concat, List.length_append, hserB_g, hb.wire2.1, ht32]; decide +kernel)
    have hfmac := noBytes_hmac hReal hmk2_nb habw (by
      rw [hmk2_g, gamma_concat, gamma_concat, hserA_g, hserB_g, hb.wire2.1, cert_tg45_fmac]
      exact ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
    exact noBytes_trunc8 hfmac (by omega)
  have hnb_m2 : NoBytes interp S (gClean g) lit_dhsBPk (m2Clean 64 64) :=
    noBytes_concat_len hnb_wire2 hnb_mac2 (by
      change (gamma interp S (gClean g) (msg2Clean 64 64).wire).length +
        (gamma interp S (gClean g) (msg2Clean 64 64).mac).length ≠ lit_dhsBPk.length
      rw [hb.wire2.1, hb.mac2.1, ht32]; decide +kernel)
  -- `storedStates` via `serialize_localTR_memo`
  have hnb_str : ∀ s : String, s = "alice" ∨ s = "bob" →
      ∀ t ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s,
        NoBytes interp S (gClean g) lit_dhsBPk t := by
    intro s hs t ht
    rcases hs with rfl | rfl
    · rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide] at ht
      simp only [slowNat_serialize_succ, slowNat_serialize_zero] at ht
      obtain ⟨bT, _, hbT, hserT⟩ := bool_serialize_singleton_head true
      obtain ⟨bF, _, hbF, hserF⟩ := bool_serialize_singleton_head false
      rw [hserT, hserF] at ht
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbF, ht32]; decide)
      · exact noBytes_lit_len (by rw [ofByteArray_len, alice_utf8_size, ht32]; decide)
    · rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide] at ht
      simp only [slowNat_serialize_succ, slowNat_serialize_zero] at ht
      obtain ⟨bT, _, hbT, hserT⟩ := bool_serialize_singleton_head true
      obtain ⟨bF, _, hbF, hserF⟩ := bool_serialize_singleton_head false
      rw [hserT, hserF] at ht
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbT, ht32]; decide)
      · exact noBytes_lit_len (by rw [hbF, ht32]; decide)
      · exact noBytes_lit_len (by rw [ofByteArray_len, bob_utf8_size, ht32]; decide)
  have hnb_bool : ∀ b : Bool,
      ∀ t ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
        NoBytes interp S (gClean g) lit_dhsBPk t := by
    intro b t ht
    obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
    rw [hser] at ht; rcases List.mem_singleton.mp ht with rfl
    exact noBytes_lit_len (by rw [hba, ht32]; cases b <;> decide)
  have hnb_state : ∀ ls : DY.PersistentLocalState.LocalState TRState,
      (ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
       ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
       ls = ⟨"bob", stB4Clean 64 64⟩) →
      NoBytes interp S (gClean g) lit_dhsBPk (DY.Comparse.serialize ls) := by
    intro ls hls y hy
    rcases serialize_localTR_memo interp S (gClean g) ls hy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
    · have hp_nb : NoBytes interp S (gClean g) lit_dhsBPk p := by
        unfold trStateProxyRoots at hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap] at hp
        have hst_parts :
            (ls.participant = "alice" ∨ ls.participant = "bob") ∧
            (ls.state.peer = "alice" ∨ ls.state.peer = "bob") ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.myIk ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.peerIk ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.rk ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.dhs ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.cks ∧
            (ls.state.ns = 0 ∨ ls.state.ns = 1 ∨ ls.state.ns = 2) ∧
            (ls.state.pn = 0 ∨ ls.state.pn = 1 ∨ ls.state.pn = 2) ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.sid ∧
            (ls.state.rIdx = 0 ∨ ls.state.rIdx = 1 ∨ ls.state.rIdx = 2) ∧
            NoBytes interp S (gClean g) lit_dhsBPk ls.state.spqr ∧
            (∀ c ∈ ls.state.recv,
              NoBytes interp S (gClean g) lit_dhsBPk c.ratchetKey ∧
              NoBytes interp S (gClean g) lit_dhsBPk c.chainKey ∧
              (c.index = 0 ∨ c.index = 1 ∨ c.index = 2) ∧
              (c.rIdx = 1 ∨ c.rIdx = 2)) := by
          rcases hls with rfl | rfl | rfl | rfl | rfl
          · exact ⟨Or.inl rfl, Or.inr rfl, hnb_serIkA, hnb_serIkB, hnb_stA0Rk,
              by rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]; exact hnb_dhsA,
              hnb_stA0Cks, Or.inl rfl, Or.inl rfl, hnb_stA0Sid, Or.inr (Or.inl rfl), hnb_spqrA0,
              fun c hc => by
                simp only [stA0Clean, localAliceStartState, List.mem_singleton] at hc; subst hc
                exact ⟨by rw [oClean_eq_pure]; exact hnb_spkPk, hnb_keysCk, Or.inl rfl, Or.inl rfl⟩⟩
          · exact ⟨Or.inl rfl, Or.inr rfl, hnb_serIkA, hnb_serIkB, hnb_stA0Rk,
              by rw [show (stA1Clean 64).dhs = randTerm 24 32 by rw [pure_eqs.2.2.2.1]; rfl]; exact hnb_dhsA,
              hnb_stA1Cks, Or.inr (Or.inl rfl), Or.inl rfl, hnb_stA0Sid, Or.inr (Or.inl rfl), hnb_spqrA1,
              fun c hc => by
                simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hc; subst hc
                exact ⟨by rw [oClean_eq_pure]; exact hnb_spkPk, hnb_keysCk, Or.inl rfl, Or.inl rfl⟩⟩
          · exact ⟨Or.inl rfl, Or.inr rfl, hnb_serIkA, hnb_serIkB, hnb_stA0Rk,
              by rw [show (stA2Clean 64 64).dhs = randTerm 24 32 by rw [pure_eqs.2.2.2.2.2.2.2.2.2.1]; rfl]; exact hnb_dhsA,
              hnb_stA2Cks, Or.inr (Or.inr rfl), Or.inl rfl, hnb_stA0Sid, Or.inr (Or.inl rfl), hnb_spqrA2,
              fun c hc => by
                simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.mem_singleton] at hc; subst hc
                exact ⟨by rw [oClean_eq_pure]; exact hnb_spkPk, hnb_keysCk, Or.inl rfl, Or.inl rfl⟩⟩
          · exact ⟨Or.inr rfl, Or.inl rfl, hnb_serIkB, hnb_serIkA, hnb_rkB3, hnb_dhsB, hnb_cksB3,
              Or.inl rfl, Or.inl rfl, hnb_stA0Sid, Or.inr (Or.inr rfl), hnb_spqrB3,
              fun c hc => by
                simp only [stB3Clean, recvChainB3Clean, List.mem_singleton] at hc; subst hc
                exact ⟨by rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]; exact hnb_dhsAPk,
                  hnb_stA2Cks, Or.inr (Or.inr rfl), Or.inr rfl⟩⟩
          · exact ⟨Or.inr rfl, Or.inl rfl, hnb_serIkB, hnb_serIkA, hnb_rkB3, hnb_dhsB, hnb_cksB3,
              Or.inl rfl, Or.inl rfl, hnb_stA0Sid, Or.inr (Or.inr rfl), hnb_spqrB4,
              fun c hc => by
                simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.mem_singleton] at hc; subst hc
                exact ⟨by rw [show stA0Clean.dhs = randTerm 24 32 by rw [stA0Clean_eq_pure]; rfl]; exact hnb_dhsAPk,
                  hnb_stA2Cks, Or.inr (Or.inr rfl), Or.inr rfl⟩⟩
        rcases hst_parts with ⟨hpr, hpe, hmy, hpk, hrk, hdhs, hcks, hns, hpn, hsid, hridx, hspqr, hrecv⟩
        rcases hp with ((((((((((hbt | hbf) | hp1) | hp2) |
            (rfl | rfl | rfl | rfl | rfl)) | hns') | hpn') | rfl) | hridx') |
            (rfl | rfl | rfl | rfl)) | ⟨c, hc_mem, hp_c⟩)
        · exact hnb_bool true p hbt
        · exact hnb_bool false p hbf
        · exact hnb_str _ hpr p hp1
        · exact hnb_str _ hpe p hp2
        · exact hmy
        · exact hpk
        · exact hrk
        · exact hdhs
        · exact hcks
        · exact (noBytes_uint32_small ht32 hns p hns').2
        · exact (noBytes_uint32_small ht32 hpn p hpn').2
        · exact hsid
        · exact (noBytes_slowNat_small ht32 hridx p hridx').2
        · exact hspqr
        · exact noBytes_lit_len (ba := ByteArray.empty)
            (by simp [DY.Libsignal.Composed.Refinement.ofByteArray, ht32])
        · unfold stateAnchorPair
          cases hlast : ls.state.recv.getLast? with
          | none => exact hspqr
          | some cLast => exact (hrecv cLast (List.mem_of_getLast? hlast)).2.1
        · unfold stateAnchorPair
          cases hlast : ls.state.recv.getLast? with
          | none =>
            exact noBytes_lit_len (ba := ByteArray.empty)
              (by simp [DY.Libsignal.Composed.Refinement.ofByteArray, ht32])
          | some cLast =>
            have hcm : cLast ∈ ls.state.recv := List.mem_of_getLast? hlast
            exact noBytes_recvTail_small ht32 (hrecv cLast hcm).2.2.1 (hrecv cLast hcm).2.2.2
        · obtain ⟨hcrk, hcck, hci, hcr⟩ := hrecv c hc_mem
          rcases hp_c with ((rfl | rfl) | hp_i) | hp_r
          · exact hcrk
          · exact hcck
          · exact (noBytes_uint32_small ht32 hci p hp_i).2
          · exact (noBytes_slowNat_small ht32 (by rcases hcr with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2)) p hp_r).2
      exact hp_nb y hmp
    · intro heq
      rw [heq] at hsfx
      exact dhsBPk_not_suffix_0100 (List.IsSuffix.trans (anchor_has_suffix_0100 interp S (gClean g) ls hls) hsfx)
  -- `storedSecrets tr3Clean`
  have hnb_secrets : ∀ u ∈ storedSecrets (tr3Clean 64 64), NoBytes interp S (gClean g) lit_dhsBPk u := by
    rw [storedSecrets_tr3Clean_eq]
    obtain ⟨baF, _, hbaF, hserF⟩ := bool_serialize_singleton_head false
    obtain ⟨baT, _, hbaT, hserT⟩ := bool_serialize_singleton_head true
    subst hbaF; subst hbaT
    have hb0 : 1 ≤ (gamma interp S (gClean g) (DY.Literal.literalToBytes ⟨#[0]⟩)).length ∧
        NoBytes interp S (gClean g) lit_dhsBPk (DY.Literal.literalToBytes ⟨#[0]⟩) :=
      ⟨by rw [gamma_literalToBytes_eq]; decide, noBytes_lit_len (by rw [ht32]; decide)⟩
    have hb1' : 1 ≤ (gamma interp S (gClean g) (DY.Literal.literalToBytes ⟨#[1]⟩)).length ∧
        NoBytes interp S (gClean g) lit_dhsBPk (DY.Literal.literalToBytes ⟨#[1]⟩) :=
      ⟨by rw [gamma_literalToBytes_eq]; decide, noBytes_lit_len (by rw [ht32]; decide)⟩
    have hal : 1 ≤ (gamma interp S (gClean g) (DY.Literal.literalToBytes "alice".toUTF8)).length ∧
        NoBytes interp S (gClean g) lit_dhsBPk (DY.Literal.literalToBytes "alice".toUTF8) :=
      ⟨by rw [gamma_literalToBytes_eq, ofByteArray_len, alice_utf8_size]; decide,
       noBytes_lit_len (by rw [ofByteArray_len, alice_utf8_size, ht32]; decide)⟩
    have hbo : 1 ≤ (gamma interp S (gClean g) (DY.Literal.literalToBytes "bob".toUTF8)).length ∧
        NoBytes interp S (gClean g) lit_dhsBPk (DY.Literal.literalToBytes "bob".toUTF8) :=
      ⟨by rw [gamma_literalToBytes_eq, ofByteArray_len, bob_utf8_size]; decide,
       noBytes_lit_len (by rw [ofByteArray_len, bob_utf8_size, ht32]; decide)⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT, List.cons_append, List.nil_append]
      exact (noBytes_concatPrefixes_gt32 ht32 (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hb1' | exact hb0 | exact hal)
        (by rw [hγ_ikA]; decide +kernel) hnb_ikA).1
    · rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT, List.cons_append, List.nil_append]
      exact (noBytes_concatPrefixes_gt32 ht32 (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hb1' | exact hb0 | exact hbo)
        (by rw [hγ_ikB]; decide +kernel) hnb_ikB).1
    · rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT, List.cons_append, List.nil_append]
      exact (noBytes_concatPrefixes_gt32 ht32 (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hb1' | exact hb0 | exact hbo)
        (by rw [hγ_spk]; decide +kernel) hnb_spk).1
    · rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
      rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
      simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT, List.cons_append, List.nil_append]
      exact (noBytes_concatPrefixes_gt32 ht32 (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hb1' | exact hb0 | exact hbo)
        (by rw [hγ_pqsk]; decide +kernel) hnb_pqsk).1
  -- Helper for `trialTerms`
  have hnb_trialTerms : ∀ {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx},
      (∀ u ∈ ctx.extra, NoBytes interp S (gClean g) lit_dhsBPk u) →
      NoBytes interp S (gClean g) lit_dhsBPk msg.ciphertext →
      (∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
        NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).cipherKey ∧
        NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).macKey ∧
        NoBytes interp S (gClean g) lit_dhsBPk (trMsgKeys salt seed).iv ∧
        NoBytes interp S (gClean g) lit_dhsBPk (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) →
      ∀ t ∈ trialTerms salts msg ctx, NoBytes interp S (gClean g) lit_dhsBPk t := by
    intro salts msg ctx hextra hct hbody t ht
    unfold trialTerms at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hextra t ht
    · cases hs : ctx.seed? with
      | none => rw [hs] at ht; cases ht
      | some seed =>
        rw [hs] at ht
        obtain ⟨salt, hsalt, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
        rcases List.mem_append.mp ht with ht | ht
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact hck
          · exact hmk
          · exact hiv
          · exact hmac_ok
        · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey
              (trMsgKeys salt seed).iv msg.ciphertext with
          | none => rw [hdec] at ht; cases ht
          | some pt =>
            rw [hdec] at ht; simp only [Option.toList] at ht
            rcases List.mem_singleton.mp ht with rfl
            have hsym := DY.SymEnc.symDec_eq_some _ _ _ _ hdec
            intro y hy
            apply hct y
            rw [hsym]
            unfold gamma' at hy ⊢
            rw [show DY.SymEnc.symEnc (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv t =
                  ({ key := (trMsgKeys salt seed).cipherKey, iv := (trMsgKeys salt seed).iv, msg := t } :
                    DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
                DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
                  (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean g))]
            simp only [DY.Libsignal.Composed.Refinement.concretizeSym,
              DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr (Or.inr hy))
  -- Dispatch all terms in `prefixTerms ++ newTerms`
  have hcases := whisperTrials_c1_cases hc hReal hSpqr hp hsetup havail hsk
  intro t ht
  rcases List.mem_append.mp ht with hpref | hnew
  · unfold prefixTerms principalTerms at hpref
    rcases List.mem_append.mp hpref with hprin | hpt_mem
    · rcases List.mem_append.mp hprin with h12 | hs_mem
      · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
        · rw [hsend] at hsend_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
          rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [oClean_eq_pure]; exact hnb_ekPk
          · exact hnb_ct
          · exact hnb_m1
          · rw [oClean_eq_pure]; exact hnb_ekPk
          · exact hnb_ct
          · exact hnb_m2
        · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hst_mem
          obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_mem
          exact hnb_state ls (hst ls hls_mem)
      · rw [hsec_eq] at hs_mem; exact hnb_secrets t hs_mem
    · rw [hpt] at hpt_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
      rcases hpt_mem with rfl | rfl
      · exact hnb_pt1
      · exact hnb_pt2
  · rcases List.mem_cons.mp hnew with rfl | htr_mem
    · exact hnb_m1
    · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
      rcases hcases ctx hctx with
        ⟨hpIk, hmIk, hextra_eq, hseed_eq⟩ |
        ⟨hextra_eq, hseed_eq⟩ |
        ⟨hpIk, hmIk, hextra_eq, hseed_eq⟩
      · refine hnb_trialTerms ?_ hnb_ct1 ?_ t ht_ctx
        · intro u hu
          rcases hextra_eq with hex1 | hex2
          · rw [hex1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl; exact hnb_selfARk; exact hnb_selfACkr; exact hnb_selfACk1
          · rw [hex2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl; exact hnb_selfACkr; exact hnb_selfACk1
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs_eq; subst hs_eq
          rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact noBytes_trMsgKeys_mac hReal hγ_zeroSpqr hnb_zeroSpqr hγ_selfASeed hnb_selfASeed
              hserB_g hnb_serIkB hserA_g hnb_serIkA hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg72_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg72_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg72_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg72_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg72_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
          · exact noBytes_trMsgKeys_mac hReal hb.salt1.1 hnb_salt1 hγ_selfASeed hnb_selfASeed
              hserB_g hnb_serIkB hserA_g hnb_serIkA hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg78_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg78_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg78_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg78_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg78_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
          · exact noBytes_trMsgKeys_mac hReal hb.salt2.1 hnb_salt2 hγ_selfASeed hnb_selfASeed
              hserB_g hnb_serIkB hserA_g hnb_serIkA hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg84_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg84_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg84_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg84_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg84_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
      · refine hnb_trialTerms ?_ hnb_ct1 ?_ t ht_ctx
        · intro u hu; rw [hextra_eq] at hu; rcases List.mem_singleton.mp hu with rfl; exact hnb_stA2Cks
        · intro _ hs; rw [hseed_eq] at hs; cases hs
      · refine hnb_trialTerms ?_ hnb_ct1 ?_ t ht_ctx
        · intro u hu; rw [hextra_eq] at hu; cases hu
        · intro seed hs salt hsalt
          rw [hseed_eq] at hs; injection hs with hs_eq; subst hs_eq
          rw [hpIk, hmIk]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact noBytes_trMsgKeys_mac hReal hγ_zeroSpqr hnb_zeroSpqr hγ_seed1 hnb_seed1
              hserA_g hnb_serIkA hserB_g hnb_serIkB hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg90_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg90_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg90_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg90_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg90_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
          · exact noBytes_trMsgKeys_mac hReal hb.salt1.1 hnb_salt1 hγ_seed1 hnb_seed1
              hserA_g hnb_serIkA hserB_g hnb_serIkB hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg36_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg36_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg36_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg36_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg36_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
          · exact noBytes_trMsgKeys_mac hReal hb.salt2.1 hnb_salt2 hγ_seed1 hnb_seed1
              hserA_g hnb_serIkA hserB_g hnb_serIkB hb.wire1.1 hnb_wire1
              (by decide +kernel) (by decide +kernel)
              cert_tg96_prk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg96_ck (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg96_mk (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg96_iv (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))
              cert_tg96_fmac (ne_dhsBPk_of_mem (by unfold clean32bLits; simp))

theorem dhKeysDisjoint_c1_real_of_le {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hle : dhsBClean ≤ stA0Clean.dhs)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
      ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
      ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    DhKeysDisjoint interp r S (gClean g) tr vis
      (m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysSkr6 := by
  have h5 := dhKeysDisjoint_c1_real_of_not_le hc hReal hSpqr hp hsetup hpt hsend hst hsec_eq havail hsk
  have hnb := noBytes_dhsBPk_c1_real hc hReal hSpqr hp hsetup hle hpt hsend hst hsec_eq havail hsk
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_dhsB : gamma interp S (gClean g) dhsBClean = dagBytes 127 := hb.dhsBSk.1
  have hγ_dhsBPk : gamma interp S (gClean g) (DY.DiffieHellman.dhPk dhsBClean) = lit_dhsBPk := by
    rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_dhsB]; decide +kernel), hγ_dhsB, cert_dhsBPk]
  have h5_ne_dhsBPk : ∀ s ∈ dhKeysSkr5,
      gamma interp S (gClean g) (DY.DiffieHellman.dhPk s) ≠ lit_dhsBPk := by
    intro s hs
    have hγ_ikA : gamma interp S (gClean g) ikASkClean = setup.aliceId := hb.ikASk.1
    have hγ_ikB : gamma interp S (gClean g) ikBSkClean = setup.bobId := hb.ikBSk.1
    have hγ_spk : gamma interp S (gClean g) spkBSkClean = setup.spk := hb.spkBSk.1
    have hγ_ekSk : gamma interp S (gClean g) (randTerm 22 32) = dagBytes 67 :=
      gamma_randTerm_nz interp S (gClean g) (by decide)
    have hγ_dhsA : gamma interp S (gClean g) (randTerm 24 32) = dagBytes 72 :=
      gamma_randTerm_nz interp S (gClean g) (by decide)
    simp only [dhKeysSkr5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikA]; decide +kernel), hγ_ikA, cert_ikAPk]
      exact dhsBPk_ne_dhPk5.1.symm
    · rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ikB]; decide +kernel), hγ_ikB, cert_ikBPk]
      exact dhsBPk_ne_dhPk5.2.1.symm
    · rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_spk]; decide +kernel), hγ_spk, cert_spkBPk]
      exact dhsBPk_ne_dhPk5.2.2.1.symm
    · rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_ekSk]; decide +kernel), hγ_ekSk, cert_ekPk]
      exact dhsBPk_ne_dhPk5.2.2.2.1.symm
    · rw [gamma_dhPk_real S (gClean g) hReal (by rw [hγ_dhsA]; decide +kernel), hγ_dhsA, cert_dhsAPk]
      exact dhsBPk_ne_dhPk5.2.2.2.2.symm
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    rcases List.mem_append.mp hs with hs5 | hs6
    · exact h5.1 s hs5 y hy hbytes
    · rcases List.mem_singleton.mp hs6 with rfl
      obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
      exact absurd (hbytes.symm.trans hγ_dhsBPk) (hnb t ht y hmy)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    rcases List.mem_append.mp hs₁ with hs₁5 | hs₁6
    · rcases List.mem_append.mp hs₂ with hs₂5 | hs₂6
      · exact h5.2.1 s₁ hs₁5 s₂ hs₂5 hbytes
      · rcases List.mem_singleton.mp hs₂6 with rfl
        exact absurd (hbytes.trans hγ_dhsBPk) (h5_ne_dhsBPk s₁ hs₁5)
    · rcases List.mem_singleton.mp hs₁6 with rfl
      rcases List.mem_append.mp hs₂ with hs₂5 | hs₂6
      · exact absurd (hbytes.symm.trans hγ_dhsBPk) (h5_ne_dhsBPk s₂ hs₂5)
      · rcases List.mem_singleton.mp hs₂6 with rfl
        rfl
  · intro s hs
    rcases List.mem_append.mp hs with hs5 | hs6
    · exact h5.2.2 s hs5
    · rcases List.mem_singleton.mp hs6 with rfl
      obtain ⟨h1, h2, h3, h4⟩ := cand_ai_disjoint_skr dhsBPk_in_master_lit rfl
      rw [hγ_dhsBPk]
      refine ⟨h1, fun ls hls hsub => ?_, h3, h4⟩
      rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hls
      exact h2 (List.IsSuffix.trans (anchor_has_suffix_0100 interp S (gClean g) ls (hst ls hls)) hsub)

/-! ## 5. `noPostPqSt`, `getMessageSentAt` Lookups, & Ratchet-Key Injectivity -/

private theorem pqSt_at?_ge_len (tr : ExecTrace) (i : Nat) (h : tr.length ≤ i) :
    (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none :=
  Symbolic.Swarm.CREF.at?_ge_length tr h

private theorem pqSt_append_ne {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (i : Nat)
    (hnone : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (hne : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((tr.append e).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  by_cases hi : i < tr.length
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hi]; exact hnone
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_eq tr e heq]; exact hne
    · exact Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by rw [length_append_entry]; omega)

private theorem pqSt_localEncTr_none (tr : ExecTrace) (me : DY.Participant)
    (stIdx cl : Nat) (st : TRState) (pqSalt : DY.Bytes) (i : Nat)
    (hnone : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((localEncTr tr me stIdx cl st pqSalt).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  unfold localEncTr
  exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
    (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i hnone rfl) rfl) rfl) rfl) rfl) rfl) rfl

theorem noPostPqSt_tr3Clean (i : Nat) (hi : 22 ≤ i) :
    (tr3Clean 64 64).getLocalStateAt PQXDHState i = none := by
  have h0 : ((setupTrace r0).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none :=
    pqSt_at?_ge_len _ i (by rw [setupTrace_r0_len]; exact hi)
  have h1 : (tr1Clean.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr1Clean localAliceStartTr
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
        (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i h0 rfl) rfl)
          rfl) rfl) rfl) rfl) rfl) rfl) rfl
  have h3 : ((tr3Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none :=
    pqSt_localEncTr_none _ _ _ _ _ _ i (pqSt_localEncTr_none _ _ _ _ _ _ i h1)
  unfold DY.ExecTrace.getLocalStateAt
  rw [h3]; rfl

theorem noPostPqSt_tr4Clean (i : Nat) (hi : 22 ≤ i) :
    (tr4Clean 64 64).getLocalStateAt PQXDHState i = none := by
  have h3 : ((tr3Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr3Clean i hi
    unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr3Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl
    | some _ => rw [hq] at h; cases h
  have h4 : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr4Clean; dsimp only
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
        (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
          (pqSt_append_ne _ _ i h3 rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
  unfold DY.ExecTrace.getLocalStateAt
  rw [h4]; rfl

theorem noPostPqSt_tr5Clean (i : Nat) (hi : 22 ≤ i) :
    (tr5Clean 64 64).getLocalStateAt PQXDHState i = none := by
  have h4 : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr4Clean i hi
    unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl
    | some _ => rw [hq] at h; cases h
  have h5 : ((tr5Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr5Clean; dsimp only
    exact pqSt_append_ne _ _ i (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i
      (pqSt_append_ne _ _ i (pqSt_append_ne _ _ i h4 rfl) rfl) rfl) rfl) rfl
  unfold DY.ExecTrace.getLocalStateAt
  rw [h5]; rfl

theorem tr3Clean_net_25_26_44 :
    (tr3Clean 64 64).getMessageSentAt 25 = some oClean.ek ∧
    (tr3Clean 64 64).getMessageSentAt 26 = some oClean.ct ∧
    (tr3Clean 64 64).getMessageSentAt 44 = some (m2Clean 64 64) := by
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr me stIdx cl st pqSalt i e h
    unfold localEncTr
    exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc h))))))
  have hat25_1 : (tr1Clean.at? 25 : Option DY.Network.ExecEntryT) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.NetE oClean.ek) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc ?_))))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  have hat26_1 : (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.NetE oClean.ct) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc ?_)))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [DY.Trace.getMessageSentAt_eq_1]; unfold tr3Clean tr2Clean; rw [liftEnc (liftEnc hat25_1)]
  · rw [DY.Trace.getMessageSentAt_eq_1]; unfold tr3Clean tr2Clean; rw [liftEnc (liftEnc hat26_1)]
  · rw [DY.Trace.getMessageSentAt_eq_1]
    have h44 : 44 = (tr2Clean 64).length + 6 := by rw [tr2Clean_len]
    rw [h44]; unfold tr3Clean m2Clean coins2Clean
    have h39 : 39 = (tr2Clean 64).length + 1 := by rw [tr2Clean_len]
    have h38 : 38 = (tr2Clean 64).length := (tr2Clean_len 64).symm
    rw [h39, h38]; unfold localEncTr
    rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]), proj_inj_netE]

theorem rk_inj_c1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧
      seed = (kdfCk stA0Clean.cks).2) :
    ∀ rk ∈ storedRatchetKeys r tr (msg1Clean 64),
      gamma interp S (gClean g) rk = gamma interp S (gClean g) (msg1Clean 64).ratchetKey →
      rk = (msg1Clean 64).ratchetKey := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = dagBytes 73 :=
    hb.dhsAPk.1
  have hmsg_rk : (msg1Clean 64).ratchetKey = DY.DiffieHellman.dhPk stA0Clean.dhs := rfl
  intro rk hrk_mem hγ_eq
  rw [storedRatchetKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hrk_mem
  unfold storedRatchetKeys at hrk_mem
  rcases List.mem_append.mp hrk_mem with hrk_av | hrk_sk
  · obtain ⟨st, hst_mem, hrk_recv⟩ := List.mem_flatMap.mp hrk_av
    rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · simp only [stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_recv.trans hmsg_rk.symm
    · simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_recv.trans hmsg_rk.symm
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hrk_sk
    have hi_lt : i < tr.length := List.mem_range.mp hi_mem
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi_eq
        split at hi_eq
        · injection hi_eq with hrk_pk
          have ⟨hpk, _, _⟩ := hsk i hi_lt s pk n seed rIdx srcIdx hev
          exact hrk_pk.symm.trans (hpk.trans hmsg_rk.symm)
        · cases hi_eq
      | _ => cases hi_eq

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
