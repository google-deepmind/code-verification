/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealDh
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisC
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck

/-!
# Clean-Schedule `Explains`, Acceptance, and Read/Reselection Non-Collision Under Real Primitives

Establishes `Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs m) (visClean r clsReal m) (trace0.take m)`
for all `m ≤ 24`, `ModelAcceptsTermAfterAttackerSends` on all 10 whisper receives,
`¬ ReadCollisionCli`, and `¬ ReselectCollisionOn` directly under `evictedCompFitsReal (interp, W) r`
and `RealSpqrMatch S` without outer trace peeling.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace Participant)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemEncap kemPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement
  (WireFields WireTypeOk canonicalVariation deserialize_inv encodeField encodeWith mergeBytes_inv
   mergeUint32_inv paddedVarint setField tryFrom_ok_inv x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac findRecvChain messageVersion parseTrSignalMsg
   trHonestWireMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch Explains FaithfulInner Ghost GhostAndSemMatchSetup
   GhostWF MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OpkNamed OutputsMatch PathFaithfulAt
   PreKeyFields ProtocolSetup ReadsFaithfully RecvCollisionOn ReselectCollisionOn RunMatches Step
   VisEntry availableStates clamp ecKey gamma getMessageSentAt_attackerKnows honestSaltsOf
   inputKind kyberCoinEntries nextBundleIds parsePreKeyWire preKeyRepresentationsOn preKeyWire
   pubBytes randTerm recvRepresentationsOn rngEntry runSteps runTrace runWrapped secretBytes
   setupPublic setupRandoms setupRandomsAt setupTrace spqrHeaded stepView storedRatchetKeys
   storedStates trWireBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli ModelAcceptsTermAfterAttackerSends ReadCollisionCli RealPrimsMatch
   RealSpqrMatch)
open CryptoGames.LibsignalSession (ProtoSignalMessage SignalMessage macLength)
open CryptoVerification.LibsignalProtoCodec
  (decodeKey decodeLoop emptyProtoSignalMessage mergeBytes mergeField mergeUint32 protoSignalCodec)
open Symbolic.BugInjection (hexBytes)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (NetE StT encMsg encSig parse_encMsg rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (bh1 ikB kh1 o1 pqNonce pqskB spkB spkNonce stA0 t4 t4_length t5 t5_length)
open Symbolic.Swarm.CREF.TR (gamma_computeMac)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_trWire)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_dhPk_real gamma_randTerm_nz interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (gamma_litByte_eq not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedCompFitsPinned evictedHooks0 evictedI0 evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev ev3_preKey_fields ev_not_rejected evictedPubOfIdx_inj hexBytes_ofList hexDigit trace_eq_evs
   tryFrom_of_parsePreKeyWire)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (runSteps_append runSteps_le)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0 trace0 w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanCallSteps cleanCallSteps_length cleanMsgIdx cleanPreKeyRep cleanRecvTerm recvCallIndices
   ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDh
  (lookupRealDagDhPk lookupRealDagDhPk_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (active_recv_coins_ge_32 ev0KyberEnt ev0_bundle_slices ev0_cmd_and_exit ev0_coins_facts
   ev1_to_ev24 ev2_to_ev3 ev3_full_fields ev3_pt_eq_ev2 nextBundleIds_non_init send_coins_ge_64
   send_runWrapped_prekey send_runWrapped_whisper trace0_eq_cliTrace trace0_getElem?_eq_ev
   trace0_take_succ whisper_wire_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (AllRecvChainsHonest append_len at?_append_at at?_mono cleanSpqrIdxs coins1Clean coins2Clean
   encTrGen encTrGen_le le_append_of_le m1Clean m2Clean mhClean3 pt1Clean pt2Clean
   ratchetKeyTimestamps s0_next_ok s1_next_ok s2_next_ok s3_next_ok setupTrace_eq_t4 trClean2
   trClean2_length trClean3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
  (gClean gClean_sigma_22 gClean_sigma_23 gClean_sigma_24 gClean_sigma_31 gClean_sigma_32
   gClean_sigma_38 gClean_sigma_39 gClean_sigma_45 gClean_sigma_lt22 gClean_sigma_whisper_coins
   gClean_sigma_whisper_dhs gClean_sigma_whisper_pt gamma_KemPk gamma_Sign ratchetTsSecretIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
  (allRecvChainsHonest_ssClean cleanPreKeyRep_eq cleanRecvTerm_24_eq cleanRecvTerm_whisper_sent
   modelRunWF_ssClean ssClean_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (ccs_get_recv ccs_get_send evictedPubOfIdx_len hrReceiver hrSender hrStHRecv hrStHSend
   hr_mem_whisper hr_recv_party_cmd hr_send_party_cmd hr_whisper_spec sendCallOf_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
  (stepView_s0 stepView_s1 stepView_s2 visClean visClean_succ visOfSteps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
  (cleanHalfRound_at stepView_s3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisC
  (ghostWF_visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 (sendWmacId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace (cleanSendMsg)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_whisperOrReplay)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (clsReal realSpqrSemantics_of_match validCoinLens_clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real r_alice_eq_real r_bob_eq_real
   r_withOpk_eq_real runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (gClean_pinned_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (cleanSendMsg_gamma_eq_real r0_fits_pinned visClean_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (kyberRow0_setup_eq_real not_recvCollisionOn_clean_real)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. `rPin` Adapter and `gClean` Compatibility & Ratchet-Key Injectivity -/

/-- Bridges `r` (`evictedCompFitsReal`) to `evictedCompFitsPinned` while keeping `r.fresh`
definitionally identical (`gClean r cls = gClean (rPin r) cls` by `rfl`). -/
def rPin (r : ProtocolSetup) : ProtocolSetup :=
  { r0 with fresh := r.fresh }

theorem setupRandomsAt_of_fit_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r) :
    setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have hNe : r.alice ≠ r.bob := by
    rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe
  rw [r_withOpk_eq_real hfit] at h
  simpa using h

private theorem setupRandomsAt_rPin (r : ProtocolSetup) :
    setupRandomsAt (rPin r) = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have hNe : (rPin r).alice ≠ (rPin r).bob := by
    change ("alice" : String) ≠ "bob"; decide
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (rPin r) hNe
  have ho : (rPin r).withOpk = false := rfl
  rw [ho] at h
  simpa using h

theorem rPin_fits {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) :
    evictedCompFitsPinned (evictedI0, evictedHooks0) (rPin r) := by
  have hr0 := r0_fits_pinned
  have hra_r := setupRandomsAt_of_fit_real hfit
  have hra_p := setupRandomsAt_rPin r
  have hra_eq : setupRandomsAt (rPin r) = setupRandomsAt r := hra_p.trans hra_r.symm
  have hsec_eq : ∀ i, secretBytes (rPin r) i = secretBytes r i := by
    intro i; unfold secretBytes; rw [hra_eq]; rfl
  have hpub_eq : ∀ i, setupPublic (rPin r) i = setupPublic r0 i := fun _ => rfl
  have hsec1_r0 : (rPin r).ikBSecBytes = r0.ikBSecBytes := by
    change secretBytes (rPin r) 1 = secretBytes r0 1
    rw [hsec_eq 1, hfit.1.1.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.1]
  have hsec2_r0 : (rPin r).spkSecBytes = r0.spkSecBytes := by
    change secretBytes (rPin r) 2 = secretBytes r0 2
    rw [hsec_eq 2, hfit.1.1.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.1]
  have hwf_p : DY.Libsignal.Composed.Refinement.ProtocolSetupWF (rPin r) := by
    refine ⟨hr0.1.1.1.1, ?_, ?_, hr0.1.1.1.2.2.2⟩
    · rw [hra_eq]; exact hfit.1.1.1.2.1
    · rw [hra_eq]; exact hfit.1.1.1.2.2.1
  refine ⟨⟨⟨hwf_p, rfl, hr0.1.1.2.2.1, hr0.1.1.2.2.2.1, hr0.1.1.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.1, ?_, ?_, ?_,
      hr0.1.1.2.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws.evictedI0_kyberCorrectOn
        (rPin r) w0.kyberCts⟩, rfl, ?_, ⟨rfl, rfl⟩, hr0.1.2.2.2.2⟩, hr0.2⟩
  · rw [hsec_eq 0]; exact hfit.1.1.2.2.2.2.2.2.1
  · rw [hsec_eq 1]; exact hfit.1.1.2.2.2.2.2.2.2.1
  · rw [hsec_eq 2]; exact hfit.1.1.2.2.2.2.2.2.2.2.1
  · rw [hsec_eq 3, hsec_eq 4, hsec_eq 5]
    exact hfit.2.2.2

theorem ghostWF_visClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (m : Nat) (hm : m ≤ 24) (hfit : evictedCompFitsReal iw r) :
    GhostWF (gClean r clsReal) (visClean r clsReal m) := by
  have hwf := ghostWF_visClean m hm (rPin_fits hfit) validCoinLens_clsReal
  have hg : gClean (rPin r) clsReal = gClean r clsReal := rfl
  have hv : visClean (rPin r) clsReal m = visClean r clsReal m := by
    unfold visClean
    have hst : setupTrace (rPin r) = setupTrace r0 := rfl
    rw [hst, ← setupTrace_eq_r0_real hfit]
  rwa [hg, hv] at hwf

theorem modelRunWF_ssClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (k : Nat) (hfit : evictedCompFitsReal iw r) :
    ModelRunWF r (ssClean clsReal cleanSpqrIdxs k) := by
  have hwf0 := modelRunWF_ssClean k r0_fits_pinned validCoinLens_clsReal
  unfold ModelRunWF DY.Libsignal.Composed.Refinement.StepsStateFaithful at hwf0 ⊢
  have ho : r.withOpk = r0.withOpk := r_withOpk_eq_real hfit
  have hsr : setupRandoms r = setupRandoms r0 := by
    unfold setupRandoms; rw [setupTrace_eq_r0_real hfit]
  simp only [hsr, ho, setupTrace_eq_r0_real hfit, runTrace_eq_r0_real hfit]
  exact hwf0

theorem ghostAndSemMatchSetup_gClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean r clsReal) := by
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hNe : r.alice ≠ r.bob := by
    rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  have hrandAt := setupRandomsAt_of_fit_real hfit
  have hc1 : ∀ p ∈ setupRandomsAt r, (gClean r clsReal).σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrandAt]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact gClean_sigma_lt22 r clsReal (by decide)
  have hsig_eq : ∀ ts n, (ts, n) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] →
      n ≠ 0 → gamma interp S (gClean r clsReal) (randTerm ts n) =
        gamma interp S g (randTerm ts n) := by
    intro ts n hmem hn
    have hmem' : (ts, n) ∈ setupRandomsAt r := hrandAt ▸ hmem
    rw [gamma_randTerm_nz interp S (gClean r clsReal) hn, gamma_randTerm_nz interp S g hn]
    exact (hc1 (ts, n) hmem').trans (hCompat.1 (ts, n) hmem').symm
  have hlen10_c : (gamma interp S (gClean r clsReal) (randTerm 10 32)).length = 32 := by
    have hm10 : (10, 32) ∈ setupRandomsAt r := by rw [hrandAt]; simp
    rw [gamma_randTerm_nz interp S (gClean r clsReal) (by decide), hc1 (10, 32) hm10]
    exact hfit.1.1.1.2.1 (10, 32) hm10
  have hlen10_g : (gamma interp S g (randTerm 10 32)).length = 32 := by
    rw [← hsig_eq 10 32 (by decide) (by decide)]
    exact hlen10_c
  refine ⟨hc1, ?_, hCompat.2.2⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [← hCompat.2.1 r.spkSigTerm (by simp), show r.spkSigTerm = setupPublic r 5 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]
    unfold DY.Libsignal.PQXDH.encodeEC
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat,
        gamma_litByte_eq, gamma_litByte_eq,
        gamma_dhPk_real S (gClean r clsReal) hReal hlen10_c,
        gamma_dhPk_real S g hReal hlen10_g,
        hsig_eq 5 32 (by decide) (by decide),
        hsig_eq 11 64 (by decide) (by decide),
        hsig_eq 10 32 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkPubTerm (by simp), show r.pqpkPubTerm = setupPublic r 6 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe]
    rw [gamma_KemPk, gamma_KemPk, hsig_eq 16 64 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkSigTerm (by simp), show r.pqpkSigTerm = setupPublic r 7 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]
    unfold DY.Libsignal.PQXDH.encodeKEM
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat,
        gamma_litByte_eq, gamma_litByte_eq, gamma_KemPk, gamma_KemPk,
        hsig_eq 5 32 (by decide) (by decide),
        hsig_eq 17 64 (by decide) (by decide),
        hsig_eq 16 64 (by decide) (by decide)]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def evCoinsFast (k : Nat) : HwBytes :=
  match k with
  | 0 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 0).coins)
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).coins)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 5).coins)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 7).coins)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 9).coins)
  | 11 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 11).coins)
  | 13 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 13).coins)
  | 15 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 15).coins)
  | 17 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 17).coins)
  | 19 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 19).coins)
  | 21 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 21).coins)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 23).coins)

local macro "prove_hex_fast" e:term : tactic =>
  `(tactic| (
    have h1 : $e = hexBytes (nfe_str_of_hex $e) := rfl
    have h2 : (nfe_str_of_hex $e) = String.ofList (nfe_chars_of_hex $e) := rfl
    rw [h1, h2, hexBytes_ofList]; rfl))

private theorem evCoins_eq_fast {k : Nat}
    (hk : k ∈ ([0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List Nat)) :
    (ev k).coins = evCoinsFast k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · prove_hex_fast (ev 0).coins
  · prove_hex_fast (ev 3).coins
  · prove_hex_fast (ev 5).coins
  · prove_hex_fast (ev 7).coins
  · prove_hex_fast (ev 9).coins
  · prove_hex_fast (ev 11).coins
  · prove_hex_fast (ev 13).coins
  · prove_hex_fast (ev 15).coins
  · prove_hex_fast (ev 17).coins
  · prove_hex_fast (ev 19).coins
  · prove_hex_fast (ev 21).coins
  · prove_hex_fast (ev 23).coins

private def recvInFast (k : Nat) : HwBytes :=
  match k with
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).input)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 5).input)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 7).input)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 9).input)
  | 11 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 11).input)
  | 13 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 13).input)
  | 15 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 15).input)
  | 17 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 17).input)
  | 19 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 19).input)
  | 21 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 21).input)
  | 23 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 23).input)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 24).input)

private theorem recvIn_eq_fast {k : Nat}
    (hk : k ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24] : List Nat)) :
    (ev k).input = recvInFast k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · prove_hex_fast (ev 3).input
  · prove_hex_fast (ev 5).input
  · prove_hex_fast (ev 7).input
  · prove_hex_fast (ev 9).input
  · prove_hex_fast (ev 11).input
  · prove_hex_fast (ev 13).input
  · prove_hex_fast (ev 15).input
  · prove_hex_fast (ev 17).input
  · prove_hex_fast (ev 19).input
  · prove_hex_fast (ev 21).input
  · prove_hex_fast (ev 23).input
  · prove_hex_fast (ev 24).input

private theorem ev3_input_len_lt : (ev 3).input.length < 2 ^ 63 := by
  rw [recvIn_eq_fast (by decide)]; decide

private theorem ev24_input_len_lt : (ev 24).input.length < 2 ^ 63 := by
  rw [recvIn_eq_fast (by decide)]; decide

private theorem spqrHeaded_computeMac_false (mk ik1 ik2 w : Bytes) :
    spqrHeaded (computeMac mk ik1 ik2 w) = false := by
  rcases Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded_computeMac mk ik1 ik2 w with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold spqrHeaded
  rcases hv1 : (computeMac mk ik1 ik2 w).view? DY.Spqr.InitState.SubF with _ | _
  · rcases hv2 : (computeMac mk ik1 ik2 w).view? DY.Spqr.SendState.SubF with _ | _
    · rcases hv3 : (computeMac mk ik1 ik2 w).view? DY.Spqr.SendKey.SubF with _ | _
      · rcases hv4 : (computeMac mk ik1 ik2 w).view? DY.Spqr.SendMsg.SubF with _ | _
        · rcases hv5 : (computeMac mk ik1 ik2 w).view? DY.Spqr.RecvState.SubF with _ | _
          · rcases hv6 : (computeMac mk ik1 ik2 w).view? DY.Spqr.RecvKey.SubF with _ | _
            · rcases hv7 : (computeMac mk ik1 ik2 w).view? DY.Spqr.ChainKey.SubF with _ | _
              · rfl
              · rw [hv7] at h7; cases h7
            · rw [hv6] at h6; cases h6
          · rw [hv5] at h5; cases h5
        · rw [hv4] at h4; cases h4
      · rw [hv3] at h3; cases h3
    · rw [hv2] at h2; cases h2
  · rw [hv1] at h1; cases h1

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

private theorem ratchet_dhPk_lookup_ok :
    ((lookupRealDagDhPk w0.aliceId == some (evictedPubOfIdx ⟨0, by decide⟩)) &&
     (lookupRealDagDhPk w0.spk == some (evictedPubOfIdx ⟨2, by decide⟩)) &&
     (lookupRealDagDhPk ((evCoinsFast 0).drop 160 |>.take 32) ==
       some (evictedPubOfIdx (ratchetTsSecretIdx 24))) &&
     (lookupRealDagDhPk ((evCoinsFast 3).take 32) ==
       some (evictedPubOfIdx (ratchetTsSecretIdx 45))) &&
     ((List.range 10).all fun h =>
       lookupRealDagDhPk ((evCoinsFast (5 + 2 * h)).take 32) ==
         some (evictedPubOfIdx (ratchetTsSecretIdx (55 + 14 * h + 7))))) = true := by
  rfl_kernel

theorem ikA_pub_eq_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal (interp, W) r) :
    pubBytes interp (secretBytes r 0) = evictedPubOfIdx ⟨0, by decide⟩ := by
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hc := ratchet_dhPk_lookup_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hlen, hpub⟩ := lookupRealDagDhPk_sound hc.1.1.1.1
  rw [hfit.1.1.2.2.2.2.2.2.1]
  unfold pubBytes
  exact (interp_x25519Pub_real hReal hlen).trans hpub

theorem gamma_dhPk_ratchetTs_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {ts : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hts : ts ∈ ratchetKeyTimestamps) :
    gamma interp S (gClean r clsReal) (dhPk (rnd ts 32)) =
      evictedPubOfIdx (ratchetTsSecretIdx ts) := by
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hc := ratchet_dhPk_lookup_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hlk : lookupRealDagDhPk ((gClean r clsReal).σ ts 32) =
      some (evictedPubOfIdx (ratchetTsSecretIdx ts)) := by
    simp only [ratchetKeyTimestamps, List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gClean_sigma_lt22 r clsReal (by decide)]
      have hsec2 : secretBytes r 2 = r.fresh 10 32 := by
        unfold secretBytes; rw [setupRandomsAt_of_fit_real hfit]; rfl
      rw [← hsec2, hfit.1.1.2.2.2.2.2.2.2.2.1]
      exact hc.1.1.1.2
    · rw [gClean_sigma_24]; unfold DY.Libsignal.Composed.Refinement.slice
      rw [evCoins_eq_fast (by decide)]; exact hc.1.1.2
    · rw [gClean_sigma_45, evCoins_eq_fast (by decide)]; exact hc.1.2
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 0) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 0 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 1) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 1 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 2) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 2 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 3) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 3 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 4) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 4 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 5) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 5 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 6) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 6 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 7) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 7 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 8) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 8 (by decide))
    · rw [gClean_sigma_whisper_dhs r clsReal (h := 9) (n := 32) (by decide),
          evCoins_eq_fast (by decide)]
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 9 (by decide))
  obtain ⟨hlen, hpub⟩ := lookupRealDagDhPk_sound hlk
  rw [show rnd ts 32 = randTerm ts 32 from rfl]
  have hgam : gamma interp S (gClean r clsReal) (randTerm ts 32) = (gClean r clsReal).σ ts 32 :=
    gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0)
  rw [gamma_dhPk_real S (gClean r clsReal) hReal (hgam.symm ▸ hlen), hgam]
  exact hpub

theorem gamma_ratchetKeyTimestamps_inj_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {ts₁ ts₂ : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (h1 : ts₁ ∈ ratchetKeyTimestamps) (h2 : ts₂ ∈ ratchetKeyTimestamps)
    (heq : gamma interp S (gClean r clsReal) (dhPk (rnd ts₁ 32)) =
           gamma interp S (gClean r clsReal) (dhPk (rnd ts₂ 32))) :
    ts₁ = ts₂ := by
  rw [gamma_dhPk_ratchetTs_real hfit h1, gamma_dhPk_ratchetTs_real hfit h2] at heq
  have hidx := evictedPubOfIdx_inj heq
  simp only [ratchetKeyTimestamps, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp [ratchetTsSecretIdx] at hidx)

/-! ## 2. Polymorphic Protobuf Inversion and Representation Membership -/

private theorem length_gamma_computeMac_real (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (mk ik1 ik2 w : Bytes) :
    (gamma i S g (computeMac mk ik1 ik2 w)).length = 8 := by
  rw [gamma_computeMac]
  unfold Symbolic.Swarm.CREF.TR.computeMacBytes
  rw [List.length_take, Symbolic.Swarm.CREF.TR.length_hmacWith]
  decide

private theorem gamma_trHonestWireMsg_poly (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (rk : Bytes) (ns pn : UInt32) (ct pq : Bytes) :
    let w := trHonestWireMsg rk ns pn ct pq
    gamma i S g w =
      trWireBytes (g.addr w) canonicalVariation
        { version := 4, ratchetKey := gamma i S g rk,
          counter := ns.toNat, previousCounter := pn.toNat,
          ciphertext := gamma i S g ct }
        (gamma i S g pq) := by
  intro w
  have hpack : w =
      (({ version := messageVersion, senderRatchetKey := rk, counter := ns,
          previousCounter := pn, ciphertext := ct, pqRatchet := pq,
          encodingVariation := canonicalVariation } : DY.TrWire.TrWireMsg.SubF Bytes).pack) := rfl
  unfold gamma
  rw [hpack, ms_pack_trWire i S g ⟨messageVersion, rk, ns, pn, ct, pq, canonicalVariation⟩]
  rfl

private theorem paddedVarint_zero_append_inj_aux :
    ∀ (s n m pad : Nat) (r1 r2 : HwBytes), n + m + pad < s →
      paddedVarint n 0 ++ r1 = paddedVarint m pad ++ r2 →
      n = m ∧ pad = 0 ∧ r1 = r2
  | 0, _, _, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | s + 1, n, m, pad, r1, r2, hs, heq => by
    by_cases hn : n < 128
    · have hl : paddedVarint n 0 = [BitVec.ofNat 8 n] := by rw [paddedVarint]; simp [hn]
      by_cases hm : m < 128 ∧ pad = 0
      · have hr : paddedVarint m pad = [BitVec.ofNat 8 m] := by rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.singleton_append, List.singleton_append, List.cons.injEq] at heq
        have hnm : n = m := by
          have := congrArg BitVec.toNat heq.1
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
        exact ⟨hnm, hm.2, heq.2⟩
      · have hr : paddedVarint m pad =
            BitVec.ofNat 8 (m % 128 + 128) ::
              paddedVarint (m / 128) (if m < 128 then pad - 1 else pad) := by
          rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.singleton_append, List.cons_append, List.cons.injEq] at heq
        have hbad := congrArg BitVec.toNat heq.1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hbad; omega
    · have hl : paddedVarint n 0 =
          BitVec.ofNat 8 (n % 128 + 128) :: paddedVarint (n / 128) 0 := by
        rw [paddedVarint]; simp [hn]
      by_cases hm : m < 128 ∧ pad = 0
      · have hr : paddedVarint m pad = [BitVec.ofNat 8 m] := by rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.cons_append, List.singleton_append, List.cons.injEq] at heq
        have hbad := congrArg BitVec.toNat heq.1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hbad; omega
      · have hr : paddedVarint m pad =
            BitVec.ofNat 8 (m % 128 + 128) ::
              paddedVarint (m / 128) (if m < 128 then pad - 1 else pad) := by
          rw [paddedVarint]; simp [hm]
        rw [hl, hr, List.cons_append, List.cons_append, List.cons.injEq] at heq
        have hmod : n % 128 = m % 128 := by
          have := congrArg BitVec.toNat heq.1
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
        have hs' : n / 128 + m / 128 + (if m < 128 then pad - 1 else pad) < s := by
          split <;> omega
        obtain ⟨hdiv, hpad, hr_eq⟩ := paddedVarint_zero_append_inj_aux s (n / 128) (m / 128)
          (if m < 128 then pad - 1 else pad) r1 r2 hs' heq.2
        have hnm : n = m := by omega
        subst hnm; simp only [hn, ↓reduceIte] at hpad; exact ⟨rfl, hpad, hr_eq⟩

private theorem paddedVarint_zero_append_inj (n m pad : Nat) (r1 r2 : HwBytes)
    (heq : paddedVarint n 0 ++ r1 = paddedVarint m pad ++ r2) : n = m ∧ pad = 0 ∧ r1 = r2 :=
  paddedVarint_zero_append_inj_aux (n + m + pad + 1) n m pad r1 r2 (by omega) heq

private theorem decodeKey_encodeField_zero_inv {tag t' : Nat}
    {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {x : DY.Libsignal.Refinement.PbValue} {rest rest0 : HwBytes}
    (hwt : WireTypeOk tag x)
    (hkey : decodeKey (encodeField tag 0 0 x ++ rest) = some ((t', wt), rest0)) :
    t' = tag ∧ wt = x.wireType ∧ rest0 = x.body 0 ++ rest := by
  obtain ⟨kp, hbs, _, _, _⟩ := DY.Libsignal.Refinement.decodeKey_inv hkey
  rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc] at hbs
  obtain ⟨hnum, _, hrest⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  have hwn1 : x.wireType.toNat < 8 := by cases x.wireType <;> decide
  have hwn2 : wt.toNat < 8 := by cases wt <;> decide
  rw [← DY.TrWire.PbValue.wireType_toNat hwt] at hnum
  have htag : t' = tag := by omega
  have hwt_nat : wt.toNat = x.wireType.toNat := by omega
  have hwt_eq : wt = x.wireType := by
    have h1 := DY.Libsignal.Refinement.WireType.ofNat?_toNat wt
    have h2 := DY.Libsignal.Refinement.WireType.ofNat?_toNat x.wireType
    rw [hwt_nat, h2] at h1; exact Option.some.inj h1.symm
  exact ⟨htag, hwt_eq, hrest.symm⟩

private theorem mergeBytes_body_zero_inv {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {b v rest rest' : HwBytes}
    (hm : mergeBytes wt ((DY.TrWire.PbValue.bytes b).body 0 ++ rest) = some (v, rest')) :
    v = b ∧ rest' = rest := by
  obtain ⟨_, vp, hbs, _, _⟩ := mergeBytes_inv hm
  simp only [DY.TrWire.PbValue.body, List.append_assoc] at hbs
  obtain ⟨hlen, _, hbr⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  obtain ⟨hvb, hrr⟩ := List.append_inj hbr hlen; exact ⟨hvb.symm, hrr.symm⟩

private theorem mergeUint32_body_zero_inv {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    {n : Nat} {v : BitVec 32} {rest rest' : HwBytes}
    (hm : mergeUint32 wt ((DY.TrWire.PbValue.varint n).body 0 ++ rest) = some (v, rest')) :
    v = BitVec.ofNat 32 n ∧ rest' = rest := by
  obtain ⟨_, m, vp, hbs, rfl, _, _⟩ := mergeUint32_inv hm
  simp only [DY.TrWire.PbValue.body] at hbs
  obtain ⟨hnm, _, hrr⟩ := paddedVarint_zero_append_inj _ _ _ _ _ hbs
  rcases hnm with rfl; exact ⟨rfl, hrr.symm⟩

private theorem mergeField_body_zero_inv {m m' : ProtoSignalMessage} {tag : Nat}
    {x : DY.Libsignal.Refinement.PbValue} {rest rest' : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : WireTypeOk tag x)
    (hm : mergeField m tag x.wireType (x.body 0 ++ rest) = some (m', rest')) :
    m' = setField m tag x ∧ rest' = rest := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | t
  · omega
  · cases x with
    | bytes b =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmb, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv hmb; exact ⟨rfl, rfl⟩
    | varint _ | unknown _ _ => simp [WireTypeOk] at hwt
  · cases x with
    | varint n =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmu, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeUint32_body_zero_inv hmu; exact ⟨rfl, rfl⟩
    | bytes _ | unknown _ _ => simp [WireTypeOk] at hwt
  · cases x with
    | varint n =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmu, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeUint32_body_zero_inv hmu; exact ⟨rfl, rfl⟩
    | bytes _ | unknown _ _ => simp [WireTypeOk] at hwt
  · cases x with
    | bytes b =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmb, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv hmb; exact ⟨rfl, rfl⟩
    | varint _ | unknown _ _ => simp [WireTypeOk] at hwt
  · cases x with
    | bytes b =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmb, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv hmb; exact ⟨rfl, rfl⟩
    | varint _ | unknown _ _ => simp [WireTypeOk] at hwt
  · cases x with
    | bytes b =>
      simp only [mergeField, Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨⟨v, r⟩, hmb, rfl, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := mergeBytes_body_zero_inv hmb; exact ⟨rfl, rfl⟩
    | varint _ | unknown _ _ => simp [WireTypeOk] at hwt
  · omega

private theorem decodeLoop_encodeField_zero_inv {fuel : Nat} {m r : ProtoSignalMessage}
    {tag : Nat} {x : DY.Libsignal.Refinement.PbValue} {rest : HwBytes}
    (htag1 : 1 ≤ tag) (htag6 : tag ≤ 6) (hwt : WireTypeOk tag x)
    (hd : decodeLoop fuel m (encodeField tag 0 0 x ++ rest) = some r) :
    ∃ fuel', fuel = fuel' + 1 ∧ decodeLoop fuel' (setField m tag x) rest = some r := by
  have hne : encodeField tag 0 0 x ++ rest ≠ [] := by
    rw [DY.Libsignal.Refinement.encodeField_eq, List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil _ _) _
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
  cases fuel with
  | zero => rw [hbs] at hd; simp [decodeLoop] at hd
  | succ fuel' =>
    rw [hbs] at hd; simp only [decodeLoop] at hd; split at hd
    · cases hd
    · next t' wt rest0 hkey =>
      split at hd
      · cases hd
      · next m' rest' hmerge =>
        rw [← hbs] at hkey; obtain ⟨rfl, rfl, rfl⟩ := decodeKey_encodeField_zero_inv hwt hkey
        obtain ⟨rfl, rfl⟩ := mergeField_body_zero_inv htag1 htag6 hwt hmerge; exact ⟨fuel', rfl, hd⟩

private theorem trWireBytes_canonical_drop_one (addr pq : HwBytes) (f : WireFields) :
    (trWireBytes addr canonicalVariation f pq).drop 1 =
      encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
      (encodeField 2 0 0 (.varint f.counter) ++
      (encodeField 3 0 0 (.varint f.previousCounter) ++
      (encodeField 4 0 0 (.bytes f.ciphertext) ++
      ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
       (if addr = [] then [] else encodeField 6 0 0 (.bytes addr)))))) := by
  rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
  simp [encodeWith, canonicalVariation, DY.TrWire.FieldItem.encode,
    DY.Libsignal.Refinement.knownValue?, List.append_assoc]

private theorem decode_trWireBytes_canonical_inv {addr pq : HwBytes} {f : WireFields}
    {p : ProtoSignalMessage}
    (hd : protoSignalCodec.decode ((trWireBytes addr canonicalVariation f pq).drop 1) = some p) :
    p.ratchetKey = some (0x05#8 :: f.ratchetKey) ∧
    p.counter = some (BitVec.ofNat 32 f.counter) ∧
    p.previousCounter = some (BitVec.ofNat 32 f.previousCounter) ∧
    p.ciphertext = some f.ciphertext ∧
    p.pqRatchet.getD [] = pq := by
  change decodeLoop ((trWireBytes addr canonicalVariation f pq).drop 1).length
    emptyProtoSignalMessage ((trWireBytes addr canonicalVariation f pq).drop 1) = some p at hd
  generalize ((trWireBytes addr canonicalVariation f pq).drop 1).length = fuel at hd
  rw [trWireBytes_canonical_drop_one] at hd
  obtain ⟨fuel1, _, hd1⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
    (by simp [WireTypeOk]) hd
  obtain ⟨fuel2, _, hd2⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
    (by simp [WireTypeOk]) hd1
  obtain ⟨fuel3, _, hd3⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
    (by simp [WireTypeOk]) hd2
  obtain ⟨fuel4, _, hd4⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
    (by simp [WireTypeOk]) hd3
  by_cases hpq : pq = [] <;> by_cases ha : addr = []
  · simp only [hpq, ha, ↓reduceIte, List.append_nil, decodeLoop, Option.some.injEq] at hd4
    subst hd4; exact ⟨rfl, rfl, rfl, rfl, hpq.symm⟩
  · simp only [hpq, ha, ↓reduceIte, List.nil_append] at hd4
    rw [← List.append_nil (encodeField 6 0 0 (.bytes addr))] at hd4
    obtain ⟨fuel6, _, hd6⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
      (by simp [WireTypeOk]) hd4
    simp only [decodeLoop, Option.some.injEq] at hd6; subst hd6; exact ⟨rfl, rfl, rfl, rfl, hpq.symm⟩
  · simp only [hpq, ha, ↓reduceIte, List.append_nil] at hd4
    rw [← List.append_nil (encodeField 5 0 0 (.bytes pq))] at hd4
    obtain ⟨fuel5, _, hd5⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
      (by simp [WireTypeOk]) hd4
    simp only [decodeLoop, Option.some.injEq] at hd5; subst hd5; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hpq, ha, ↓reduceIte] at hd4
    obtain ⟨fuel5, _, hd5⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
      (by simp [WireTypeOk]) hd4
    rw [← List.append_nil (encodeField 6 0 0 (.bytes addr))] at hd5
    obtain ⟨fuel6, _, hd6⟩ := decodeLoop_encodeField_zero_inv (by omega) (by omega)
      (by simp [WireTypeOk]) hd5
    simp only [decodeLoop, Option.some.injEq] at hd6; subst hd6; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem tryFrom_ok_pqRatchet {b : HwBytes} {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    ∃ p, protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) = some p ∧
      m.pqRatchet = p.pqRatchet.getD [] := by
  unfold SignalMessage.tryFrom at h; dsimp only at h; generalize b.headD 0 >>> 4 = ver at h
  by_cases h1 : b.length < macLength + 1
  · simp only [h1, ↓reduceIte] at h; cases h
  by_cases h2 : ver < CryptoGames.LibsignalSession.preKyberVersion
  · simp only [h1, h2, ↓reduceIte] at h; cases h
  by_cases h3 : CryptoGames.LibsignalSession.currentVersion < ver
  · simp only [h1, h2, h3, ↓reduceIte] at h; cases h
  simp only [h1, h2, h3, ↓reduceIte] at h
  rcases hd : protoSignalCodec.decode ((b.take (b.length - macLength)).drop 1) with _ | p
  · rw [hd] at h; simp at h
  · rw [hd] at h
    cases hrk : p.ratchetKey with
    | none => simp [hrk] at h
    | some rk =>
      cases hk : CryptoGames.LibsignalSession.PublicKey.deserialize rk with
      | error _ => simp [hrk, hk, bind, Except.bind] at h
      | ok k =>
        cases hc : p.counter with
        | none => simp [hrk, hk, hc, bind, Except.bind] at h
        | some c =>
          cases hct : p.ciphertext with
          | none => simp [hrk, hk, hc, hct, bind, Except.bind] at h
          | some ct => simp [hrk, hk, hc, hct] at h; subst h; exact ⟨p, rfl, rfl⟩

theorem encMsg_tryFrom_inv_poly {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes} {b : HwBytes} {m : SignalMessage}
    (hb : gamma i S g (encMsg st coins pq pt) = b)
    (hrk_len : (gamma i S g (dhPk st.dhs)).length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec b = .ok m) :
    let msg := encSig st coins pq pt
    gamma i S g msg.wire = b.take (b.length - 8) ∧
    gamma i S g msg.mac = b.drop (b.length - 8) ∧
    gamma i S g msg.ciphertext = m.ciphertext ∧
    gamma i S g msg.ratchetKey = m.senderRatchetKey.bytes.toList ∧
    gamma i S g msg.pqRatchet = m.pqRatchet ∧
    msg.counter.toNat = m.counter.toNat ∧
    msg.version.toNat = m.messageVersion.toNat := by
  intro msg
  have hcat : b = gamma i S g msg.wire ++ gamma i S g msg.mac := by
    rw [← hb]; unfold encMsg; exact gamma_concat i S g msg.wire msg.mac
  have hmac_len : (gamma i S g msg.mac).length = 8 := by
    dsimp only [msg, encSig]
    exact length_gamma_computeMac_real i S g _ _ _ _
  have htake : b.take (b.length - 8) = gamma i S g msg.wire := by
    rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.take_left' rfl]
  have hdrop : b.drop (b.length - 8) = gamma i S g msg.mac := by
    rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.drop_left' rfl]
  let f : WireFields :=
    { version := 4, ratchetKey := gamma i S g (dhPk st.dhs),
      counter := st.ns.toNat, previousCounter := st.pn.toNat,
      ciphertext := gamma i S g msg.ciphertext }
  have hwire : gamma i S g msg.wire =
      trWireBytes (g.addr msg.wire) canonicalVariation f (gamma i S g msg.pqRatchet) := by
    dsimp only [msg, encSig, f]
    exact gamma_trHonestWireMsg_poly i S g (dhPk st.dhs) st.ns st.pn msg.ciphertext msg.pqRatchet
  obtain ⟨_, hver_b, _, _, p, rk, hdec, hrk_p, hdeser, hctr_p, hct_p, _⟩ := tryFrom_ok_inv htry
  obtain ⟨p', hdec', hpq_m⟩ := tryFrom_ok_pqRatchet htry
  have hml : macLength = 8 := rfl
  rw [hml, htake, hwire] at hdec hdec'
  have hp_eq : p' = p := Option.some.inj (hdec'.symm.trans hdec)
  subst hp_eq
  obtain ⟨hrk_f, hctr_f, _, hct_f, hpq_f⟩ := decode_trWireBytes_canonical_inv hdec
  have hrk_val : rk = 0x05#8 :: f.ratchetKey := Option.some.inj (hrk_p.symm.trans hrk_f)
  rw [hrk_val] at hdeser
  obtain ⟨rest, hcons, _, hbytes_eq⟩ := deserialize_inv hdeser
  injection hcons with _ hrest
  subst hrest
  have hrk_res : gamma i S g msg.ratchetKey = m.senderRatchetKey.bytes.toList := by
    rw [hbytes_eq]; dsimp only [msg, encSig, f]
    exact (List.take_of_length_le (Nat.le_of_eq hrk_len)).symm
  have hct_res : gamma i S g msg.ciphertext = m.ciphertext :=
    (Option.some.inj (hct_p.symm.trans hct_f)).symm
  have hpq_res : gamma i S g msg.pqRatchet = m.pqRatchet := (hpq_m.trans hpq_f).symm
  have hctr_res : msg.counter.toNat = m.counter.toNat := by
    have hc_eq : m.counter = BitVec.ofNat 32 st.ns.toNat :=
      Option.some.inj (hctr_p.symm.trans hctr_f)
    dsimp only [msg, encSig]
    rw [hc_eq, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt st.ns.toBitVec.isLt).symm
  have hver_res : msg.version.toNat = m.messageVersion.toNat := by
    have hhead : b.headD 0 = BitVec.ofNat 8 (4 * 16 + canonicalVariation.versionLowNibble % 16) := by
      rw [hcat, hwire, DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
      simp [encodeWith, f]
    rw [hver_b, hhead]
    dsimp only [msg, encSig, messageVersion, canonicalVariation]
    decide
  exact ⟨htake.symm, hdrop.symm, hct_res, hrk_res, hpq_res, hctr_res, hver_res⟩

theorem encMsg_mem_recvRepresentationsOn_poly {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {st : TRState} {coins pq pt : Bytes} {b : HwBytes}
    (hak : (encMsg st coins pq pt).AttackerKnows tr)
    (hb : gamma i S g (encMsg st coins pq pt) = b)
    (hrk_len : (gamma i S g (dhPk st.dhs)).length = 32) :
    encMsg st coins pq pt ∈ recvRepresentationsOn i S g tr b := by
  have hparse := parse_encMsg st coins pq pt
  let msg := encSig st coins pq pt
  have hcat : b = gamma i S g msg.wire ++ gamma i S g msg.mac := by
    rw [← hb]; unfold encMsg; exact gamma_concat i S g msg.wire msg.mac
  have hmac_len : (gamma i S g msg.mac).length = 8 :=
    length_gamma_computeMac_real i S g _ _ _ _
  have htake : gamma i S g msg.wire = b.take (b.length - 8) := by
    rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.take_left' rfl]
  have hdrop : gamma i S g msg.mac = b.drop (b.length - 8) := by
    rw [hcat, List.length_append, hmac_len, Nat.add_sub_cancel, List.drop_left' rfl]
  refine ⟨hak, hb, by rw [hparse]; rfl, ?_⟩
  intro msg' hparse'
  rw [hparse] at hparse'
  injection hparse' with hmsg'
  subst hmsg'
  refine ⟨htake, hdrop, spqrHeaded_computeMac_false _ _ _ _, ?_⟩
  intro m htry
  obtain ⟨_, _, hct, hrk, hpq, hctr, hver⟩ := encMsg_tryFrom_inv_poly hb hrk_len htry
  exact ⟨hct, hrk, hpq, hctr, hver⟩

theorem encMsg_faithfulInner_poly {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes} {p : PreKeyFields}
    (hb : gamma i S g (encMsg st coins pq pt) = p.message)
    (hrk_len : (gamma i S g (dhPk st.dhs)).length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec p.message = .ok p.inner) :
    FaithfulInner i S g (encMsg st coins pq pt) p := by
  obtain ⟨hw, hm, hct, hrk, hpq, hctr, hver⟩ := encMsg_tryFrom_inv_poly hb hrk_len htry
  exact ⟨encSig st coins pq pt, parse_encMsg st coins pq pt,
    hw, hm, spqrHeaded_computeMac_false _ _ _ _, hct, hrk, hpq, hctr, hver⟩

/-! ## 3. Direct Wire Output Equations and Representation Membership Under `RealSpqrMatch` -/

private theorem send_wires_dagBytes_check :
    ((recvInFast 24 == preKeyWire none 7#32 9#32 w0.regIdA
       (ecKey (evictedPubOfIdx ⟨0, by decide⟩)) (dagBytes 68) (dagBytes 73)
       (dagBytes (sendWmacId 0))) &&
     (recvInFast 3 == preKeyWire none 7#32 9#32 w0.regIdA
       (ecKey (evictedPubOfIdx ⟨0, by decide⟩)) (dagBytes 68) (dagBytes 73)
       (dagBytes (sendWmacId 1))) &&
     ((List.range 10).all fun h =>
       recvInFast (5 + 2 * h) == wireWhisperTag :: dagBytes (sendWmacId (2 + h)))) = true := by
  rfl_kernel

theorem ev1_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    (ev 1).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m1Clean clsReal))) := by
  obtain ⟨hek, hct, hsends⟩ := cleanSendMsg_gamma_eq_real hfit.1.2.1 hfit.1.2.2
    (realSpqrSemantics_of_match hSpqrMatch) (gClean_pinned_real hfit hCompat)
  have hc := send_wires_dagBytes_check
  simp only [Bool.and_eq_true] at hc
  have hm1 : m1Clean clsReal = cleanSendMsg clsReal 0 := rfl
  rw [ev1_to_ev24, recvIn_eq_fast (by decide), beq_iff_eq.mp hc.1.1,
      hfit.1.1.2.2.1, ikA_pub_eq_real hfit, hek, hct, hm1, hsends 0 (by decide)]

theorem ev2_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    (ev 2).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m2Clean clsReal))) := by
  obtain ⟨hek, hct, hsends⟩ := cleanSendMsg_gamma_eq_real hfit.1.2.1 hfit.1.2.2
    (realSpqrSemantics_of_match hSpqrMatch) (gClean_pinned_real hfit hCompat)
  have hc := send_wires_dagBytes_check
  simp only [Bool.and_eq_true] at hc
  have hm2 : m2Clean clsReal = cleanSendMsg clsReal 1 := rfl
  rw [ev2_to_ev3, recvIn_eq_fast (by decide), beq_iff_eq.mp hc.1.2,
      hfit.1.1.2.2.1, ikA_pub_eq_real hfit, hek, hct, hm2, hsends 1 (by decide)]

theorem whisper_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) :
    (ev (4 + 2 * h)).exit =
      some (0, wireWhisperTag ::
        gamma interp S (gClean r clsReal)
          (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h))) := by
  obtain ⟨_, _, hsends⟩ := cleanSendMsg_gamma_eq_real hfit.1.2.1 hfit.1.2.2
    (realSpqrSemantics_of_match hSpqrMatch) (gClean_pinned_real hfit hCompat)
  have hc := send_wires_dagBytes_check
  simp only [Bool.and_eq_true] at hc
  have hh_eq := beq_iff_eq.mp (List.all_eq_true.mp hc.2 h (List.mem_range.mpr hh))
  have hw := (whisper_wire_eq (hr_mem_whisper hh) (by omega)).1
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw
  have hmem_in : 5 + 2 * h ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24] : List Nat) := by
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
        h = 8 ∨ h = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hterm_eq : cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) =
      cleanSendMsg clsReal (2 + h) := by
    rw [cleanRecvTerm_eq_r0_real hfit]
    have hsum := (summary_at_whisperOrReplay clsReal cleanSpqrIdxs (hr_mem_whisper hh)).2.2.2.2
    have hne24 : ¬ (5 + 2 * h = 24) := by omega
    have hdiv : (5 + 2 * h - 5) / 2 + 2 = 2 + h := by omega
    simpa only [hne24, ↓reduceIte, hdiv] using hsum
  rw [hw, recvIn_eq_fast hmem_in, hh_eq, hterm_eq, hsends (2 + h) (by omega)]

theorem trClean3_sent_eqs_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r) :
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 25 = some o1.ek ∧
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 26 = some o1.ct ∧
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 44 =
      some (m2Clean clsReal) := by
  rw [runTrace_eq_r0_real hfit]
  have htake3 : ssClean clsReal cleanSpqrIdxs 3 =
      [Step.aliceStart "alice" "bob" 4 6 bh1,
       Step.messageEncrypt "alice" 30 (clsReal 0) 33,
       Step.messageEncrypt "alice" 36 (clsReal 1) 40] := rfl
  have hrun3 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) = trClean3 clsReal := by
    unfold runTrace; rw [setupTrace_eq_t4 r0_fits_pinned, htake3]; dsimp only [runSteps]
    rw [(s0_next_ok).1, (s1_next_ok clsReal).1, (s2_next_ok clsReal).1]
  rw [hrun3]
  have h53 : t5 ≤ trClean3 clsReal :=
    DY.Trace.le_trans _ _ _ (encTrGen_le ..) (encTrGen_le ..)
  have hat25 : (trClean3 clsReal).at? 25 = some (NetE o1.ek) := by
    refine at?_mono h53 ?_
    dsimp only [t5, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt, o1,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt]
    rw [t4_length]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (DY.Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hat26 : (trClean3 clsReal).at? 26 = some (NetE o1.ct) := by
    refine at?_mono h53 ?_
    dsimp only [t5, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt, o1,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt]
    rw [t4_length]
    exact at?_mono (le_append_of_le (le_append_of_le
      (le_append_of_le (DY.Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hat44 : (trClean3 clsReal).at? 44 = some (NetE (m2Clean clsReal)) := by
    dsimp only [trClean3, encTrGen, m2Clean]
    have hm : rnd (trClean2 clsReal).length 32 = pt2Clean := by rw [trClean2_length]; rfl
    have hc : rnd ((trClean2 clsReal).length + 1) (clsReal 1) = coins2Clean clsReal := by
      rw [trClean2_length]; rfl
    rw [hm, hc]
    exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
  refine ⟨?_, ?_, ?_⟩
  · rw [DY.Trace.getMessageSentAt_eq_1, hat25]
  · rw [DY.Trace.getMessageSentAt_eq_1, hat26]
  · rw [DY.Trace.getMessageSentAt_eq_1, hat44]

private theorem dhsA_rk_len_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (hfit : evictedCompFitsReal (interp, W) r) :
    (gamma interp S (gClean r clsReal) (dhPk (rnd 24 32))).length = 32 := by
  rw [gamma_dhPk_ratchetTs_real (S := S) hfit (by decide)]
  exact evictedPubOfIdx_len _

theorem cleanPreKeyRep_mem_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    cleanPreKeyRep r clsReal cleanSpqrIdxs ∈
      preKeyRepresentationsOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) (ev 3).input ∧
    OpkNamed r (ev 3).input false := by
  have hrep_eq : cleanPreKeyRep r clsReal cleanSpqrIdxs =
      { ek := o1.ek, ct := o1.ct, msg := m2Clean clsReal } :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans
      (cleanPreKeyRep_eq r0_fits_pinned)
  rw [hrep_eq]
  obtain ⟨hs25, hs26, hs44⟩ := trClean3_sent_eqs_real hfit
  obtain ⟨_, p₃, hp₃, _, _, _⟩ := ev3_preKey_fields
  have hfull := ev3_full_fields hp₃
  have hev3_in : (ev 3).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m2Clean clsReal)) := by
    have hcomb := ev2_to_ev3.symm.trans (ev2_out_real hfit hSpqrMatch hCompat)
    injection hcomb with hpair
    exact (Prod.mk.inj hpair).2
  obtain ⟨_, hp₃_ct, hp₃_bk, hp₃_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev3_in ev3_input_len_lt hp₃
  have hopk : OpkNamed r (ev 3).input false := ⟨p₃, hp₃, hfull.2.2.1⟩
  have hbk_take : p₃.baseKey.take 33 = ecKey (gamma interp S (gClean r clsReal) o1.ek) := by
    have hlen33 : p₃.baseKey.length = 33 := by rw [hfull.2.2.2.2.2.1]; decide
    rw [List.take_of_length_le (Nat.le_of_eq hlen33), hp₃_bk]
  have hik_take : p₃.identityKey.take 33 =
      ecKey (pubBytes interp (secretBytes r 0)) := by
    rw [hfull.2.2.2.2.2.2.1, ikA_pub_eq_real hfit]
    have hlen33 : (ecKey (evictedPubOfIdx ⟨0, by decide⟩)).length = 33 := by decide
    exact List.take_of_length_le (Nat.le_of_eq hlen33)
  have hspkId : p₃.signedPreKeyId = r.spkId := by
    rw [hfull.2.1, hfit.1.1.2.2.2.2.1]; rfl
  have hkpkId : p₃.kyberPreKeyId = some r.kpkId := by
    rw [hfull.2.2.2.1, hfit.1.1.2.2.2.2.2.1]; rfl
  have hfaith : FaithfulInner interp S (gClean r clsReal) (m2Clean clsReal) p₃ :=
    encMsg_faithfulInner_poly hp₃_msg.symm (dhsA_rk_len_real r S hfit)
      (tryFrom_of_parsePreKeyWire hp₃)
  have hver : p₃.version = 4 := by
    have hp' := hp₃
    rw [hev3_in] at hp'
    simp only [parsePreKeyWire, preKeyWire, ↓reduceIte,
      DY.Libsignal.Composed.Refinement.parsePreKey] at hp'
    split at hp'
    · cases hp'
    · split at hp'
      · cases hp'
      · split at hp'
        · split at hp'
          · split at hp'
            · injection hp' with hp'; subst hp'; dsimp only; decide
            · cases hp'
          · cases hp'
        · cases hp'
  refine ⟨⟨getMessageSentAt_attackerKnows hs25,
    getMessageSentAt_attackerKnows hs26,
    getMessageSentAt_attackerKnows hs44,
    ⟨p₃, hp₃, hbk_take, hp₃_ct, hp₃_msg, hver, hspkId, hkpkId, hik_take, false, hopk⟩,
    p₃, hp₃, hfaith⟩, hopk⟩

theorem cleanRecvTerm_mem_whisper_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) :
    cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) ∈
      recvRepresentationsOn interp S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)))
        ((ev (5 + 2 * h)).input.drop 1) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  have hw_eq := whisper_wire_eq (hr_mem_whisper hh) (by omega)
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw_eq
  have hcomb := hw_eq.1.symm.trans (whisper_out_real hfit hSpqrMatch hCompat hh)
  injection hcomb with hpair
  have hin : (ev (5 + 2 * h)).input =
      wireWhisperTag :: gamma interp S (gClean r clsReal)
        (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) :=
    (Prod.mk.inj hpair).2
  have hdrop : (ev (5 + 2 * h)).input.drop 1 =
      gamma interp S (gClean r clsReal) (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) := by
    rw [hin]; rfl
  have hsent_r : (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))).getMessageSentAt
      (55 + 14 * h + 6) = some (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) := by
    rw [runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
    exact w.msg_sent
  have hak := getMessageSentAt_attackerKnows hsent_r
  have hterm_r0 : cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) =
      cleanRecvTerm r0 clsReal cleanSpqrIdxs (5 + 2 * h) :=
    cleanRecvTerm_eq_r0_real hfit _ _ _
  rw [hterm_r0, w.term_eq] at hak hdrop ⊢
  have hrk_len : (gamma interp S (gClean r clsReal) (dhPk w.stSend.dhs)).length = 32 := by
    rw [w.inv.dhs_eq.1, gamma_dhPk_ratchetTs_real (S := S) hfit w.inv.ts_mem]
    exact evictedPubOfIdx_len _
  exact encMsg_mem_recvRepresentationsOn_poly hak hdrop.symm hrk_len

theorem cleanRecvTerm_mem_24_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hp : parsePreKeyWire (ev 24).input = some p) :
    cleanRecvTerm r clsReal cleanSpqrIdxs 24 ∈
      recvRepresentationsOn interp S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 24)) p.message := by
  have hsent : (runTrace r (ssClean clsReal cleanSpqrIdxs 24)).getMessageSentAt 37 =
      some (m1Clean clsReal) := by
    rw [runTrace_eq_r0_real hfit]
    have htake2 : (cleanCallSteps clsReal cleanSpqrIdxs).take 2 =
        [Step.aliceStart "alice" "bob" 4 6 bh1,
         Step.messageEncrypt "alice" 30 (clsReal 0) 33] := rfl
    have h2_le_24 : trClean2 clsReal ≤ runTrace r0 (ssClean clsReal cleanSpqrIdxs 24) := by
      unfold runTrace ssClean
      rw [setupTrace_eq_t4 r0_fits_pinned, List.take_of_length_le (by rw [cleanCallSteps_length])]
      have hsplit := (List.take_append_drop 2 (cleanCallSteps clsReal cleanSpqrIdxs)).symm
      rw [hsplit, runSteps_append, htake2]
      dsimp only [runSteps]
      rw [(s0_next_ok).1, (s1_next_ok clsReal).1]
      exact runSteps_le _ _
    have hm1 : (trClean2 clsReal).at? 37 = some (NetE (m1Clean clsReal)) := by
      dsimp only [trClean2, encTrGen, m1Clean]
      have hm : rnd t5.length 32 = pt1Clean := by rw [t5_length]; rfl
      have hc : rnd (t5.length + 1) (clsReal 0) = coins1Clean clsReal := by rw [t5_length]; rfl
      rw [hm, hc]
      exact at?_append_at _ _ (by simp only [append_len, t5_length])
    have hat : (runTrace r0 (ssClean clsReal cleanSpqrIdxs 24)).at? 37 =
        some (NetE (m1Clean clsReal)) :=
      at?_mono h2_le_24 hm1
    rw [DY.Trace.getMessageSentAt_eq_1, hat]
  have hev24_in : (ev 24).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m1Clean clsReal)) := by
    have hcomb := ev1_to_ev24.symm.trans (ev1_out_real hfit hSpqrMatch hCompat)
    injection hcomb with hpair
    exact (Prod.mk.inj hpair).2
  obtain ⟨_, _, _, hp_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev24_in ev24_input_len_lt hp
  rw [cleanRecvTerm_eq_r0_real hfit, cleanRecvTerm_24_eq r0_fits_pinned]
  exact encMsg_mem_recvRepresentationsOn_poly (getMessageSentAt_attackerKnows hsent)
    hp_msg.symm (dhsA_rk_len_real r S hfit)

/-! ## 4. Polymorphic `DrawsMatch`, `RunMatches`, `Explains`, and Acceptance -/

private theorem forall2_append_local {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

private theorem kyber_pieces_flatten_local :
    ∀ n ≤ 32, ∀ (b : HwBytes), b.length = 192 →
      ((List.range n).map fun j =>
        DY.Libsignal.Composed.Refinement.slice b (32 + 4 * j) 4).flatten =
      DY.Libsignal.Composed.Refinement.slice b 32 (4 * n)
  | 0, _, _, _ => by simp [DY.Libsignal.Composed.Refinement.slice]
  | n + 1, _, b, hlen => by
    rw [List.range_succ, List.map_append, List.flatten_append,
        kyber_pieces_flatten_local n (by omega) b hlen]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, DY.Libsignal.Composed.Refinement.slice]
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.take_add, List.drop_drop]

private theorem kyber_pieces_forall2_poly (i : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (cls : Nat → Nat) :
    ∀ n ≤ 32,
      List.Forall₂
        (fun p v => BytesMatchEntry i r S (gClean r cls) .rng p v)
        ((List.range n).map fun j =>
          DY.Libsignal.Composed.Refinement.slice (ev 0).coins (32 + 4 * j) 4)
        ((List.range n).map fun j => ⟨.rng, [randTerm 23 32], .kyberCoin j, none⟩)
  | 0, _ => .nil
  | n + 1, _ => by
    obtain ⟨hlen192, _, _, hent_len, _, hent_at⟩ := ev0_coins_facts
    rw [List.range_succ, List.map_append, List.map_append]
    refine forall2_append_local (kyber_pieces_forall2_poly i r S cls n (by omega)) ?_
    refine List.Forall₂.cons ?_ .nil
    refine ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
    · simp only [DY.Libsignal.Composed.Refinement.slice, List.length_take, List.length_drop,
        hlen192]; omega
    · rw [gamma_randTerm_nz i S (gClean r cls) (by decide), gClean_sigma_23]; exact hent_len
    · rw [gamma_randTerm_nz i S (gClean r cls) (by decide), gClean_sigma_23, hent_at n (by omega)]
      dsimp only [DY.Libsignal.Composed.Refinement.slice]
      cases (ev 0).coins.drop (32 + 4 * n) <;> rfl

private theorem drawsMatch_ev0_poly (i : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (cls : Nat → Nat) :
    DrawsMatch i r S (gClean r cls)
      (rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++
          [{ rngEntry (randTerm 24 32) with anchor := some 27 }]))
      (ev 0).coins := by
  have hlen192 := ev0_coins_facts.1
  let sl := DY.Libsignal.Composed.Refinement.slice
  let kpcs := (List.range 32).map fun j => sl (ev 0).coins (32 + 4 * j) 4
  refine ⟨sl (ev 0).coins 0 32 :: (kpcs ++ [sl (ev 0).coins 160 32]), ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [kpcs] at hp
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl <;>
      (intro heq; have := congrArg List.length heq;
       simp only [sl, DY.Libsignal.Composed.Refinement.slice, List.length_take, List.length_drop,
         hlen192, List.length_nil] at this; omega)
  · simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
    rw [kyber_pieces_flatten_local 32 (Nat.le_refl 32) (ev 0).coins hlen192]
    have hcat : sl (ev 0).coins 0 32 ++ (sl (ev 0).coins 32 128 ++ sl (ev 0).coins 160 32) =
        (ev 0).coins := by
      simp only [sl, DY.Libsignal.Composed.Refinement.slice, List.drop_zero]
      rw [← List.append_assoc]
      have h1 : (ev 0).coins.take 32 ++ ((ev 0).coins.drop 32).take 128 =
          (ev 0).coins.take 160 := by
        simpa using (List.take_add (i := 32) (j := 128) (l := (ev 0).coins)).symm
      rw [h1]
      have h2 : (ev 0).coins.take 160 ++ ((ev 0).coins.drop 160).take 32 =
          (ev 0).coins.take 192 := by
        simpa using (List.take_add (i := 160) (j := 32) (l := (ev 0).coins)).symm
      rw [h2, List.take_of_length_le (Nat.le_of_eq hlen192)]
    rw [hcat]
  · refine List.Forall₂.cons ?_
      (forall2_append_local (kyber_pieces_forall2_poly i r S cls 32 (Nat.le_refl 32))
        (List.Forall₂.cons ?_ .nil))
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil,
        gamma_randTerm_nz i S (gClean r cls) (by decide : 32 ≠ 0), gClean_sigma_22]; rfl
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil,
        gamma_randTerm_nz i S (gClean r cls) (by decide : 32 ≠ 0), gClean_sigma_24]; rfl

private theorem drawsMatch_single32_poly (i : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (cls : Nat → Nat)
    {ts : Nat} {coins : HwBytes}
    (hlen : 32 ≤ coins.length)
    (hsig : (gClean r cls).σ ts 32 = coins.take 32) :
    DrawsMatch i r S (gClean r cls) [rngEntry (randTerm ts 32)] coins := by
  refine ⟨[coins.take 32], ?_, ?_, List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; intro heq
    have := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at this; omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.take_prefix 32 coins
  · simp only [rngEntry, List.map_cons, List.map_nil,
      gamma_randTerm_nz i S (gClean r cls) (by decide : 32 ≠ 0), hsig]

private theorem drawsMatch_enc64_poly (i : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (cls : Nat → Nat)
    {ts : Nat} {coins : HwBytes}
    (hlen : 64 ≤ coins.length)
    (hsig : (gClean r cls).σ ts 64 = coins.take 64) :
    DrawsMatch i r S (gClean r cls) [rngEntry (randTerm ts 64)] coins := by
  refine ⟨[coins.take 64], ?_, ?_, List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; intro heq
    have := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at this; omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.take_prefix 64 coins
  · simp only [rngEntry, List.map_cons, List.map_nil,
      gamma_randTerm_nz i S (gClean r cls) (by decide : 64 ≠ 0), hsig]

private inductive CleanStepsMatchReal (i : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    Option BundlePreKeyIds → Option BundlePreKeyIds → ExecTrace →
      List Step → List CliEvent → List VisEntry → Prop
  | nil (ids : Option BundlePreKeyIds) (tr : ExecTrace) :
      CleanStepsMatchReal i r S g ids ids tr [] [] []
  | cons {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
      {s : Step} {ss : List Step} {e : RunEvent} {evs : List CliEvent}
      {v vs : List VisEntry} :
      mid = nextBundleIds ids e →
      RunMatches i r S g tr s e v ids →
      CleanStepsMatchReal i r S g mid outIds (s.next tr) ss evs vs →
      CleanStepsMatchReal i r S g ids outIds tr (s :: ss) (.run e :: evs) (v ++ vs)

private theorem CleanStepsMatchReal.snoc {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids mid outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    {s : Step} {e : RunEvent} {v : List VisEntry}
    (hm : CleanStepsMatchReal i r S g ids mid tr ss evs vis)
    (hnext : outIds = nextBundleIds mid e)
    (hrm : RunMatches i r S g (runSteps ss tr) s e v mid) :
    CleanStepsMatchReal i r S g ids outIds tr (ss ++ [s]) (evs ++ [.run e]) (vis ++ v) := by
  induction hm with
  | nil =>
    rw [List.nil_append, List.nil_append, List.nil_append, ← List.append_nil v]
    exact CleanStepsMatchReal.cons hnext hrm (.nil outIds _)
  | cons hmid hrm0 _ ih =>
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact CleanStepsMatchReal.cons hmid hrm0 (ih hnext hrm)

private theorem CleanStepsMatchReal.toMatchesEventsAt {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids outIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : CleanStepsMatchReal i r S g ids outIds tr ss evs vis) :
    MatchesEventsAt i r S g ids tr ss evs vis := by
  induction hm with
  | nil => exact .nil (by simp)
  | cons hmid hrm _ ih =>
    subst hmid
    exact .run1 (pre := []) (by simp) hrm ih

private def cleanInitIds (m : Nat) : Option BundlePreKeyIds :=
  if m = 0 then none else some (none, 7#32, 9#32)

private theorem runMatches_clean_0_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    RunMatches interp r S (gClean r clsReal) (setupTrace r)
      (.aliceStart "alice" "bob" 4 6 bh1) (ev 0)
      (stepView (.aliceStart "alice" "bob" 4 6 bh1) (setupTrace r) (runWrapped (ev 0)))
      none := by
  obtain ⟨hp0, hcmd0, hex0, _⟩ := ev0_cmd_and_exit
  obtain ⟨hlen_in, hbyte4, _, hsl46, hsl79, hsl147, hsl1716, _⟩ := ev0_bundle_slices
  have hNe : r.alice ≠ r.bob := by
    rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  rw [setupTrace_eq_r0_real hfit, setupTrace_eq_t4 r0_fits_pinned]
  refine ⟨rfl, by rw [hp0]; rfl, by rw [hcmd0]; trivial, (r_bob_eq_real hfit).symm,
    (s0_next_ok).2, ⟨[], hex0⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
      kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB))],
      .bundle, none⟩,
    rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
    [], by rw [stepView_s0, List.append_nil], ?_,
    drawsMatch_ev0_poly interp r S clsReal, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd0], ⟨hlen_in, ?_, ?_, ?_, ?_⟩, hbyte4⟩
    · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub, hsl46,
          gamma_dhPk_ratchetTs_real (S := S) hfit (by decide)]; rfl
    · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig, hsl79,
          ← hfit.1.1.2.2.2.2.2.2.2.2.2.1,
          ← (show gamma interp S (gClean r clsReal) (setupPublic r 5) =
              r.opaqueBytes (setupPublic r 5) from hCompat.2.1 r.spkSigTerm (by simp)),
          Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]; rfl
    · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub, hsl147,
          ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.1,
          ← (show gamma interp S (gClean r clsReal) (setupPublic r 6) =
              r.opaqueBytes (setupPublic r 6) from hCompat.2.1 r.pqpkPubTerm (by simp)),
          Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe]; rfl
    · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig, hsl1716,
          ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
          ← (show gamma interp S (gClean r clsReal) (setupPublic r 7) =
              r.opaqueBytes (setupPublic r 7) from hCompat.2.1 r.pqpkSigTerm (by simp)),
          Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]; rfl
  · unfold OutputsMatch; rw [hex0, hcmd0]; rfl

private theorem runMatches_clean_1_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    RunMatches interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs 1))
      (.messageEncrypt "alice" 30 (clsReal 0) 33) (ev 1)
      (stepView (.messageEncrypt "alice" 30 (clsReal 0) 33)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 1)) (runWrapped (ev 1)))
      (some (none, 7#32, 9#32)) := by
  have hrun1 : runTrace r (ssClean clsReal cleanSpqrIdxs 1) = t5 := by
    rw [runTrace_eq_r0_real hfit]; unfold runTrace
    rw [setupTrace_eq_t4 r0_fits_pinned]; exact (s0_next_ok).1
  have hp1 : (ev 1).party = "alice" := by unfold ev; rfl
  have hcmd1 : (ev 1).cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := by
    unfold ev; rfl
  have hex1 := ev1_out_real hfit hSpqrMatch hCompat
  rw [hrun1]
  refine ⟨rfl, by rw [hp1]; rfl, by rw [hcmd1]; trivial, trivial,
    (s1_next_ok clsReal).2, ⟨_, hex1⟩, rfl, ?_⟩
  refine ⟨⟨.pt, [randTerm 31 32], .single, none⟩,
    [rngEntry (randTerm 32 64)],
    [⟨.send, [o1.ek, o1.ct, m1Clean clsReal], .preKeySend, none⟩],
    by rw [send_runWrapped_prekey.1]; exact stepView_s1 clsReal, ?_,
    drawsMatch_enc64_poly interp r S clsReal (send_coins_ge_64 (s := 0) (by decide))
      (gClean_sigma_32 r clsReal 64),
    ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd1], ?_⟩
    simp only [List.map_cons, List.map_nil,
      gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), gClean_sigma_31]
  · unfold OutputsMatch
    rw [hex1, hcmd1]
    exact ⟨_, rfl, rfl, none, 7#32, 9#32, rfl, rfl⟩

private theorem runMatches_clean_2_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    RunMatches interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs 2))
      (.messageEncrypt "alice" 36 (clsReal 1) 40) (ev 2)
      (stepView (.messageEncrypt "alice" 36 (clsReal 1) 40)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 2)) (runWrapped (ev 2)))
      (some (none, 7#32, 9#32)) := by
  have htake2 : ssClean clsReal cleanSpqrIdxs 2 =
      [Step.aliceStart "alice" "bob" 4 6 bh1,
       Step.messageEncrypt "alice" 30 (clsReal 0) 33] := rfl
  have hrun2 : runTrace r (ssClean clsReal cleanSpqrIdxs 2) = trClean2 clsReal := by
    rw [runTrace_eq_r0_real hfit]; unfold runTrace
    rw [setupTrace_eq_t4 r0_fits_pinned, htake2]; dsimp only [runSteps]
    rw [(s0_next_ok).1, (s1_next_ok clsReal).1]
  have hp2 : (ev 2).party = "alice" := by unfold ev; rfl
  have hcmd2 : (ev 2).cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := by
    unfold ev; rfl
  have hex2 := ev2_out_real hfit hSpqrMatch hCompat
  rw [hrun2]
  refine ⟨rfl, by rw [hp2]; rfl, by rw [hcmd2]; trivial, trivial,
    (s2_next_ok clsReal).2, ⟨_, hex2⟩, rfl, ?_⟩
  refine ⟨⟨.pt, [randTerm 38 32], .single, none⟩,
    [rngEntry (randTerm 39 64)],
    [⟨.send, [o1.ek, o1.ct, m2Clean clsReal], .preKeySend, none⟩],
    by rw [send_runWrapped_prekey.2]; exact stepView_s2 clsReal, ?_,
    drawsMatch_enc64_poly interp r S clsReal (send_coins_ge_64 (s := 1) (by decide))
      (gClean_sigma_39 r clsReal 64),
    ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd2], ?_⟩
    simp only [List.map_cons, List.map_nil,
      gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), gClean_sigma_38]
  · unfold OutputsMatch
    rw [hex2, hcmd2]
    exact ⟨_, rfl, rfl, none, 7#32, 9#32, rfl, rfl⟩

private theorem runMatches_clean_3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hex3 : Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs 3)
      (visClean r clsReal 3) (trace0.take 3)) :
    RunMatches interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs 3))
      (.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)) (ev 3)
      (stepView (.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3))
        (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) (runWrapped (ev 3)))
      (some (none, 7#32, 9#32)) := by
  have htake3 : ssClean clsReal cleanSpqrIdxs 3 =
      [Step.aliceStart "alice" "bob" 4 6 bh1,
       Step.messageEncrypt "alice" 30 (clsReal 0) 33,
       Step.messageEncrypt "alice" 36 (clsReal 1) 40] := rfl
  have hrun3 : runTrace r (ssClean clsReal cleanSpqrIdxs 3) = trClean3 clsReal := by
    rw [runTrace_eq_r0_real hfit]; unfold runTrace
    rw [setupTrace_eq_t4 r0_fits_pinned, htake3]; dsimp only [runSteps]
    rw [(s0_next_ok).1, (s1_next_ok clsReal).1, (s2_next_ok clsReal).1]
  have hp3 : (ev 3).party = "bob" := by unfold ev; rfl
  obtain ⟨peer3, hcmd3⟩ : ∃ peer, (ev 3).cmd = .recv peer := by unfold ev; exact ⟨_, rfl⟩
  obtain ⟨hrep3, hopk3⟩ := cleanPreKeyRep_mem_real hfit hSpqrMatch hCompat
  have hrep_eq : cleanPreKeyRep r clsReal cleanSpqrIdxs =
      { ek := o1.ek, ct := o1.ct, msg := m2Clean clsReal } :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans
      (cleanPreKeyRep_eq r0_fits_pinned)
  rw [hrep_eq] at hrep3
  have hbks_nil : DY.Libsignal.Composed.Refinement.bobDoneBaseKeys
      (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) = [] :=
    Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux.bobDoneBaseKeys_eq_nil_of_no_recv
      hfit.1.1.1 hex3 (by decide +kernel)
  refine ⟨rfl, by rw [hp3]; rfl, by rw [hcmd3]; trivial, (r_alice_eq_real hfit).symm,
    by rw [hrun3]; exact (s3_next_ok clsReal).2, ⟨_, ev3_pt_eq_ev2⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [o1.ek, o1.ct, m2Clean clsReal], .preKeyRecv, none⟩,
    [rngEntry (randTerm 45 32)],
    [⟨.accept, [pt2Clean], .single, some 47⟩],
    by rw [hrun3]; exact stepView_s3 clsReal (runWrapped (ev 3)),
    ⟨by unfold inputKind; rw [hcmd3], hrep3.2.2.2.1, hopk3⟩,
    drawsMatch_single32_poly interp r S clsReal
      (active_recv_coins_ge_32 (by decide) (by decide))
      (gClean_sigma_45 r clsReal 32),
    ?_, hrep3, ?_⟩
  · unfold OutputsMatch
    rw [ev3_pt_eq_ev2, hcmd3]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil]
    rw [show pt2Clean = randTerm 38 32 from rfl,
        gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), gClean_sigma_38]
  · unfold PathFaithfulAt
    intro p _
    dsimp only
    rw [hbks_nil]
    rintro ⟨_, ⟨⟩, _⟩

private theorem runMatches_clean_whisper_send_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) :
    RunMatches interp r S (gClean r clsReal)
      (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h)))
      (.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h)) (55 + 14 * h + 2))
      (ev (4 + 2 * h))
      (stepView (.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h)) (55 + 14 * h + 2))
        (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h))) (runWrapped (ev (4 + 2 * h))))
      (some (none, 7#32, 9#32)) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  obtain ⟨hp, peer, hcmd⟩ := hr_send_party_cmd hh
  have hwrap : runWrapped (ev (4 + 2 * h)) = false := by
    rw [← sendCallOf_whisper hh]; exact send_runWrapped_whisper (by omega) (by omega)
  have hex := whisper_out_real hfit hSpqrMatch hCompat hh
  have hcoins : 64 ≤ (ev (4 + 2 * h)).coins.length := by
    rw [← sendCallOf_whisper hh]; exact send_coins_ge_64 (s := 2 + h) (by omega)
  have hok_s : (Step.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h))
      (55 + 14 * h + 2)).ok (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h))) = true := by
    rw [runTrace_eq_r0_real hfit]; exact w.ok_send
  have hview_s : stepView (.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h))
      (55 + 14 * h + 2)) (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h))) false =
      ⟨.pt, [randTerm (55 + 14 * h) 32], .single, none⟩ ::
        ([rngEntry (randTerm (55 + 14 * h + 1) 64)] ++
          [⟨.send, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩]) := by
    rw [runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
    exact w.view_send
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial,
    hok_s, ⟨_, hex⟩, rfl, ?_⟩
  refine ⟨⟨.pt, [randTerm (55 + 14 * h) 32], .single, none⟩,
    [rngEntry (randTerm (55 + 14 * h + 1) 64)],
    [⟨.send, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩],
    by rw [hwrap]; exact hview_s, ?_,
    drawsMatch_enc64_poly interp r S clsReal hcoins
      (gClean_sigma_whisper_coins r clsReal hh),
    ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨by unfold inputKind; rw [hcmd], ?_⟩
    simp only [List.map_cons, List.map_nil,
      gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0),
      gClean_sigma_whisper_pt r clsReal hh]
  · unfold OutputsMatch
    rw [hex, hcmd]
    exact ⟨_, rfl, rfl, _, rfl, rfl⟩

private theorem runMatches_clean_whisper_recv_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) :
    RunMatches interp r S (gClean r clsReal)
      (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)))
      (.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
      (ev (5 + 2 * h))
      (stepView (.messageDecrypt (hrReceiver h) (hrStHRecv h)
          (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
        (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))) (runWrapped (ev (5 + 2 * h))))
      (some (none, 7#32, 9#32)) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  obtain ⟨hp, peer, hcmd⟩ := hr_recv_party_cmd hh
  have hmem_rep := cleanRecvTerm_mem_whisper_real hfit hSpqrMatch hCompat hh
  obtain ⟨hw_out, hw_exit⟩ := whisper_wire_eq (hr_mem_whisper hh) (by omega)
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw_out hw_exit
  have hcomb := hw_out.symm.trans (whisper_out_real hfit hSpqrMatch hCompat hh)
  injection hcomb with hpair
  have hin : (ev (5 + 2 * h)).input =
      wireWhisperTag :: gamma interp S (gClean r clsReal)
        (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) :=
    (Prod.mk.inj hpair).2
  have hwrap : runWrapped (ev (5 + 2 * h)) = false := (hr_whisper_spec hh).1
  have hmem_rc : 5 + 2 * h ∈ recvCallIndices := by
    revert hh
    match h with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; decide
    | n + 10 => intro hh; omega
  have hcoins := active_recv_coins_ge_32 hmem_rc (by omega)
  have hok_r : (Step.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6)
      (55 + 14 * h + 2) 1).ok (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))) = true := by
    rw [runTrace_eq_r0_real hfit]; exact w.ok_recv
  have hview_r : stepView (.messageDecrypt (hrReceiver h) (hrStHRecv h)
      (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
      (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))) false =
      ⟨.recv, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩ ::
        ([rngEntry (randTerm (55 + 14 * h + 7) 32)] ++
          [⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩]) := by
    rw [runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
    exact w.view_recv
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial,
    hok_r, ⟨_, hw_exit⟩, rfl, ?_⟩
  refine ⟨⟨.recv, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩,
    [rngEntry (randTerm (55 + 14 * h + 7) 32)],
    [⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩],
    by rw [hwrap]; exact hview_r,
    ⟨by unfold inputKind; rw [hcmd], _, rfl, hin⟩,
    drawsMatch_single32_poly interp r S clsReal hcoins (gClean_sigma_whisper_dhs r clsReal hh),
    ?_, ?_, ?_⟩
  · unfold OutputsMatch
    rw [hw_exit, hcmd]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil]
    rw [show rnd (55 + 14 * h) 32 = randTerm (55 + 14 * h) 32 from rfl,
        gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0),
        gClean_sigma_whisper_pt r clsReal hh]
  · unfold ReadsFaithfully
    rw [hin]
    simpa [hin] using hmem_rep
  · intro p hp_pk
    rw [hin] at hp_pk
    have hne : wireWhisperTag ≠ DY.Libsignal.PQXDH.Refinement.wirePrekeyTag := by decide
    simp [parsePreKeyWire, hne] at hp_pk

private theorem cleanStepsMatch_upto_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    ∀ m ≤ 24,
      CleanStepsMatchReal interp r S (gClean r clsReal) none (cleanInitIds m) (setupTrace r)
        (ssClean clsReal cleanSpqrIdxs m) (trace0.take m) (visClean r clsReal m)
  | 0, _ => .nil none (setupTrace r)
  | j + 1, hle => by
    have hj24 : j < 24 := by omega
    have hm_prev := cleanStepsMatch_upto_real hfit hSpqrMatch hCompat j (by omega)
    obtain ⟨s, hs⟩ : ∃ s, (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some s := by
      have hlen : j < (cleanCallSteps clsReal cleanSpqrIdxs).length := by
        rw [cleanCallSteps_length]; exact hj24
      exact ⟨_, List.getElem?_eq_getElem hlen⟩
    rw [ssClean_succ hs, trace0_take_succ (by omega : j < 25), visClean_succ hj24 hs]
    by_cases hj0 : j = 0
    · subst hj0
      have hs0 : s = .aliceStart "alice" "bob" 4 6 bh1 := by
        injection hs with hs0; exact hs0.symm
      subst hs0
      exact hm_prev.snoc ev0_bundle_slices.2.2.1.symm (runMatches_clean_0_real hfit hCompat)
    · have hids_j : cleanInitIds j = some (none, 7#32, 9#32) := by
        unfold cleanInitIds; simp [hj0]
      have hids_succ : cleanInitIds (j + 1) = nextBundleIds (cleanInitIds j) (ev j) := by
        rw [hids_j, nextBundleIds_non_init (by omega) (by omega)]; rfl
      refine hm_prev.snoc hids_succ ?_
      rw [hids_j]
      change RunMatches interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs j)) s (ev j) _ _
      by_cases hj1 : j = 1
      · subst hj1
        have hs1 : s = .messageEncrypt "alice" 30 (clsReal 0) 33 := by
          injection hs with hs1; exact hs1.symm
        subst hs1; exact runMatches_clean_1_real hfit hSpqrMatch hCompat
      · by_cases hj2 : j = 2
        · subst hj2
          have hs2 : s = .messageEncrypt "alice" 36 (clsReal 1) 40 := by
            injection hs with hs2; exact hs2.symm
          subst hs2; exact runMatches_clean_2_real hfit hSpqrMatch hCompat
        · by_cases hj3 : j = 3
          · subst hj3
            have hs3 : s = .bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3) := by
              injection hs with hs3; exact hs3.symm
            subst hs3
            have hex3 : Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs 3)
                (visClean r clsReal 3) (trace0.take 3) :=
              ⟨hCompat, ghostWF_visClean_real 3 (by decide) hfit,
               modelRunWF_ssClean_real 3 hfit, hm_prev.toMatchesEventsAt⟩
            exact runMatches_clean_3_real hfit hSpqrMatch hCompat hex3
          · by_cases hpar : (j - 4) % 2 = 0
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 4 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              have hs_eq := hs.symm.trans (ccs_get_send clsReal hh)
              injection hs_eq with hs_eq; subst hs_eq
              exact runMatches_clean_whisper_send_real hfit hSpqrMatch hCompat hh
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 5 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              have hs_eq := hs.symm.trans (ccs_get_recv clsReal hh)
              injection hs_eq with hs_eq; subst hs_eq
              exact runMatches_clean_whisper_recv_real hfit hSpqrMatch hCompat hh

theorem explains_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {m : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hm24 : m ≤ 24) :
    Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs m)
      (visClean r clsReal m) (trace0.take m) :=
  ⟨hCompat, ghostWF_visClean_real m hm24 hfit, modelRunWF_ssClean_real m hfit,
   (cleanStepsMatch_upto_real hfit hSpqrMatch hCompat m hm24).toMatchesEventsAt⟩

theorem accepts_ssClean_whisper_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) (hk_eq : k = 5 + 2 * h) :
    ModelAcceptsTermAfterAttackerSends interp r S (gClean r clsReal)
      (ssClean clsReal cleanSpqrIdxs k) (trace0.take k) (ev k)
      (cleanRecvTerm r clsReal cleanSpqrIdxs k) := by
  subst hk_eq
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  refine ⟨[], .messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1,
    55 + 14 * h + 6, gClean r clsReal, visClean r clsReal ((5 + 2 * h) + 1),
    by simp, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · simp only [List.map_nil, List.append_nil, runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
    exact w.msg_sent
  · rw [List.map_nil, List.append_nil, ← ssClean_succ (ccs_get_recv clsReal hh),
        ← trace0_take_succ (by omega : 5 + 2 * h < 25)]
    exact explains_ssClean_real hfit hSpqrMatch hCompat (by omega)

/-! ## 5. `ReadCollisionCli` and `ReselectCollisionOn` Absence on `ssClean` -/

private theorem cleanCallSteps_step_props_local {cls : Nat → Nat} {j : Nat} {s : Step}
    (hj : j < 24) (hs : (cleanCallSteps cls cleanSpqrIdxs)[j]? = some s) :
    s.cls = .party ∧
    (∀ b a kh n mh pq idx, s = .bobStart b a kh n mh pq idx → j = 3 ∧ mh = mhClean3) ∧
    ∀ msgIdx, s.decryptMsgIdx? = some msgIdx →
      ∃ h < 10, j = 5 + 2 * h ∧ msgIdx = cleanMsgIdx j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hs0 : s = .aliceStart "alice" "bob" 4 6 bh1 := by injection hs with h; exact h.symm
    subst hs0; exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · by_cases hj1 : j = 1
    · subst hj1
      have hs1 : s = .messageEncrypt "alice" 30 (cls 0) 33 := by injection hs with h; exact h.symm
      subst hs1; exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    · by_cases hj2 : j = 2
      · subst hj2
        have hs2 : s = .messageEncrypt "alice" 36 (cls 1) 40 := by
          injection hs with h; exact h.symm
        subst hs2; exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · by_cases hj3 : j = 3
        · subst hj3
          have hs3 : s = .bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3) := by
            injection hs with h; exact h.symm
          subst hs3
          refine ⟨rfl, fun _ _ _ _ _ _ _ h => ?_, fun _ h => (by cases h)⟩
          injection h with _ _ _ _ hmh; subst hmh; exact ⟨rfl, rfl⟩
        · by_cases hpar : (j - 4) % 2 = 0
          · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 4 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
            rw [ccs_get_send cls hh] at hs; injection hs with hs; subst hs
            exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
          · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 5 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
            rw [ccs_get_recv cls hh] at hs; injection hs with hs; subst hs
            refine ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun msgIdx hdec => ?_⟩
            injection hdec with hdec; subst hdec
            refine ⟨h, hh, rfl, ?_⟩
            revert hh
            match h with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; decide
            | n + 10 => intro hh; omega

private theorem cleanCallSteps_mem_cls_party_local {cls : Nat → Nat} {s : Step}
    (hmem : s ∈ cleanCallSteps cls cleanSpqrIdxs) : s.cls = .party := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hj24 : j < 24 := by rwa [cleanCallSteps_length] at hj
  exact (cleanCallSteps_step_props_local hj24 (List.getElem?_eq_getElem hj)).1

private theorem matchesEventsAt_clean_pin_poly {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (evsA : List CliEvent) (j₀ : Nat) (ids : Option BundlePreKeyIds)
      (tr : ExecTrace) (ss₁ : List Step) (vis₁ : List VisEntry),
      MatchesEventsAt i r S g ids tr ss₁ evsA vis₁ →
      (∀ x ∈ ss₁, x.cls ≠ .invisible) →
      j₀ + evsA.length ≤ 25 →
      (∀ idx < evsA.length, evsA[idx]? = some (.run (ev (j₀ + idx)))) →
      ss₁.length = evsA.length ∧ vis₁ = visOfSteps tr j₀ ss₁
  | [], _, _, _, ss₁, vis₁, hm, hni, _, _ => by
    cases hm with
    | nil hinv =>
      cases ss₁ with
      | nil => exact ⟨rfl, rfl⟩
      | cons x _ => exfalso; exact hni x List.mem_cons_self (hinv x List.mem_cons_self)
  | c :: evsRest, j₀, _, tr, ss₁, vis₁, hm, hni, hle, hevs => by
    have hc0 := hevs 0 (by simp)
    rw [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at hc0
    subst hc0
    cases hm with
    | run1 hinv hrm hrest =>
      rename_i pre s ss' v vs
      cases pre with
      | cons x _ => exfalso; exact hni x (by simp) (hinv x List.mem_cons_self)
      | nil =>
        simp only [List.nil_append] at hni ⊢
        have hv_eq := hrm.2.2.2.2.2.2.1
        obtain ⟨hlen_rest, hvis_rest⟩ := matchesEventsAt_clean_pin_poly evsRest (j₀ + 1)
          _ (s.next tr) ss' vs hrest
          (fun x hx => hni x (List.mem_cons_of_mem s hx))
          (by simp only [List.length_cons] at hle; omega)
          (fun idx hidx => by
            have h := hevs (idx + 1) (by simp only [List.length_cons]; omega)
            rwa [List.getElem?_cons_succ, show j₀ + (idx + 1) = j₀ + 1 + idx by omega] at h)
        simp only [List.length_cons, hlen_rest, visOfSteps, hv_eq, hvis_rest]
        exact ⟨trivial, rfl⟩
    | run0 _ hrej _ =>
      exfalso
      exact ev_not_rejected j₀ (by simp only [List.length_cons] at hle; omega) hrej

theorem not_readCollisionCli_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hk24 : k ≤ 24) :
    ¬ ReadCollisionCli interp r S (gClean r clsReal)
        (ssClean clsReal cleanSpqrIdxs k) (trace0.take k) := by
  rintro ⟨evsA, evJ, evsB, ss₁, ss₂, m, vis₁, _,
    hevs_eq, hss_eq, _, _, hme, hscol⟩
  have htr0_len : trace0.length = 25 := by rw [trace0_eq_cliTrace, trace_eq_evs]; rfl
  have htake_len : (trace0.take k).length = k := by
    rw [List.length_take, htr0_len]; omega
  obtain ⟨j, hj_def⟩ : ∃ j, evsA.length = j := ⟨evsA.length, rfl⟩
  have hj_lt_k : j < k := by
    have := congrArg List.length hevs_eq
    rw [htake_len, List.length_append, List.length_cons, hj_def] at this
    omega
  have hevs_at : ∀ idx < evsA.length, evsA[idx]? = some (.run (ev (0 + idx))) := by
    intro idx hidx
    have h1 : (evsA ++ .run evJ :: evsB)[idx]? = evsA[idx]? := List.getElem?_append_left hidx
    rw [← hevs_eq, List.getElem?_take_of_lt (by omega)] at h1
    rw [Nat.zero_add]
    exact h1.symm.trans (trace0_getElem?_eq_ev (by omega))
  have hni : ∀ x ∈ ss₁, x.cls ≠ .invisible := by
    intro x hx
    have hx_sub : x ∈ ssClean clsReal cleanSpqrIdxs k := by
      rw [hss_eq]; exact List.mem_append_left _ hx
    have hx_all : x ∈ cleanCallSteps clsReal cleanSpqrIdxs := List.mem_of_mem_take hx_sub
    rw [cleanCallSteps_mem_cls_party_local hx_all]; decide
  obtain ⟨hss1_len, hvis1_eq⟩ := matchesEventsAt_clean_pin_poly evsA 0 none (setupTrace r) ss₁ vis₁
    hme hni (by omega) hevs_at
  have hss1_len_j : ss₁.length = j := hss1_len.trans hj_def
  have hss1_eq : ss₁ = ssClean clsReal cleanSpqrIdxs j := by
    have htake_j := congrArg (List.take j) hss_eq
    rw [ssClean, List.take_take, Nat.min_eq_left (by omega), List.take_left' hss1_len_j] at htake_j
    exact htake_j.symm
  subst hss1_eq
  have hvis1_clean : vis₁ = visClean r clsReal j := hvis1_eq
  subst hvis1_clean
  have hm_at : (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some m := by
    have hat_j := congrArg (fun l => l[j]?) hss_eq
    rw [ssClean, List.getElem?_take_of_lt hj_lt_k,
        List.getElem?_append_right (Nat.le_of_eq hss1_len_j),
        hss1_len_j, Nat.sub_self, List.getElem?_cons_zero] at hat_j
    exact hat_j
  cases hm_eq : m with
  | bobStart b a kh n mh pq idx =>
    obtain ⟨rfl, rfl⟩ :=
      (cleanCallSteps_step_props_local (by omega) hm_at).2.1 b a kh n mh pq idx hm_eq
    rw [hm_eq] at hscol
    rcases hscol with ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
    have hct26 : (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt mhClean3.ct =
        some o1.ct :=
      (trClean3_sent_eqs_real hfit).2.1
    rw [hct26] at hget_ct
    injection hget_ct with hct_eq
    subst hct_eq
    obtain ⟨hpq_term, hpq_bytes, hsk_bytes, he_bytes⟩ := kyberRow0_setup_eq_real hfit hCompat
    have hxct : (⟨ek, o1.ct, msg⟩ : DY.Libsignal.Composed.Refinement.PreKeyRep).ct =
        (kemEncap r.pqpkPubTerm (rnd 23 32)).1 := by
      dsimp only
      rw [Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma.o1_ct_eq,
          hpq_term]
    exact not_kyberMismatchOn_compKyberRow0 hfit.1.2.2 hxct hpq_bytes hsk_bytes he_bytes hkm
  | messageDecrypt _ _ msgIdx _ _ | messageDecryptSkipped _ _ msgIdx _ _ _ =>
    have hdec : m.decryptMsgIdx? = some msgIdx := by rw [hm_eq]; rfl
    rw [hm_eq] at hscol
    obtain ⟨_, t, _, hsent, hcoll⟩ := hscol
    obtain ⟨h, hh, rfl, hmsg_eq⟩ :=
      (cleanCallSteps_step_props_local (by omega) hm_at).2.2 msgIdx hdec
    subst hmsg_eq
    have ht_eq : cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) = t := by
      unfold cleanRecvTerm; rw [hsent]; rfl
    rw [← ht_eq] at hcoll
    exact not_recvCollisionOn_clean_real hfit hSpqrMatch (hr_mem_whisper hh) hCompat hcoll
  | _ => rw [hm_eq] at hscol; exact hscol

private theorem at_of_mem_availableStates_local {r : ProtocolSetup} {tr : ExecTrace} {st : TRState}
    (hst : st ∈ availableStates r tr) :
    ∃ idx me, tr.at? idx = some (StT me st) := by
  unfold availableStates storedStates DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hls_mem
  rcases hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) with _ | e
  · simp [hat] at hi
  · simp only [hat, Option.map_some, Option.some.injEq] at hi
    subst hi; rcases e with ⟨⟨me, _⟩⟩; exact ⟨i, me, hat⟩

private theorem ratchetKey_mem_of_stored_local {r : ProtocolSetup} {tr : ExecTrace}
    {msg : TRSignalMsg} {rk : Bytes}
    (hhon : AllRecvChainsHonest tr)
    (hmem : rk ∈ storedRatchetKeys r tr msg) :
    ∃ ts ∈ ratchetKeyTimestamps, rk = dhPk (rnd ts 32) := by
  unfold storedRatchetKeys at hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · obtain ⟨st, hst, hc_map⟩ := List.mem_flatMap.mp hleft
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc_map
    obtain ⟨idx, me, hat⟩ := at_of_mem_availableStates_local hst
    exact hhon idx me st hat c hc
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hright
    split at hi <;> try cases hi
    split at hi <;> try cases hi
    rename_i hcond
    obtain ⟨st, hst, hfind⟩ := List.any_eq_true.mp hcond.1
    unfold findRecvChain at hfind
    obtain ⟨c, hc, hbeq⟩ := List.find?_isSome.mp hfind
    have hrk_eq : c.ratchetKey = rk := beq_iff_eq.mp hbeq
    obtain ⟨idx, me, hat⟩ := at_of_mem_availableStates_local hst
    obtain ⟨ts, hts, hc_eq⟩ := hhon idx me st hat c hc
    exact ⟨ts, hts, hrk_eq.symm.trans hc_eq⟩

theorem not_reselectCollisionOn_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hk : k ∈ whisperOrReplayIndices) :
    ¬ ReselectCollisionOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs k)) (visClean r clsReal k)
        (honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k))
        (cleanRecvTerm r clsReal cleanSpqrIdxs k) := by
  rintro ⟨msg, hparse, rk, hrk_mem, hgam, hne, _⟩
  have hhon : AllRecvChainsHonest (runTrace r (ssClean clsReal cleanSpqrIdxs k)) := by
    rw [runTrace_eq_r0_real hfit]
    exact allRecvChainsHonest_ssClean k r0_fits_pinned validCoinLens_clsReal
  obtain ⟨ts₁, hts₁, hrk₁⟩ := ratchetKey_mem_of_stored_local hhon hrk_mem
  obtain ⟨ts₂, hts₂, hrk₂⟩ : ∃ ts₂ ∈ ratchetKeyTimestamps, msg.ratchetKey = dhPk (rnd ts₂ 32) := by
    by_cases hk24 : k = 24
    · subst hk24
      rw [cleanRecvTerm_eq_r0_real hfit, cleanRecvTerm_24_eq r0_fits_pinned,
          m1Clean, parse_encMsg] at hparse
      injection hparse with hmsg; subst hmsg
      exact ⟨24, by decide, rfl⟩
    · have hk_wh : k ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by
        simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact absurd rfl hk24
      obtain ⟨tsM, htsM, _, _, hrkM⟩ :=
        cleanRecvTerm_whisper_sent r0_fits_pinned validCoinLens_clsReal hk_wh
      rw [cleanRecvTerm_eq_r0_real hfit] at hparse
      exact ⟨tsM, htsM, hrkM msg hparse⟩
  rw [hrk₁, hrk₂] at hgam
  have hts_eq := gamma_ratchetKeyTimestamps_inj_real hfit hts₁ hts₂ hgam
  subst hts_eq
  exact hne (hrk₁.trans hrk₂.symm)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
