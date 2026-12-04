/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.Census443Memo
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.I0Laws
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB

/-!
# Certified Real-Primitive Prefix DAG Walk Across States, Sends, and Salts

Propagates `StateWitnessReal` (including exact `allSpqrBytes24` `gamma` values), `SendStepOutReal`,
and `honestSalts` `TermAtReal` witnesses across Calls `0..3` and all 10 ping-pong half-rounds on
`(gClean r clsReal, visClean r clsReal k)`, and packages `WhisperPrefixBundleReal` for every
`k ∈ whisperOrReplayIndices`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace Participant)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState createChain hmac kdfCk lit litByte maxReceiverChains setRecvChain spqrA2B
   spqrB2A)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry
   concretizeAll concretizeKemPk concretizeSign gamma gamma' honestSaltsOf kyberCoinEntries
   plaintextTerms prefixTerms principalTerms randTerm rngEntry runTrace runWrapped secretBytes
   setupPublic stepView storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShape fillFresh fillFresh_ne_11_17)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (createChain_comm dhPk_rnd_ne ratchetState recvSt rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (bh1 cB'' dhsA dhsB1 kh1 keys1 o1 seedB0 seedB0_eq spkB stA0 t4 t5)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux (pqSecretsList)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo (memoOK_spqrRecvState_pack)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedCompFitsPinned evictedHooks0 evictedI0 evictedRecordsI0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws
  (evictedI0_cryptoEquationsHold evictedI0_externContractsHoldCli evictedI0_gamma_kemPk
   evictedI0_gamma_randTerm_pos evictedI0_gamma_sign evictedI0_hooksAgree
   evictedI0_kyberCorrectOn evictedI0_pubCanonical evictedI0_torsionShiftsRejected
   evictedRecordsI0_ne evictedRecordsI0_randomsAt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0 w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanCallSteps cleanCallSteps_length cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagBytes dagOp dagSize honestSaltIds)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
  (SafeMemoReal TermAtReal safeMemoReal_lit_short safeMemoReal_plaintext safeMemoReal_spqrInit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (isConcatOp isKdfOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
  (decSt0 skippedStoredEvents)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allSalts13 allStates24 bobSkipEntry cleanSendMsg hrConfig hrStates pqKey0 pqKey1 pqKeyOf pqMsgOf
   recvStOf sendMsgOf sendStOf stA1c stA2c stB1c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_whisperOrReplay)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (recvDhsTs recvSkId sendPtBytes_len_lt8 sendPtTs sendWmacId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (createChain_dhPk isDhPkOp isRandOp norm_dhPk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
  (cls0 decSt0_toDRState encSt_toDRState getSendRow hrConfig_toDRState)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
  (ChainMeta StateMeta all_hr_steps_ok all_stateMetas_chains_ok checkCreateChain forall₂_append_one
   forall₂_mem_left hrConfigMeta hrMetas hrStepCheck initStates4 meta0 meta1 meta2 meta3
   prefixSaltsOf stateMetas stepRecvMeta stepSendMeta)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2 (whisperMsgMeta)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (send_runWrapped_prekey send_runWrapped_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs m1Clean m2Clean mhClean3 pt2Clean s0_next_ok s1_next_ok s2_next_ok
   setupTrace_eq_t4 trClean2 trClean3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (ccs_get_recv ccs_get_send hr_mem_whisper hr_whisper_spec sendCallOf_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
  (stepView_s0 stepView_s1 stepView_s2 visClean visClean_succ visOfSteps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
  (cleanHalfRound_at stepView_s3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (allSpqrBytes24 clsReal gamma_recvSt_bob3_real gamma_recvSt_hr_real gamma_spqrInit_a2b_real
   hrSpqrBytes not_initState_recvSt not_initState_sendStOf realSpqrSemantics_of_match sendCoinsReal
   sendSpqrStateBytes spqrRecvStateHybrid spqrSendStateHybrid stA0SpqrBytes stA1SpqrBytes
   stA2SpqrBytes stB1SpqrBytes validCoinLens_clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (CleanGhostPinnedReal SafeMemo2Real SendStepOutReal dagBytesReal_ek_ct_eq
   dagBytesReal_sendWmac_eq gClean_pinned_real handshake_termAt_real pqSecrets_safeMemo_real
   safeMemo2_trState_of_dr_real safeMemoReal_toSafeMemo2Real send_step_at_real termAtReal_concat_b
   termAtReal_dhPk_b termAtReal_dh_b termAtReal_kdf_b termAtReal_lit_b termAtReal_rand_b
   termAtReal_strLit)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Reference Setup `r0` Compatibility & `visClean` Decomposition -/

/-- The reference setup `r0 = evictedRecordsI0 w0` satisfies `evictedCompFitsPinned`, letting all
`interp`-independent trace and `stepView` theorems on `r0` apply directly. -/
theorem r0_fits_pinned : evictedCompFitsPinned (evictedI0, evictedHooks0) r0 := by
  have hpl : w0.Plausible := by decide +kernel
  have hw : w0.withOpk = false := rfl
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _, _⟩ := hpl
  have h5 := Symbolic.Swarm.CREF.b1_setupPublic_5 r0 (evictedRecordsI0_ne w0)
  have h6 := Symbolic.Swarm.CREF.b1_setupPublic_6 r0 (evictedRecordsI0_ne w0)
  have h7 := Symbolic.Swarm.CREF.b1_setupPublic_7 r0 (evictedRecordsI0_ne w0)
  have hR := evictedRecordsI0_randomsAt w0
  have o5 : r0.opaqueBytes (setupPublic r0 5) = w0.spkSig := by
    rw [h5]; show gamma evictedI0 w0.compSem w0.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if gamma evictedI0 w0.compSem w0.compGhost (randTerm 11 64) = fillFresh 11 64 then _
          else _) = _
    rw [evictedI0_gamma_randTerm_pos w0 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  have o6 : r0.opaqueBytes (setupPublic r0 6) = w0.kyberPk := by
    rw [h6]; show gamma evictedI0 w0.compSem w0.compGhost _ = _; rw [evictedI0_gamma_kemPk]; rfl
  have o7 : r0.opaqueBytes (setupPublic r0 7) = w0.kyberPkSig := by
    rw [h7]; show gamma evictedI0 w0.compSem w0.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if gamma evictedI0 w0.compSem w0.compGhost (randTerm 17 64) = fillFresh 11 64 then _
          else _) = _
    rw [evictedI0_gamma_randTerm_pos w0 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]
  have hwf : ProtocolSetupWF r0 := by
    refine ⟨evictedRecordsI0_ne w0, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
    · rw [hR]; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
    · rw [hR]; simpa [hw, r0, evictedRecordsI0, PQXDHSpqrSetup.fresh] using hnd
    · exact (congrArg List.length o5).trans hss
    · exact (congrArg List.length o6).trans hk
    · exact (congrArg List.length o7).trans hks
    · exact hslice.trans o6.symm
  have hs0 : secretBytes r0 0 = w0.aliceId := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs1 : secretBytes r0 1 = w0.bobId := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs2 : secretBytes r0 2 = w0.spk := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs3 : secretBytes r0 3 = fillFresh 11 64 := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs4 : secretBytes r0 4 = fillFresh 16 64 := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs5 : secretBytes r0 5 = fillFresh 17 64 := by
    rw [secretBytes, hR]; simp [r0, evictedRecordsI0, PQXDHSpqrSetup.fresh]
  exact ⟨⟨⟨hwf, rfl, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
      evictedI0_cryptoEquationsHold, evictedI0_pubCanonical,
      evictedI0_kyberCorrectOn r0 w0.kyberCts⟩,
     rfl, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩,
     evictedI0_torsionShiftsRejected, fun _ h => nomatch h⟩,
    evictedI0_externContractsHoldCli, evictedI0_hooksAgree⟩

theorem visClean_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (cls : Nat → Nat) (m : Nat) :
    visClean r cls m = visClean r0 cls m := by
  unfold visClean
  rw [setupTrace_eq_r0_real hfit]

/-- Number of `.send` steps in the first `m` clean calls (`m ≤ 24`). -/
@[expose] def nSendsClean (m : Nat) : Nat :=
  if m ≤ 1 then 0 else if m = 2 then 1 else 2 + (m - 3) / 2

private abbrev sendTerms (vs : List VisEntry) : List Bytes :=
  (vs.filter (·.kind == .send)).flatMap (·.terms)

private theorem plaintextTerms_append (xs ys : List VisEntry) :
    plaintextTerms (xs ++ ys) = plaintextTerms xs ++ plaintextTerms ys := by
  unfold plaintextTerms
  rw [List.filter_append, List.flatMap_append]

private theorem sendTerms_append (xs ys : List VisEntry) :
    sendTerms (xs ++ ys) = sendTerms xs ++ sendTerms ys := by
  unfold sendTerms
  rw [List.filter_append, List.flatMap_append]

private theorem no_pt_send_kyberCoinEntries (t : Bytes) :
    plaintextTerms (kyberCoinEntries t) = [] ∧ sendTerms (kyberCoinEntries t) = [] := by
  constructor
  · unfold plaintextTerms kyberCoinEntries
    rw [List.flatMap_eq_nil_iff]
    intro v hv
    obtain ⟨hmem, hkind⟩ := List.mem_filter.mp hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
    cases hkind
  · unfold sendTerms kyberCoinEntries
    rw [List.flatMap_eq_nil_iff]
    intro v hv
    obtain ⟨hmem, hkind⟩ := List.mem_filter.mp hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
    cases hkind

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

theorem visClean_pts_and_sends :
    ∀ m ≤ 24,
      plaintextTerms (visClean r0 clsReal m) =
        (List.range (nSendsClean m)).map (fun j => randTerm (sendPtTs j) 32) ∧
      ∀ t ∈ (visClean r0 clsReal m).filter (·.kind == .send) |>.flatMap (·.terms),
        t = o1.ek ∨ t = o1.ct ∨ ∃ j < nSendsClean m, t = cleanSendMsg clsReal j
  | 0, _ => by
    unfold visClean ssClean nSendsClean
    simp [visOfSteps, plaintextTerms]
  | j + 1, hle => by
    have hj24 : j < 24 := by omega
    obtain ⟨ih_pts, ih_sends⟩ := visClean_pts_and_sends j (by omega)
    have hlen : j < (cleanCallSteps clsReal cleanSpqrIdxs).length := by
      rw [cleanCallSteps_length]; exact hj24
    obtain ⟨s, hs⟩ : ∃ s, (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some s :=
      ⟨_, List.getElem?_eq_getElem hlen⟩
    rw [visClean_succ hj24 hs, plaintextTerms_append]
    change _ ∧ ∀ t ∈ sendTerms (visClean r0 clsReal j ++ _), _
    rw [sendTerms_append]
    by_cases hj0 : j = 0
    · subst hj0
      have hs0 : s = .aliceStart "alice" "bob" 4 6 bh1 := by injection hs with h; exact h.symm
      subst hs0
      have htr0 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 0) = t4 :=
        setupTrace_eq_t4 r0_fits_pinned
      obtain ⟨hk_pt, hk_send⟩ := no_pt_send_kyberCoinEntries (randTerm 23 32)
      have hv_pt : plaintextTerms (stepView (.aliceStart "alice" "bob" 4 6 bh1) t4
          (runWrapped (ev 0))) = [] := by
        rw [stepView_s0]
        change plaintextTerms ([_] ++ [_] ++ (kyberCoinEntries (randTerm 23 32) ++ [_])) = []
        rw [plaintextTerms_append, plaintextTerms_append, plaintextTerms_append, hk_pt]
        rfl
      have hv_send : sendTerms (stepView (.aliceStart "alice" "bob" 4 6 bh1) t4
          (runWrapped (ev 0))) = [] := by
        rw [stepView_s0]
        change sendTerms ([_] ++ [_] ++ (kyberCoinEntries (randTerm 23 32) ++ [_])) = []
        rw [sendTerms_append, sendTerms_append, sendTerms_append, hk_send]
        rfl
      rw [htr0, hv_pt, hv_send, List.append_nil, List.append_nil]
      have hns : nSendsClean 1 = nSendsClean 0 := rfl
      rw [hns]
      exact ⟨ih_pts, ih_sends⟩
    · by_cases hj1 : j = 1
      · subst hj1
        have hs1 : s = .messageEncrypt "alice" 30 (clsReal 0) 33 := by
          injection hs with h; exact h.symm
        subst hs1
        have htr1 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 1) = t5 := by
          unfold runTrace; rw [setupTrace_eq_t4 r0_fits_pinned]; exact (s0_next_ok).1
        rw [htr1, send_runWrapped_prekey.1, stepView_s1]
        have hne0 : (clsReal 0 != 0) = true := rfl
        simp only [hne0, ↓reduceIte]
        have hns1 : nSendsClean 1 = 0 := rfl
        have hns2 : nSendsClean 2 = 1 := rfl
        rw [hns1] at ih_pts ih_sends
        rw [hns2, ih_pts]
        refine ⟨rfl, fun t ht => ?_⟩
        rcases List.mem_append.mp ht with hprev | hcur
        · rcases ih_sends t hprev with h | h | ⟨idx, hlt, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · omega
        · change t ∈ [o1.ek, o1.ct, m1Clean clsReal] at hcur
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcur
          rcases hcur with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
      · by_cases hj2 : j = 2
        · subst hj2
          have hs2 : s = .messageEncrypt "alice" 36 (clsReal 1) 40 := by
            injection hs with h; exact h.symm
          subst hs2
          have htr2 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 2) = trClean2 clsReal := by
            unfold runTrace; rw [setupTrace_eq_t4 r0_fits_pinned]
            change (Step.messageEncrypt "alice" 30 (clsReal 0) 33).next
              ((Step.aliceStart "alice" "bob" 4 6 bh1).next t4) = trClean2 clsReal
            rw [(s0_next_ok).1, (s1_next_ok clsReal).1]
          rw [htr2, send_runWrapped_prekey.2, stepView_s2]
          have hne1 : (clsReal 1 != 0) = true := rfl
          simp only [hne1, ↓reduceIte]
          have hns2 : nSendsClean 2 = 1 := rfl
          have hns3 : nSendsClean 3 = 2 := rfl
          rw [hns2] at ih_pts ih_sends
          rw [hns3, ih_pts]
          refine ⟨rfl, fun t ht => ?_⟩
          rcases List.mem_append.mp ht with hprev | hcur
          · rcases ih_sends t hprev with h | h | ⟨idx, hlt, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨idx, by omega, rfl⟩)
          · change t ∈ [o1.ek, o1.ct, m2Clean clsReal] at hcur
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcur
            rcases hcur with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨1, by decide, rfl⟩)
        · by_cases hj3 : j = 3
          · subst hj3
            have hs3 : s = .bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3) := by
              injection hs with h; exact h.symm
            subst hs3
            have htr3 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) = trClean3 clsReal := by
              unfold runTrace; rw [setupTrace_eq_t4 r0_fits_pinned]
              change (Step.messageEncrypt "alice" 36 (clsReal 1) 40).next
                ((Step.messageEncrypt "alice" 30 (clsReal 0) 33).next
                  ((Step.aliceStart "alice" "bob" 4 6 bh1).next t4)) = trClean3 clsReal
              rw [(s0_next_ok).1, (s1_next_ok clsReal).1, (s2_next_ok clsReal).1]
            rw [htr3, stepView_s3]
            have hv_pt : plaintextTerms
                (⟨.recv, [o1.ek, o1.ct, m2Clean clsReal], .preKeyRecv, none⟩ ::
                 [rngEntry (randTerm 45 32), ⟨.accept, [pt2Clean], .single, some 47⟩]) = [] := rfl
            have hv_send : sendTerms
                (⟨.recv, [o1.ek, o1.ct, m2Clean clsReal], .preKeyRecv, none⟩ ::
                 [rngEntry (randTerm 45 32), ⟨.accept, [pt2Clean], .single, some 47⟩]) = [] := rfl
            rw [hv_pt, hv_send, List.append_nil, List.append_nil]
            have hns : nSendsClean 4 = nSendsClean 3 := rfl
            rw [hns]
            exact ⟨ih_pts, ih_sends⟩
          · by_cases hpar : (j - 4) % 2 = 0
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 4 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
              rw [ccs_get_send clsReal hh] at hs; injection hs with hs; subst hs
              have hwrap : runWrapped (ev (4 + 2 * h)) = false := by
                rw [← sendCallOf_whisper hh]; exact send_runWrapped_whisper (by omega) (by omega)
              rw [hwrap, w.view_send]
              have hne_cl : (clsReal (2 + h) != 0) = true := rfl
              simp only [hne_cl, ↓reduceIte]
              have hns_prev : nSendsClean (4 + 2 * h) = 2 + h := by
                unfold nSendsClean; simp only [show ¬ (4 + 2 * h ≤ 1) by omega,
                  show ¬ (4 + 2 * h = 2) by omega, ↓reduceIte]; omega
              have hns_next : nSendsClean (4 + 2 * h + 1) = (2 + h) + 1 := by
                unfold nSendsClean; simp only [show ¬ (4 + 2 * h + 1 ≤ 1) by omega,
                  show ¬ (4 + 2 * h + 1 = 2) by omega, ↓reduceIte]; omega
              rw [hns_prev] at ih_pts ih_sends
              rw [hns_next, ih_pts, List.range_succ, List.map_append, List.map_cons, List.map_nil]
              have hpt_ts : sendPtTs (2 + h) = 55 + 14 * h := by
                unfold sendPtTs; simp [show 2 + h ≠ 1 by omega]
              have hrecv_eq := (summary_at_whisperOrReplay clsReal cleanSpqrIdxs
                (hr_mem_whisper hh)).2.2.2.2
              have hidx_eq : (if 5 + 2 * h = 24 then 0 else (5 + 2 * h - 5) / 2 + 2) = 2 + h := by
                simp only [show ¬ (5 + 2 * h = 24) by omega, ↓reduceIte]; omega
              rw [hidx_eq] at hrecv_eq
              refine ⟨by rw [hpt_ts]; rfl, fun t ht => ?_⟩
              rcases List.mem_append.mp ht with hprev | hcur
              · rcases ih_sends t hprev with h0 | h0 | ⟨idx, hlt, rfl⟩
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr ⟨idx, by omega, rfl⟩)
              · change t ∈ [cleanRecvTerm r0 clsReal cleanSpqrIdxs (5 + 2 * h)] at hcur
                rw [List.mem_singleton] at hcur
                subst hcur
                exact Or.inr (Or.inr ⟨2 + h, by omega, hrecv_eq⟩)
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 5 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
              rw [ccs_get_recv clsReal hh] at hs; injection hs with hs; subst hs
              rw [(hr_whisper_spec hh).1, w.view_recv]
              have hv_pt : plaintextTerms
                  (⟨.recv, [cleanRecvTerm r0 clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩ ::
                   [rngEntry (randTerm (55 + 14 * h + 7) 32),
                    ⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩]) = [] := rfl
              have hv_send : sendTerms
                  (⟨.recv, [cleanRecvTerm r0 clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩ ::
                   [rngEntry (randTerm (55 + 14 * h + 7) 32),
                    ⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩]) = [] := rfl
              rw [hv_pt, hv_send, List.append_nil, List.append_nil]
              have hns_eq : nSendsClean (5 + 2 * h + 1) = nSendsClean (5 + 2 * h) := by
                unfold nSendsClean
                simp only [show ¬ (5 + 2 * h + 1 ≤ 1) by omega, show ¬ (5 + 2 * h + 1 = 2) by omega,
                  show ¬ (5 + 2 * h ≤ 1) by omega, show ¬ (5 + 2 * h = 2) by omega, ↓reduceIte]
                omega
              rw [hns_eq]
              exact ⟨ih_pts, ih_sends⟩

/-! ## 2. Real-Primitive `StateWitnessReal` and Half-Round DAG Walk -/

theorem termAtReal_createChain_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {rk : Bytes}
    {rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id : Nat}
    (hok : checkCreateChain rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id = true)
    (trk : TermAtReal dagSize dagOp dagBytesReal interp S g pts rk rk_id)
    (tsk1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts1 32) s1)
    (tpk1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts1 32)) pk1)
    (tsk2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts2 32) s2)
    (tpk2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) dh_id ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (hmac rk (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32))) prk_id ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (createChain rk (dhPk (rnd ts1 32)) (rnd ts2 32)).1 rk2_id ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (createChain rk (dhPk (rnd ts1 32)) (rnd ts2 32)).2 cks_id := by
  unfold checkCreateChain at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hprk_lt, hrk2_lt⟩, hc2_lt⟩, hcks_lt⟩,
    hdh_op⟩, hprk_op⟩, hrk2_op⟩, hc2_op⟩, hcks_op⟩ := hok
  have tb01 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (id := 2) (by decide +kernel)
  have tb02 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 2) 3 :=
    termAtReal_lit_b (id := 3) (by decide +kernel)
  have twrlbl : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "WhisperRatchet") 10 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have twri1 := termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01
  have twri2 := termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02
  have tdh := termAtReal_dh_b hc hReal hdh_op tsk1 tpk1 tsk2 tpk2
  have tprk := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hprk_lt, hprk_op⟩)
    trk tdh
  have trk2 := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hrk2_lt, hrk2_op⟩)
    tprk twri1
  have tc2 := termAtReal_concat_b (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc2_lt, hc2_op⟩)
    trk2 twri2
  have tcks := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hcks_lt, hcks_op⟩)
    tprk tc2
  rw [createChain_dhPk rk (rnd ts1 32) (rnd ts2 32)]
  exact ⟨tdh, tprk, trk2, tcks⟩

@[expose] def ChainRelReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) (c : RecvChain) (cm : ChainMeta) : Prop :=
  c.ratchetKey = dhPk (rnd cm.ts 32) ∧
  c.index = cm.index ∧
  c.rIdx = cm.rIdx ∧
  TermAtReal dagSize dagOp dagBytesReal interp S g pts c.ratchetKey cm.pk_id ∧
  TermAtReal dagSize dagOp dagBytesReal interp S g pts c.chainKey cm.ck_id

/-- Relates a clean local `TRState` `ls` (via its coin-erased counterpart `ls₀`) to `StateMeta` `m`
with `TermAtReal` witnesses for all ratchet roots, `SafeMemoReal` on `spqr`, and certified SPQR
state bytes `spqrBs`. -/
structure StateWitnessReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes)
    (ls ls₀ : DY.PersistentLocalState.LocalState TRState) (m : StateMeta)
    (spqrBs : HwBytes) : Prop where
  hpart : ls.participant = (if m.isBob then "bob" else "alice")
  hpart0 : ls₀.participant = (if m.isBob then "bob" else "alice")
  hdr : ls.state.toDRState = ls₀.state.toDRState
  hinit : ls₀.state.initiator = !m.isBob
  hpeer : ls₀.state.peer = (if m.isBob then "alice" else "bob")
  hns : ls₀.state.ns = m.ns
  hpn : ls₀.state.pn = m.pn
  hrIdx : ls₀.state.rIdx = m.rIdx
  hdhs_eq : ls₀.state.dhs = rnd m.dhs_ts 32
  spqr_sm : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts ls.state.spqr
  spqr_bs : gamma interp S g ls.state.spqr = spqrBs
  t_myIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    ls₀.state.myIk (if m.isBob then 31 else 30)
  t_peerIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    ls₀.state.peerIk (if m.isBob then 30 else 31)
  t_rk : TermAtReal dagSize dagOp dagBytesReal interp S g pts ls₀.state.rk m.rk_id
  t_dhs : TermAtReal dagSize dagOp dagBytesReal interp S g pts ls₀.state.dhs m.sk_id
  t_pk : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk ls₀.state.dhs) m.pk_id
  t_cks : TermAtReal dagSize dagOp dagBytesReal interp S g pts ls₀.state.cks m.cks_id
  t_sid : TermAtReal dagSize dagOp dagBytesReal interp S g pts ls₀.state.sid 88
  hchains : List.Forall₂ (ChainRelReal interp S g pts) ls₀.state.recv m.chains

private theorem forall₂_getLast_local {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hne : ys ≠ []) :
    ∃ x y, xs.getLast? = some x ∧ y ∈ ys ∧ R x y := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons a b _ _ hr hrest ih =>
    cases hrest with
    | nil => exact ⟨a, b, rfl, List.mem_cons_self, hr⟩
    | cons _ _ =>
      obtain ⟨x, y, hlast, hy, hxy⟩ := ih (by simp)
      exact ⟨x, y, hlast, List.mem_cons_of_mem _ hy, hxy⟩

theorem StateWitnessReal.safeMemo2 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {m : StateMeta} {spqrBs : HwBytes}
    (sw : StateWitnessReal interp S g pts ls ls₀ m spqrBs)
    (hm_ok : (!m.chains.isEmpty && m.chains.all (fun cm => decide (1 ≤ cm.rIdx))) = true) :
    SafeMemo2Real interp S g pts (DY.Comparse.serialize ls) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hm_ok
  obtain ⟨hne, hall_rIdx⟩ := hm_ok
  obtain ⟨cLast, cmLast, hlast, hcm_mem, hcRel⟩ := forall₂_getLast_local sw.hchains hne
  have hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob" := by
    rw [sw.hpart0]; cases m.isBob <;> simp
  have hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob" := by
    rw [sw.hpeer]; cases m.isBob <;> simp
  refine safeMemo2_trState_of_dr_real (sw.hpart.trans sw.hpart0.symm) sw.hdr hp_party hp_peer
    sw.spqr_sm ?_ ?_ hlast (hcRel.2.2.1 ▸ hall_rIdx cmLast hcm_mem)
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sw.t_myIk.safeMemo
    · exact sw.t_peerIk.safeMemo
    · exact sw.t_rk.safeMemo
    · exact sw.t_dhs.safeMemo
    · exact sw.t_cks.safeMemo
    · exact sw.t_sid.safeMemo
  · intro c hc
    obtain ⟨cm, _, hcr⟩ := forall₂_mem_left sw.hchains hc
    exact ⟨hcr.2.2.2.1.safeMemo, hcr.2.2.2.2.safeMemo⟩

theorem stateWitness_send_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {me : Participant} {sSt sSt₀ : TRState} {m : StateMeta} {spqrBs : HwBytes} {j curLen : Nat}
    (sw : StateWitnessReal interp S g pts ⟨me, sSt⟩ ⟨me, sSt₀⟩ m spqrBs)
    (hs : SendStepOutReal interp S g pts sSt j)
    (hcur : sendPtTs j = curLen) :
    StateWitnessReal interp S g pts
      ⟨me, sendStOf sSt (clsReal j) curLen⟩ ⟨me, sendStOf sSt₀ 0 curLen⟩
      (stepSendMeta m j)
      (spqrSendStateHybrid (sendSpqrStateBytes j) (sendCoinsReal j)) := by
  have hdr' : (sendStOf sSt (clsReal j) curLen).toDRState = (sendStOf sSt₀ 0 curLen).toDRState :=
    encSt_toDRState sw.hdr
  have hcks_eq : (sendStOf sSt (clsReal j) curLen).cks = (sendStOf sSt₀ 0 curLen).cks :=
    congrArg (·.cks) hdr'
  refine ⟨sw.hpart, sw.hpart0, hdr', sw.hinit, sw.hpeer, ?_, sw.hpn, sw.hrIdx, sw.hdhs_eq,
    hcur ▸ hs.spqr_sm, hcur ▸ hs.spqr_bytes, sw.t_myIk, sw.t_peerIk, sw.t_rk, sw.t_dhs, sw.t_pk,
    ?_, sw.t_sid, sw.hchains⟩
  · change sSt₀.ns + 1 = m.ns + 1; rw [sw.hns]
  · have t1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts
        (sendStOf sSt (clsReal j) curLen).cks (getSendRow j).nck_id := hcur ▸ hs.cks_next
    exact hcks_eq ▸ t1

private theorem forall₂_drop_local {α β : Type} {R : α → β → Prop} :
    ∀ (k : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop k) (ys.drop k)
  | 0, _, _, h => h
  | _ + 1, _, _, List.Forall₂.nil => List.Forall₂.nil
  | k + 1, _ :: _, _ :: _, List.Forall₂.cons _ h => forall₂_drop_local k h

private theorem setRecvChain_drop_append_local {chains : List RecvChain} {c c' : RecvChain}
    {k : Nat}
    (hne : ∀ y ∈ chains, y.ratchetKey ≠ c'.ratchetKey)
    (heq : c.ratchetKey = c'.ratchetKey) :
    setRecvChain ((chains ++ [c]).drop k) c' = (chains ++ [c']).drop k := by
  unfold setRecvChain
  rw [List.map_drop, List.map_append]
  have h1 : chains.map (fun y => if (y.ratchetKey == c'.ratchetKey) then c' else y) = chains := by
    induction chains with
    | nil => rfl
    | cons y ys ih =>
      have hy : (y.ratchetKey == c'.ratchetKey) = false :=
        beq_false_of_ne (hne y List.mem_cons_self)
      simp only [List.map_cons, hy, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (y :: ·) (ih (fun z hz => hne z (List.mem_cons_of_mem _ hz)))
  have h2 : [c].map (fun y => if (y.ratchetKey == c'.ratchetKey) then c' else y) = [c'] := by
    simp [heq]
  rw [h1, h2]

theorem hrConfig_sSt_not_init (cls : Nat → Nat) :
    ∀ H : Nat, (hrConfig cls H).2.2.1.spqr.view? DY.Spqr.InitState.SubF = none
  | 0 => not_initState_recvSt _ _
  | H + 1 => by
    unfold hrConfig
    rcases hrConfig cls H with ⟨_, _, _, _⟩
    exact not_initState_recvSt _ _

theorem stateWitness_recv_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {H : Nat}
    {peer : Participant} {rSt rSt₀ sSt sSt₀ : TRState} {mR mS : StateMeta}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g)
    (hH : H < 10)
    (hcfg : hrConfigMeta H = (mS, mR))
    (swR : StateWitnessReal interp S g pts ⟨peer, rSt⟩ ⟨peer, rSt₀⟩ mR (hrSpqrBytes H).2)
    (swS : StateWitnessReal interp S g pts ⟨if mS.isBob then "bob" else "alice", sSt⟩
            ⟨if mS.isBob then "bob" else "alice", sSt₀⟩ mS (hrSpqrBytes H).1)
    (hsync : createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs = (sSt₀.rk, sSt₀.cks))
    (hs : SendStepOutReal interp S g pts sSt (2 + H)) :
    let curLen := 55 + 14 * H
    let rOut := recvStOf rSt sSt (clsReal (2 + H)) curLen
    let rOut₀ := recvStOf rSt₀ sSt₀ 0 curLen
    StateWitnessReal interp S g pts ⟨peer, rOut⟩ ⟨peer, rOut₀⟩
      (stepRecvMeta mR mS (2 + H) (1 + H))
      (spqrRecvStateHybrid (hrSpqrBytes H).2
        (dagBytesReal (getSendRow (2 + H)).pq_id)) ∧
    createChain (sendStOf sSt₀ 0 curLen).rk (dhPk rOut₀.dhs) (sendStOf sSt₀ 0 curLen).dhs =
      (rOut₀.rk, rOut₀.cks) := by
  have hchk := List.all_eq_true.mp all_hr_steps_ok H (List.mem_range.mpr hH)
  unfold hrStepCheck at hchk
  rw [hcfg] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpt_ts⟩, hdhs_ts⟩,
    hnpk_lt⟩, hnsk_op⟩, hnpk_op⟩, hcc_ok⟩, hchains_ts⟩ := hchk
  set curLen := 55 + 14 * H
  set m := 1 + H
  set nsk := recvSkId m
  have hdhs_s : sSt.dhs = sSt₀.dhs := congrArg (·.dhs) swS.hdr
  have hdr_out : (recvStOf rSt sSt (clsReal (2 + H)) curLen).toDRState =
      (recvStOf rSt₀ sSt₀ 0 curLen).toDRState := by
    unfold recvStOf; rw [hdhs_s]; exact decSt0_toDRState swR.hdr
  have hpqm_sm : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts
      (pqMsgOf sSt (clsReal (2 + H)) curLen) :=
    (hpt_ts ▸ hs.pqMsg).safeMemo
  have hspqr_out : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts
      (recvStOf rSt sSt (clsReal (2 + H)) curLen).spqr :=
    memoOK_spqrRecvState_pack swR.spqr_sm hpqm_sm
  have hpqm_bs : gamma interp S g (pqMsgOf sSt (clsReal (2 + H)) curLen) =
      dagBytesReal (getSendRow (2 + H)).pq_id :=
    hpt_ts ▸ hs.pqMsg.gamma_eq
  have hspqr_bs_out : gamma interp S g (recvStOf rSt sSt (clsReal (2 + H)) curLen).spqr =
      spqrRecvStateHybrid (hrSpqrBytes H).2
        (dagBytesReal (getSendRow (2 + H)).pq_id) :=
    gamma_recvSt_hr_real interp g hSpqr hH swR.spqr_bs hpqm_bs
  have hpin_dhs : g.σ (curLen + 7) 32 = dagBytesReal nsk := hdhs_ts ▸ hp.recv_dhs m (by omega)
  have hnsk_lt : nsk < dagSize := by omega
  have t_nsk : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd (curLen + 7) 32) nsk :=
    termAtReal_rand_b hpin_dhs (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnsk_lt, hnsk_op⟩)
  have t_npk : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (dhPk (rnd (curLen + 7) 32)) (nsk + 1) :=
    termAtReal_dhPk_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnpk_lt, hnpk_op⟩) t_nsk
  have t_skS : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd mS.dhs_ts 32) mS.sk_id :=
    swS.hdhs_eq ▸ swS.t_dhs
  have t_pkS : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (dhPk (rnd mS.dhs_ts 32)) mS.pk_id :=
    swS.hdhs_eq ▸ swS.t_pk
  obtain ⟨_, _, t_rk2, t_cks2⟩ :=
    termAtReal_createChain_dhPk hc hReal hcc_ok swS.t_rk t_skS t_pkS t_nsk t_npk
  have hrk1_eq : (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).1 = sSt₀.rk :=
    congrArg Prod.fst hsync
  have hckr_eq : (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).2 = sSt₀.cks :=
    congrArg Prod.snd hsync
  have hsync_next : createChain (sendStOf sSt₀ 0 curLen).rk
      (dhPk (recvStOf rSt₀ sSt₀ 0 curLen).dhs) (sendStOf sSt₀ 0 curLen).dhs =
      ((recvStOf rSt₀ sSt₀ 0 curLen).rk, (recvStOf rSt₀ sSt₀ 0 curLen).cks) := by
    show createChain sSt₀.rk (dhPk (rnd (curLen + 7) 32)) sSt₀.dhs =
      (createChain (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).1
        (dhPk sSt₀.dhs) (rnd (curLen + 7) 32))
    rw [hrk1_eq, createChain_comm sSt₀.rk (rnd (curLen + 7) 32) sSt₀.dhs]
  refine ⟨?_, hsync_next⟩
  have hne_chains : ∀ y ∈ rSt₀.recv, y.ratchetKey ≠ dhPk sSt₀.dhs := by
    intro y hy
    obtain ⟨cm, hcm_mem, hcr⟩ := forall₂_mem_left swR.hchains hy
    rw [hcr.1, swS.hdhs_eq]
    exact dhPk_rnd_ne (Nat.ne_of_lt (hchains_ts cm hcm_mem))
  have hlen_chains : rSt₀.recv.length = mR.chains.length := swR.hchains.length_eq
  let rcInit : RecvChain :=
    { ratchetKey := dhPk sSt₀.dhs,
      chainKey := (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).2,
      index := 0, rIdx := rSt₀.rIdx + 2 }
  let rcUpd : RecvChain :=
    { ratchetKey := dhPk sSt₀.dhs,
      chainKey := (kdfCk (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).2).1,
      index := 1, rIdx := rSt₀.rIdx + 2 }
  have hrecv_list : (recvStOf rSt₀ sSt₀ 0 curLen).recv =
      (rSt₀.recv ++ [rcUpd]).drop ((rSt₀.recv.length + 1) - maxReceiverChains) := by
    unfold recvStOf decSt0 ratchetState
    dsimp only
    exact setRecvChain_drop_append_local (c := rcInit) (c' := rcUpd) hne_chains rfl
  have hck_new : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (kdfCk (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).2).1
      (getSendRow (2 + H)).nck_id := by
    rw [hckr_eq]
    have hcks_s : (sendStOf sSt (clsReal (2 + H)) curLen).cks = (kdfCk sSt₀.cks).1 :=
      congrArg (·.cks) (encSt_toDRState swS.hdr (c₁ := rnd (curLen + 1) (clsReal (2 + H)))
        (c₂ := rnd (curLen + 1) 0))
    exact hcks_s ▸ (hpt_ts ▸ hs.cks_next)
  have hcmNew : ChainRelReal interp S g pts rcUpd
      { ts := mS.dhs_ts, pk_id := mS.pk_id, ck_id := (getSendRow (2 + H)).nck_id,
        index := 1, rIdx := mR.rIdx + 2 } :=
    ⟨congrArg dhPk swS.hdhs_eq, rfl, congrArg (· + 2) swR.hrIdx, swS.t_pk, hck_new⟩
  refine ⟨swR.hpart, swR.hpart0, hdr_out, swR.hinit, swR.hpeer, rfl, ?_, ?_, ?_,
    hspqr_out, hspqr_bs_out, swR.t_myIk, swR.t_peerIk, ?_, t_nsk, t_npk, ?_, swR.t_sid, ?_⟩
  · show (if rSt₀.ns = 0 then 0 else rSt₀.ns - 1) = (if mR.ns = 0 then 0 else mR.ns - 1)
    rw [swR.hns]
  · show rSt₀.rIdx + 2 = mR.rIdx + 2; rw [swR.hrIdx]
  · show rnd (curLen + 7) 32 = rnd (recvDhsTs m) 32; rw [hdhs_ts]
  · show TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (createChain (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).1
        (dhPk sSt₀.dhs) (rnd (curLen + 7) 32)).1 (nsk + 4)
    rw [hrk1_eq, swS.hdhs_eq]; exact t_rk2
  · show TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (createChain (createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs).1
        (dhPk sSt₀.dhs) (rnd (curLen + 7) 32)).2 (nsk + 6)
    rw [hrk1_eq, swS.hdhs_eq]; exact t_cks2
  · rw [hrecv_list, hlen_chains]
    exact forall₂_drop_local _ (forall₂_append_one swR.hchains hcmNew)

@[expose] def StateTripleListReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes)
    (l l₀ : List (DY.PersistentLocalState.LocalState TRState))
    (ms : List StateMeta) (bs : List HwBytes) : Prop :=
  l.length = ms.length ∧ l₀.length = ms.length ∧ bs.length = ms.length ∧
  ∀ i, i < ms.length →
    StateWitnessReal interp S g pts
      (l.getD i ⟨"alice", stA0⟩) (l₀.getD i ⟨"alice", stA0⟩)
      (ms.getD i meta0) (bs.getD i [])

theorem stateTripleListReal_append {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {l₁ l₂ l₀₁ l₀₂ : List (DY.PersistentLocalState.LocalState TRState)}
    {ms₁ ms₂ : List StateMeta} {bs₁ bs₂ : List HwBytes}
    (h₁ : StateTripleListReal interp S g pts l₁ l₀₁ ms₁ bs₁)
    (h₂ : StateTripleListReal interp S g pts l₂ l₀₂ ms₂ bs₂) :
    StateTripleListReal interp S g pts (l₁ ++ l₂) (l₀₁ ++ l₀₂) (ms₁ ++ ms₂) (bs₁ ++ bs₂) := by
  obtain ⟨hl1, hl01, hb1, hw1⟩ := h₁
  obtain ⟨hl2, hl02, hb2, hw2⟩ := h₂
  refine ⟨by rw [List.length_append, List.length_append, hl1, hl2],
          by rw [List.length_append, List.length_append, hl01, hl02],
          by rw [List.length_append, List.length_append, hb1, hb2], fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i < ms₁.length
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hl1 ▸ hlt), List.getElem?_append_left (hl01 ▸ hlt),
      List.getElem?_append_left hlt, List.getElem?_append_left (hb1 ▸ hlt)]
    exact hw1 i hlt
  · have hge : ms₁.length ≤ i := by omega
    have hi2 : i - ms₁.length < ms₂.length := by omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (hl1 ▸ hge), List.getElem?_append_right (hl01 ▸ hge),
      List.getElem?_append_right hge, List.getElem?_append_right (hb1 ▸ hge), hl1, hl01, hb1]
    exact hw2 (i - ms₁.length) hi2

theorem walk_calls_0_to_2_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g)
    (hpt0 : randTerm (sendPtTs 0) 32 ∈ pts)
    (hpt1 : randTerm (sendPtTs 1) 32 ∈ pts) :
    StateWitnessReal interp S g pts ⟨"alice", stA0⟩ ⟨"alice", stA0⟩ meta0 stA0SpqrBytes ∧
    StateWitnessReal interp S g pts ⟨"alice", stA1c clsReal⟩ ⟨"alice", stA1c cls0⟩
      meta1 stA1SpqrBytes ∧
    StateWitnessReal interp S g pts ⟨"alice", stA2c clsReal⟩ ⟨"alice", stA2c cls0⟩
      meta2 stA2SpqrBytes ∧
    SendStepOutReal interp S g pts stA0 0 ∧
    SendStepOutReal interp S g pts (stA1c clsReal) 1 ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts seedB0 104 ∧
    List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts)
      ((allSalts13 clsReal).take 3) (honestSaltIds.take 3) := by
  have hs := handshake_termAt_real (pts := pts) hc hReal hp.base
  have hspqr0 : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts stA0.spqr :=
    safeMemoReal_spqrInit hs.pqr.safeMemo (safeMemoReal_lit_short (by decide))
  have hspqr0_bs : gamma interp S g stA0.spqr = stA0SpqrBytes :=
    gamma_spqrInit_a2b_real interp g hSpqr hs.pqr.gamma_eq
  have sw0 : StateWitnessReal interp S g pts ⟨"alice", stA0⟩ ⟨"alice", stA0⟩ meta0 stA0SpqrBytes :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hspqr0, hspqr0_bs,
     hs.ik0s, hs.ik1s, hs.stA0_rk, hs.t_dhsA, hs.pk4, hs.stA0_cks, hs.stA0_sid,
     List.Forall₂.cons ⟨rfl, rfl, rfl, hs.pk2, hs.ck_init⟩ List.Forall₂.nil⟩
  have out0 : SendStepOutReal interp S g pts stA0 0 :=
    send_step_at_real hReal hSpqr hp (by decide) hpt0 rfl sw0.spqr_sm sw0.spqr_bs
      ⟨fun _ => ⟨rfl, hs.pqr.gamma_eq⟩, fun h => absurd h (by decide)⟩
      sw0.t_pk sw0.t_myIk sw0.t_peerIk sw0.t_cks rfl rfl
  have sw1 : StateWitnessReal interp S g pts ⟨"alice", stA1c clsReal⟩ ⟨"alice", stA1c cls0⟩
      meta1 stA1SpqrBytes :=
    stateWitness_send_real sw0 out0 rfl
  have out1 : SendStepOutReal interp S g pts (stA1c clsReal) 1 :=
    send_step_at_real hReal hSpqr hp (by decide) hpt1 rfl sw1.spqr_sm sw1.spqr_bs
      ⟨fun h => absurd h (by decide), fun _ => not_initState_sendStOf _ _ _⟩
      (by rw [congrArg (·.dhs) sw1.hdr]; exact sw1.t_pk)
      (by rw [congrArg (·.myIk) sw1.hdr]; exact sw1.t_myIk)
      (by rw [congrArg (·.peerIk) sw1.hdr]; exact sw1.t_peerIk)
      (by rw [congrArg (·.cks) sw1.hdr]; exact sw1.t_cks)
      (congrArg (·.ns) sw1.hdr) (congrArg (·.pn) sw1.hdr)
  have sw2 : StateWitnessReal interp S g pts ⟨"alice", stA2c clsReal⟩ ⟨"alice", stA2c cls0⟩
      meta2 stA2SpqrBytes :=
    stateWitness_send_real sw1 out1 rfl
  have t_seedB0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts seedB0 104 :=
    seedB0_eq ▸ out0.seed
  have t_zero : TermAtReal dagSize dagOp dagBytesReal interp S g pts DY.Spqr.zeroKey 8 :=
    termAtReal_lit_b (id := 8) (by decide +kernel)
  have hsalts : List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts)
      ((allSalts13 clsReal).take 3) (honestSaltIds.take 3) :=
    List.Forall₂.cons t_zero
      (List.Forall₂.cons out0.pqKey (List.Forall₂.cons out1.pqKey List.Forall₂.nil))
  exact ⟨sw0, sw1, sw2, out0, out1, t_seedB0, hsalts⟩

theorem stateWitness_st3_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g)
    (sw2 : StateWitnessReal interp S g pts ⟨"alice", stA2c clsReal⟩ ⟨"alice", stA2c cls0⟩
      meta2 stA2SpqrBytes)
    (out1 : SendStepOutReal interp S g pts (stA1c clsReal) 1) :
    StateWitnessReal interp S g pts ⟨"bob", stB1c clsReal⟩ ⟨"bob", stB1c cls0⟩
      meta3 stB1SpqrBytes ∧
    createChain (stA2c cls0).rk (dhPk (stB1c cls0).dhs) (stA2c cls0).dhs =
      ((stB1c cls0).rk, (stB1c cls0).cks) := by
  have hs := handshake_termAt_real (pts := pts) hc hReal hp.base
  have t_nsk : TermAtReal dagSize dagOp dagBytesReal interp S g pts dhsB1 156 :=
    termAtReal_rand_b (hp.recv_dhs 0 (by decide)) (by decide +kernel)
  have t_npk : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk dhsB1) 157 :=
    termAtReal_dhPk_b hReal (by decide +kernel) t_nsk
  have hcc1 : createChain keys1.rk (dhPk dhsA) spkB = (stA0.rk, stA0.cks) :=
    createChain_comm keys1.rk dhsA spkB
  obtain ⟨_, _, t_rkB, t_cksB⟩ :=
    termAtReal_createChain_dhPk hc hReal (rk_id := 93) (s1 := 67) (pk1 := 69) (ts1 := 24)
      (s2 := 156) (pk2 := 157) (ts2 := 45)
      (dh_id := 158) (prk_id := 159) (rk2_id := 160) (c2_id := 161) (cks_id := 162)
      (by decide +kernel) hs.stA0_rk hs.t_dhsA hs.pk4 t_nsk t_npk
  have hrk_eq : (stB1c cls0).rk = (createChain stA0.rk (dhPk dhsA) dhsB1).1 := by
    show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 = _
    rw [hcc1]
  have hcks_eq : (stB1c cls0).cks = (createChain stA0.rk (dhPk dhsA) dhsB1).2 := by
    show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2 = _
    rw [hcc1]
  have hsid_eq : (stB1c cls0).sid = stA0.sid := by
    show DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsA)) keys1.rk = _
    rw [norm_dhPk dhsA]; rfl
  have hcB''_ck : cB''.chainKey = (stA2c cls0).cks := by
    show (kdfCk (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).1).1 = _; rw [hcc1]; rfl
  have hspqr_b1 : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts (stB1c clsReal).spqr :=
    memoOK_spqrRecvState_pack
      (safeMemoReal_spqrInit hs.pqr.safeMemo (safeMemoReal_lit_short (by decide))) out1.pqMsg.safeMemo
  have hspqr_b1_bs : gamma interp S g (stB1c clsReal).spqr = stB1SpqrBytes :=
    gamma_recvSt_bob3_real interp g hSpqr hs.pqr.gamma_eq out1.pqMsg.gamma_eq
  have hsync0 : createChain (stA2c cls0).rk (dhPk (stB1c cls0).dhs) (stA2c cls0).dhs =
      ((stB1c cls0).rk, (stB1c cls0).cks) := by
    rw [hrk_eq, hcks_eq]; exact createChain_comm stA0.rk dhsB1 dhsA
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hspqr_b1, hspqr_b1_bs,
    hs.ik1s, hs.ik0s, hrk_eq ▸ t_rkB, t_nsk, t_npk, hcks_eq ▸ t_cksB, hsid_eq ▸ hs.stA0_sid,
    List.Forall₂.cons ⟨rfl, rfl, rfl, hs.pk4, hcB''_ck ▸ sw2.t_cks⟩ List.Forall₂.nil⟩, hsync0⟩

theorem walk_hr_send_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {H : Nat}
    {me : Participant} {sSt sSt₀ : TRState} {mS mR : StateMeta}
    (hReal : RealPrimsMatch interp) (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g)
    (hH : H < 10)
    (hpt : randTerm (sendPtTs (2 + H)) 32 ∈ pts)
    (hcfg_s : ∃ peer rSt, hrConfig clsReal H = (me, peer, sSt, rSt))
    (hcfg_m : hrConfigMeta H = (mS, mR))
    (swS : StateWitnessReal interp S g pts ⟨me, sSt⟩ ⟨me, sSt₀⟩ mS (hrSpqrBytes H).1) :
    SendStepOutReal interp S g pts sSt (2 + H) ∧
    StateWitnessReal interp S g pts
      ⟨me, sendStOf sSt (clsReal (2 + H)) (55 + 14 * H)⟩
      ⟨me, sendStOf sSt₀ 0 (55 + 14 * H)⟩ (stepSendMeta mS (2 + H))
      (spqrSendStateHybrid (hrSpqrBytes H).1 (sendCoinsReal (2 + H))) := by
  have hchk := List.all_eq_true.mp all_hr_steps_ok H (List.mem_range.mpr hH)
  unfold hrStepCheck at hchk; rw [hcfg_m] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpk, hmy⟩, hpeer⟩, hcks⟩, hctr⟩, hprev⟩, _⟩, hpt_ts⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ :=
    hchk
  obtain ⟨peer, rSt, hrc⟩ := hcfg_s
  have hclean : cleanSendMsg clsReal (2 + H) = sendMsgOf sSt (clsReal (2 + H)) (sendPtTs (2 + H)) := by
    unfold cleanSendMsg
    have h0 : ¬ (2 + H = 0) := by omega
    have h1 : ¬ (2 + H = 1) := by omega
    have hsub : 2 + H - 2 = H := by omega
    simp only [h0, h1, ↓reduceIte, hsub, hrc, hpt_ts]
  have hsb_eq : sendSpqrStateBytes (2 + H) = (hrSpqrBytes H).1 := by
    unfold sendSpqrStateBytes
    simp only [show ¬ (2 + H = 0) by omega, show ¬ (2 + H = 1) by omega, ↓reduceIte,
      show 2 + H - 2 = H by omega]
  have hnot_init : sSt.spqr.view? DY.Spqr.InitState.SubF = none := by
    have hni := hrConfig_sSt_not_init clsReal H
    rw [hrc] at hni; exact hni
  have out := send_step_at_real hReal hSpqr hp (by omega) hpt hclean swS.spqr_sm
    (hsb_eq ▸ swS.spqr_bs) ⟨fun h => absurd h (by omega), fun _ => hnot_init⟩
    (by rw [congrArg (·.dhs) swS.hdr, hpk]; exact swS.t_pk)
    (by rw [congrArg (·.myIk) swS.hdr, hmy]; exact swS.t_myIk)
    (by rw [congrArg (·.peerIk) swS.hdr, hpeer]; exact swS.t_peerIk)
    (by rw [congrArg (·.cks) swS.hdr, hcks]; exact swS.t_cks)
    (by rw [congrArg (·.ns) swS.hdr, swS.hns, hctr])
    (by rw [congrArg (·.pn) swS.hdr, swS.hpn, hprev])
  have swNext := stateWitness_send_real swS out hpt_ts
  rw [hsb_eq] at swNext
  exact ⟨out, swNext⟩

@[expose] noncomputable def hrSpqrPairList (H : Nat) : List HwBytes :=
  let (sB, rB) := hrSpqrBytes H
  [spqrSendStateHybrid sB (sendCoinsReal (2 + H)),
   spqrRecvStateHybrid rB (dagBytesReal (getSendRow (2 + H)).pq_id)]

theorem walk_hr_prefix_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g) :
    ∀ H ≤ 10, (∀ j < 2 + H, randTerm (sendPtTs j) 32 ∈ pts) →
      let (me, peer, sSt, rSt) := hrConfig clsReal H
      let (_, _, sSt₀, rSt₀) := hrConfig cls0 H
      let (mS, mR) := hrConfigMeta H
      let (sB, rB) := hrSpqrBytes H
      StateTripleListReal interp S g pts
        (initStates4 clsReal ++ (List.range H).flatMap (hrStates clsReal))
        (initStates4 cls0 ++ (List.range H).flatMap (hrStates cls0))
        ([meta0, meta1, meta2, meta3] ++ (List.range H).flatMap hrMetas)
        ([stA0SpqrBytes, stA1SpqrBytes, stA2SpqrBytes, stB1SpqrBytes] ++
          (List.range H).flatMap hrSpqrPairList) ∧
      List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts)
        (prefixSaltsOf clsReal H) (honestSaltIds.take (3 + H)) ∧
      (∀ j < 2 + H, ∃ st,
        cleanSendMsg clsReal j = sendMsgOf st (clsReal j) (sendPtTs j) ∧
        pqKeyOf st (clsReal j) (sendPtTs j) ∈ prefixSaltsOf clsReal H ∧
        SendStepOutReal interp S g pts st j) ∧
      TermAtReal dagSize dagOp dagBytesReal interp S g pts seedB0 104 ∧
      StateWitnessReal interp S g pts ⟨me, sSt⟩ ⟨me, sSt₀⟩ mS sB ∧
      StateWitnessReal interp S g pts ⟨peer, rSt⟩ ⟨peer, rSt₀⟩ mR rB ∧
      createChain rSt₀.rk (dhPk sSt₀.dhs) rSt₀.dhs = (sSt₀.rk, sSt₀.cks)
  | 0, _, hpts => by
    obtain ⟨sw0, sw1, sw2, out0, out1, t_seed, hsalts3⟩ :=
      walk_calls_0_to_2_real hc hReal hSpqr hp (hpts 0 (by omega)) (hpts 1 (by omega))
    obtain ⟨sw3, hsync0⟩ := stateWitness_st3_real hc hReal hSpqr hp sw2 out1
    refine ⟨?_, hsalts3, ?_, t_seed, sw3, sw2, hsync0⟩
    · simp only [List.range_zero, List.flatMap_nil, List.append_nil]
      refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by dsimp at hi; omega) with rfl | rfl | rfl | rfl
      · exact sw0
      · exact sw1
      · exact sw2
      · exact sw3
    · intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨stA0, rfl, by simp [prefixSaltsOf, pqKey0, sendPtTs], out0⟩
      · exact ⟨stA1c clsReal, rfl, by simp [prefixSaltsOf, pqKey1, sendPtTs], out1⟩
  | H + 1, hle, hpts => by
    have ih := walk_hr_prefix_real hc hReal hSpqr hp H (by omega)
      (fun j hj => hpts j (by omega))
    rcases hrc : hrConfig clsReal H with ⟨me, peer, sSt, rSt⟩
    rcases hrc0 : hrConfig cls0 H with ⟨me0, peer0, sSt₀, rSt₀⟩
    rcases hm : hrConfigMeta H with ⟨mS, mR⟩
    rcases hsb : hrSpqrBytes H with ⟨sB, rB⟩
    rw [hrc, hrc0, hm, hsb] at ih; dsimp only at ih
    obtain ⟨hsts, hsalts, hsends, t_seed, swS, swR, hsync⟩ := ih
    have ⟨hm_eq, hp_eq, _, _⟩ := hrConfig_toDRState clsReal H
    rw [hrc, hrc0] at hm_eq hp_eq; dsimp only at hm_eq hp_eq; subst hm_eq hp_eq
    have swS' : StateWitnessReal interp S g pts ⟨me, sSt⟩ ⟨me, sSt₀⟩ mS (hrSpqrBytes H).1 := by
      rw [hsb]; exact swS
    have swR' : StateWitnessReal interp S g pts ⟨peer, rSt⟩ ⟨peer, rSt₀⟩ mR (hrSpqrBytes H).2 := by
      rw [hsb]; exact swR
    obtain ⟨outS, swSendOut⟩ := walk_hr_send_real hReal hSpqr hp (by omega)
      (hpts (2 + H) (by omega)) ⟨peer, rSt, hrc⟩ hm swS'
    have swS_norm : StateWitnessReal interp S g pts
        ⟨if mS.isBob then "bob" else "alice", sSt⟩
        ⟨if mS.isBob then "bob" else "alice", sSt₀⟩ mS (hrSpqrBytes H).1 :=
      swS'.hpart ▸ swS'
    obtain ⟨swRecvOut, hsync_next⟩ :=
      stateWitness_recv_real hc hReal hSpqr hp (by omega) hm swR' swS_norm hsync outS
    rw [hsb] at swSendOut swRecvOut; dsimp only at swSendOut swRecvOut
    have hchk := List.all_eq_true.mp all_hr_steps_ok H (List.mem_range.mpr (by omega))
    unfold hrStepCheck at hchk; rw [hm] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hsalt_id⟩, hpt_ts⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hchk
    have hps_succ : prefixSaltsOf clsReal (H + 1) =
        prefixSaltsOf clsReal H ++ [pqKeyOf sSt (clsReal (2 + H)) (55 + 14 * H)] := by
      unfold prefixSaltsOf
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
      simp only [hrc]
    simp only [hrConfig, hrConfigMeta, hrSpqrBytes, hrc, hrc0, hm, hsb]
    refine ⟨?_, ?_, ?_, t_seed, swRecvOut, swSendOut, hsync_next⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.flatMap_append, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
          ← List.append_assoc]
      refine stateTripleListReal_append hsts ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hrStates, hrMetas, hrSpqrPairList, hrc, hrc0, hm, hsb]
      refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
      rcases (show i = 0 ∨ i = 1 by dsimp at hi; omega) with rfl | rfl
      · exact swSendOut
      · exact swRecvOut
    · rw [hps_succ]
      have htake_succ : honestSaltIds.take (3 + (H + 1)) =
          honestSaltIds.take (3 + H) ++ [honestSaltIds.getD (3 + H) 0] := by
        rcases (show H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 ∨ H = 6 ∨ H = 7 ∨
            H = 8 ∨ H = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [htake_succ]
      exact forall₂_append_one hsalts (hsalt_id ▸ (hpt_ts ▸ outS.pqKey))
    · intro j hj
      by_cases hj_eq : j = 2 + H
      · subst hj_eq
        refine ⟨sSt, ?_, ?_, outS⟩
        · unfold cleanSendMsg
          have h0 : ¬ (2 + H = 0) := by omega
          have h1 : ¬ (2 + H = 1) := by omega
          have hsub : 2 + H - 2 = H := by omega
          simp only [h0, h1, ↓reduceIte, hsub, hrc, hpt_ts]
        · rw [hps_succ, hpt_ts]
          exact List.mem_append_right _ List.mem_cons_self
      · obtain ⟨st_j, hc_j, hm_j, out_j⟩ := hsends j (by omega)
        exact ⟨st_j, hc_j, hps_succ ▸ List.mem_append_left _ hm_j, out_j⟩

/-! ## 3. Clean Send Message `gamma` Equations & `WhisperPrefixBundleReal` -/

theorem cleanSendMsg_gamma_eq_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g) :
    gamma interp S g o1.ek = dagBytes 68 ∧
    gamma interp S g o1.ct = dagBytes 73 ∧
    ∀ j < 12, gamma interp S g (cleanSendMsg clsReal j) = dagBytes (sendWmacId j) := by
  let pts12 := (List.range 12).map (fun j => randTerm (sendPtTs j) 32)
  have hpts12 : ∀ j < 12, randTerm (sendPtTs j) 32 ∈ pts12 :=
    fun j hj => List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hh := handshake_termAt_real (pts := pts12) hc hReal hp.base
  obtain ⟨_, _, hsends10, _, _, _, _⟩ := walk_hr_prefix_real hc hReal hSpqr hp 10 (by omega) hpts12
  obtain ⟨hek_eq, hct_eq⟩ := dagBytesReal_ek_ct_eq
  refine ⟨hh.ek.gamma_eq.trans hek_eq, hh.ct.gamma_eq.trans hct_eq, fun j hj => ?_⟩
  obtain ⟨_, _, _, hout⟩ := hsends10 j hj
  exact hout.wmac.gamma_eq.trans (dagBytesReal_sendWmac_eq hj)

private theorem exists_idx_of_mem_local {α : Type} {x : α} {l : List α} (d : α) (hx : x ∈ l) :
    ∃ i < l.length, l.getD i d = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, hget⟩ := ih hrest
      exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩

theorem getD_take_of_lt_real {α : Type} :
    ∀ (k : Nat) (l : List α) (i : Nat) (d : α), i < k → (l.take k).getD i d = l.getD i d
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _ => rfl
  | _ + 1, _ :: _, 0, _, _ => rfl
  | k + 1, _ :: xs, i + 1, d, hi => getD_take_of_lt_real k xs i d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_mem_of_lt_local {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, i + 1, d, hi =>
    List.mem_cons_of_mem _ (getD_mem_of_lt_local xs i d (Nat.lt_of_succ_lt_succ hi))

theorem safeMemo2Real_of_stateTripleList {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {l l₀ : List (DY.PersistentLocalState.LocalState TRState)} {bs : List HwBytes} {k : Nat}
    (hk_le : k ≤ 24)
    (hsts : StateTripleListReal interp S g pts l l₀ (stateMetas.take k) bs) :
    ∀ ls ∈ l, SafeMemo2Real interp S g pts (DY.Comparse.serialize ls) := by
  obtain ⟨hl_len, _, _, hw⟩ := hsts
  have hsm_len : stateMetas.length = 24 := rfl
  have htk_len : (stateMetas.take k).length = k := by
    rw [List.length_take, hsm_len]; omega
  intro ls hls
  obtain ⟨i, hi_l, hget⟩ := exists_idx_of_mem_local ⟨"alice", stA0⟩ hls
  have hi_tk : i < (stateMetas.take k).length := hl_len ▸ hi_l
  have hi_k : i < k := htk_len ▸ hi_tk
  have hi_24 : i < 24 := Nat.lt_of_lt_of_le hi_k hk_le
  have sw := hw i hi_tk
  rw [hget, getD_take_of_lt_real k stateMetas i meta0 hi_k] at sw
  have hm_ok := List.all_eq_true.mp all_stateMetas_chains_ok
    (stateMetas.getD i meta0) (getD_mem_of_lt_local stateMetas i meta0 (hsm_len ▸ hi_24))
  exact sw.safeMemo2 hm_ok

private theorem forall₂_mem_salts_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {salts : List Bytes} {ids : List Nat}
    (h : List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts) salts ids) :
    ∀ salt ∈ salts, ∃ s_id ∈ ids,
      TermAtReal dagSize dagOp dagBytesReal interp S g pts salt s_id := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons _ s_id _ _ ht _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨s_id, List.mem_cons_self, ht⟩
    · obtain ⟨id', hid', ht'⟩ := ih x hrest
      exact ⟨id', List.mem_cons_of_mem _ hid', ht'⟩

private theorem forall₂_mem_salts_rev_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {salts : List Bytes} {ids : List Nat}
    (h : List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts) salts ids) :
    ∀ s_id ∈ ids, ∃ salt ∈ salts,
      TermAtReal dagSize dagOp dagBytesReal interp S g pts salt s_id := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons salt _ _ _ ht _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨salt, List.mem_cons_self, ht⟩
    · obtain ⟨s', hs', ht'⟩ := ih x hrest
      exact ⟨s', List.mem_cons_of_mem _ hs', ht'⟩

theorem safeMemo2Real_prefixTerms_of_parts {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry} {tr : ExecTrace}
    {l₀ : List (DY.PersistentLocalState.LocalState TRState)} {bs : List HwBytes}
    {nSends k : Nat}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hp : CleanGhostPinnedReal interp S g)
    (hvis_pts : plaintextTerms vis = (List.range nSends).map (fun j => randTerm (sendPtTs j) 32))
    (hvis_sends : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      t = o1.ek ∨ t = o1.ct ∨ ∃ j < nSends, t = cleanSendMsg clsReal j)
    (hnSends_le : nSends ≤ 12)
    (hk_le : k ≤ 24)
    (hsts : StateTripleListReal interp S g (plaintextTerms vis)
      (storedStates r0 tr) l₀ (stateMetas.take k) bs)
    (hsec_eq : storedSecrets tr = pqSecretsList)
    (hsends_sm : ∀ j < nSends,
      SafeMemoReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis)
        (cleanSendMsg clsReal j)) :
    ∀ t ∈ prefixTerms r0 tr vis, SafeMemo2Real interp S g (plaintextTerms vis) t := by
  set pts := plaintextTerms vis
  have hh := handshake_termAt_real (pts := pts) hc hReal hp.base
  intro t ht
  unfold prefixTerms principalTerms at ht
  simp only [List.mem_append] at ht
  rcases ht with ((hsend | hstate) | hsec) | hpt
  · rcases hvis_sends t hsend with rfl | rfl | ⟨j, hj, rfl⟩
    · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
    · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
    · exact safeMemoReal_toSafeMemo2Real (hsends_sm j hj)
  · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hstate
    exact safeMemo2Real_of_stateTripleList hk_le hsts ls hls
  · rw [hsec_eq] at hsec
    exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemo_real hh t hsec)
  · have hpt_map : t ∈ (List.range nSends).map (fun j => randTerm (sendPtTs j) 32) := by
      rw [← hvis_pts]; exact hpt
    obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hpt_map
    have hj : j < nSends := List.mem_range.mp hj_mem
    exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt
      (by rw [hp.send_pt j (by omega)]; exact sendPtBytes_len_lt8 (by omega)))

/-- Certified real-primitive prefix invariants at `.recv` call `k ∈ whisperOrReplayIndices` on
`(gClean r clsReal, visClean r clsReal k)`. -/
structure WhisperPrefixBundleReal (k : Nat) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (vis : List VisEntry) : Prop where
  hk_le : k ≤ 24
  hj_lt : (if k = 24 then 0 else (k - 5) / 2 + 2) < 12
  hstates : StateTripleListReal interp S g (plaintextTerms vis)
    (storedStates r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)))
    ((allStates24 cls0).take k)
    (stateMetas.take k)
    (allSpqrBytes24.take k)
  hsalts : ∀ salt ∈ honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k),
    ∃ s_id ∈ honestSaltIds.take (if k = 24 then 13 else (k - 5) / 2 + 4),
      TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) salt s_id
  hsalts_rev : ∀ s_id ∈ honestSaltIds.take (if k = 24 then 13 else (k - 5) / 2 + 4),
    ∃ salt ∈ honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k),
      TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) salt s_id
  hskip : skippedStoredEvents (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) = [bobSkipEntry]
  t_seedB0 : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) seedB0 104
  hPref : ∀ t ∈ prefixTerms r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) vis,
    SafeMemo2Real interp S g (plaintextTerms vis) t
  t_msg_sk : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis)
    (rnd (whisperMsgMeta k).1 32) (whisperMsgMeta k).2
  t_msg_pk : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis)
    (dhPk (rnd (whisperMsgMeta k).1 32))
    (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).pk_id
  sender : ∃ sSt : TRState,
    cleanRecvTerm r0 clsReal cleanSpqrIdxs k =
      sendMsgOf sSt (clsReal (if k = 24 then 0 else (k - 5) / 2 + 2))
        (sendPtTs (if k = 24 then 0 else (k - 5) / 2 + 2)) ∧
    pqKeyOf sSt (clsReal (if k = 24 then 0 else (k - 5) / 2 + 2))
        (sendPtTs (if k = 24 then 0 else (k - 5) / 2 + 2)) ∈
      honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k) ∧
    sSt.dhs = rnd (whisperMsgMeta k).1 32 ∧
    sSt.ns = 0 ∧
    SendStepOutReal interp S g (plaintextTerms vis) sSt
      (if k = 24 then 0 else (k - 5) / 2 + 2)

private theorem sendRows_ctr_zero_hr_local :
    (List.range 10).all (fun h => (getSendRow (2 + h)).ctr == 0) = true := by
  decide

theorem prefix_safe_at_whisper_real {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch S)
    (hk : k ∈ whisperOrReplayIndices)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    WhisperPrefixBundleReal k interp S (gClean r clsReal) (visClean r clsReal k) := by
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hSpqr : RealSpqrSemantics S := realSpqrSemantics_of_match hSpqrMatch
  have hp : CleanGhostPinnedReal interp S (gClean r clsReal) := gClean_pinned_real hfit hCompat
  obtain ⟨hst_sum, hsec_sum, hskip_sum, hsalts_sum, hrecv_sum⟩ :=
    summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk
  have hk_le24 : k ≤ 24 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  obtain ⟨hvis_pts0, hvis_sends0⟩ := visClean_pts_and_sends k hk_le24
  have hvis_eq := visClean_eq_r0_real hfit clsReal k
  set g := gClean r clsReal
  set vis := visClean r clsReal k
  set pts := plaintextTerms vis
  have hvis_pts : pts = (List.range (nSendsClean k)).map (fun j => randTerm (sendPtTs j) 32) := by
    change plaintextTerms vis = _
    rw [hvis_eq]; exact hvis_pts0
  have hvis_sends : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      t = o1.ek ∨ t = o1.ct ∨ ∃ j < nSendsClean k, t = cleanSendMsg clsReal j := by
    intro t ht
    rw [hvis_eq] at ht
    exact hvis_sends0 t ht
  by_cases hk24 : k = 24
  · subst hk24
    have hns24 : nSendsClean 24 = 12 := rfl
    rw [hns24] at hvis_pts hvis_sends
    have hpts12 : ∀ j < 12, randTerm (sendPtTs j) 32 ∈ pts := by
      intro j hj; rw [hvis_pts]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    simp only [↓reduceIte] at hst_sum hsalts_sum hrecv_sum
    obtain ⟨hsts10, hsalts10, hsends10, t_seed, _, _, _⟩ :=
      walk_hr_prefix_real (pts := pts) hc hReal hSpqr hp 10 (by omega) hpts12
    obtain ⟨_, _, _, out0, _, _, _⟩ :=
      walk_calls_0_to_2_real (pts := pts) hc hReal hSpqr hp (hpts12 0 (by decide))
        (hpts12 1 (by decide))
    have hh := handshake_termAt_real (pts := pts) hc hReal hp.base
    have hlen_st : ∀ c, (allStates24 c).length = 24 := fun _ => by
      unfold allStates24 hrStates
      have hr : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
      rw [hr]; rfl
    have hlen_sm : stateMetas.length = 24 := rfl
    have hlen_sb : allSpqrBytes24.length = 24 := by
      unfold allSpqrBytes24
      have hr : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
      rw [hr]; rfl
    have hsts24 : StateTripleListReal interp S g pts
        (storedStates r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs 24)))
        ((allStates24 cls0).take 24) (stateMetas.take 24) (allSpqrBytes24.take 24) := by
      rw [hst_sum, List.take_of_length_le (by rw [hlen_st]),
          List.take_of_length_le (by rw [hlen_st]),
          List.take_of_length_le (by rw [hlen_sm]),
          List.take_of_length_le (by rw [hlen_sb])]
      exact hsts10
    have hsalts24 : List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts)
        (honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 24)) (honestSaltIds.take 13) := by
      rw [hsalts_sum]
      have hlen_sa : (allSalts13 clsReal).length = 13 := rfl
      rw [List.take_of_length_le (by rw [hlen_sa])]
      exact hsalts10
    have hPref24 := safeMemo2Real_prefixTerms_of_parts (k := 24) hc hReal hp hvis_pts hvis_sends
      (by omega) (by omega) hsts24 hsec_sum
      (fun j hj => by obtain ⟨_, _, _, hout⟩ := hsends10 j hj; exact hout.wmac.safeMemo)
    have hsalt0_mem : pqKeyOf stA0 (clsReal 0) (sendPtTs 0) ∈
        honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 24) := by
      rw [hsalts_sum]
      have hlen_sa : (allSalts13 clsReal).length = 13 := rfl
      rw [List.take_of_length_le (by rw [hlen_sa])]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨by omega, by decide, hsts24, forall₂_mem_salts_real hsalts24,
      forall₂_mem_salts_rev_real hsalts24, hskip_sum, t_seed,
      hPref24, hh.t_dhsA, hh.pk4, ⟨stA0, ?_, hsalt0_mem, rfl, rfl, out0⟩⟩
    simp only [↓reduceIte, hrecv_sum]; rfl
  · have hodd : ∃ h, h < 10 ∧ k = 5 + 2 * h := by
      simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
      · exact ⟨7, by omega, rfl⟩
      · exact ⟨8, by omega, rfl⟩
      · exact ⟨9, by omega, rfl⟩
      · exact absurd rfl hk24
    obtain ⟨h, hh_lt, rfl⟩ := hodd
    have hne24 : ¬ (5 + 2 * h = 24) := by omega
    have hdiv : (5 + 2 * h - 5) / 2 = h := by omega
    have hj_eq : (if 5 + 2 * h = 24 then 0 else (5 + 2 * h - 5) / 2 + 2) = 2 + h := by
      simp only [hne24, ↓reduceIte, hdiv]; omega
    have hns_eq : (if 5 + 2 * h = 24 then 13 else (5 + 2 * h - 5) / 2 + 4) = 4 + h := by
      simp only [hne24, ↓reduceIte, hdiv]; omega
    have hns_clean : nSendsClean (5 + 2 * h) = 3 + h := by
      unfold nSendsClean
      simp only [show ¬ (5 + 2 * h ≤ 1) by omega, show ¬ (5 + 2 * h = 2) by omega, ↓reduceIte]
      omega
    rw [hns_clean] at hvis_pts hvis_sends
    have hpts_odd : ∀ j < 3 + h, randTerm (sendPtTs j) 32 ∈ pts := by
      intro j hj; rw [hvis_pts]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    simp only [hne24, ↓reduceIte, hdiv] at hst_sum hsalts_sum hrecv_sum
    have hwalk := walk_hr_prefix_real (pts := pts) hc hReal hSpqr hp h (by omega)
      (fun j hj => hpts_odd j (by omega))
    rcases hrc : hrConfig clsReal h with ⟨me, peer, sSt, rSt⟩
    rcases hrc0 : hrConfig cls0 h with ⟨me0, peer0, sSt₀, rSt₀⟩
    rcases hm : hrConfigMeta h with ⟨mS, mR⟩
    rcases hsb : hrSpqrBytes h with ⟨sB, rB⟩
    rw [hrc, hrc0, hm, hsb] at hwalk; dsimp only at hwalk
    obtain ⟨hsts_prev, hsalts_prev, hsends_prev, t_seed, swS, _, _⟩ := hwalk
    have ⟨hm_eq, _, _, _⟩ := hrConfig_toDRState clsReal h
    rw [hrc, hrc0] at hm_eq; dsimp only at hm_eq; subst hm_eq
    have swS' : StateWitnessReal interp S g pts ⟨me, sSt⟩ ⟨me, sSt₀⟩ mS (hrSpqrBytes h).1 := by
      rw [hsb]; exact swS
    obtain ⟨outS, swSendOut⟩ := walk_hr_send_real hReal hSpqr hp hh_lt
      (hpts_odd (2 + h) (by omega)) ⟨peer, rSt, hrc⟩ hm swS'
    rw [hsb] at swSendOut; dsimp only at swSendOut
    have hchk := List.all_eq_true.mp all_hr_steps_ok h (List.mem_range.mpr hh_lt)
    unfold hrStepCheck at hchk; rw [hm] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpk_id, _⟩, _⟩, _⟩, hctr⟩, _⟩, hsalt_id⟩, hpt_ts⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ :=
      hchk
    have hsts_odd : StateTripleListReal interp S g pts
        (storedStates r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))))
        ((allStates24 cls0).take (5 + 2 * h))
        (stateMetas.take (5 + 2 * h))
        (allSpqrBytes24.take (5 + 2 * h)) := by
      rw [hst_sum]
      have h1 : (allStates24 clsReal).take (5 + 2 * h) =
          (initStates4 clsReal ++ (List.range h).flatMap (hrStates clsReal)) ++
            [⟨me, sendStOf sSt (clsReal (2 + h)) (55 + 14 * h)⟩] := by
        unfold allStates24 initStates4 hrStates
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
            h = 8 ∨ h = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.take, hrc]
      have h2 : (allStates24 cls0).take (5 + 2 * h) =
          (initStates4 cls0 ++ (List.range h).flatMap (hrStates cls0)) ++
            [⟨me, sendStOf sSt₀ 0 (55 + 14 * h)⟩] := by
        unfold allStates24 initStates4 hrStates
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
            h = 8 ∨ h = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.take, hrc0]
      have h3 : stateMetas.take (5 + 2 * h) =
          ([meta0, meta1, meta2, meta3] ++ (List.range h).flatMap hrMetas) ++
            [stepSendMeta mS (2 + h)] := by
        unfold stateMetas hrMetas
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
            h = 8 ∨ h = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.take, hm]
      have h4 : allSpqrBytes24.take (5 + 2 * h) =
          ([stA0SpqrBytes, stA1SpqrBytes, stA2SpqrBytes, stB1SpqrBytes] ++
            (List.range h).flatMap hrSpqrPairList) ++
            [spqrSendStateHybrid sB (sendCoinsReal (2 + h))] := by
        unfold allSpqrBytes24 hrSpqrPairList
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
            h = 8 ∨ h = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil,
            List.cons_append, List.nil_append, List.append_nil, List.take, hsb]
      rw [h1, h2, h3, h4]
      refine stateTripleListReal_append hsts_prev ⟨rfl, rfl, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by dsimp at hi; omega
      subst hi0; exact swSendOut
    have hsalts_list_eq : honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)) =
        prefixSaltsOf clsReal h ++ [pqKeyOf sSt (clsReal (2 + h)) (55 + 14 * h)] := by
      rw [hsalts_sum]
      unfold allSalts13 prefixSaltsOf
      rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
          h = 8 ∨ h = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.take, hrc]
    have hsalts_odd : List.Forall₂ (TermAtReal dagSize dagOp dagBytesReal interp S g pts)
        (honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)))
        (honestSaltIds.take (4 + h)) := by
      rw [hsalts_list_eq]
      have htake_ids : honestSaltIds.take (4 + h) =
          honestSaltIds.take (3 + h) ++ [honestSaltIds.getD (3 + h) 0] := by
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
            h = 8 ∨ h = 9 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [htake_ids]
      exact forall₂_append_one hsalts_prev (hsalt_id ▸ (hpt_ts ▸ outS.pqKey))
    have hsends_sm : ∀ j < 3 + h,
        SafeMemoReal dagSize dagOp dagBytesReal interp S g pts (cleanSendMsg clsReal j) := by
      intro j hj
      by_cases hj_last : j = 2 + h
      · subst hj_last; exact outS.wmac.safeMemo
      · obtain ⟨_, _, _, hout⟩ := hsends_prev j (by omega)
        exact hout.wmac.safeMemo
    have hPref_odd := safeMemo2Real_prefixTerms_of_parts (k := 5 + 2 * h) hc hReal hp
      hvis_pts hvis_sends (by omega) (by omega) hsts_odd hsec_sum hsends_sm
    have hwmeta : whisperMsgMeta (5 + 2 * h) = (mS.dhs_ts, mS.sk_id) := by
      unfold whisperMsgMeta; simp only [hne24, ↓reduceIte, hdiv, hm]
    have hclean_sSt : cleanSendMsg clsReal (h + 2) =
        sendMsgOf sSt (clsReal (2 + h)) (sendPtTs (2 + h)) := by
      have hcomm : h + 2 = 2 + h := by omega
      rw [hcomm]; unfold cleanSendMsg
      have h0 : ¬ (2 + h = 0) := by omega
      have h1 : ¬ (2 + h = 1) := by omega
      have hsub : 2 + h - 2 = h := by omega
      simp only [h0, h1, ↓reduceIte, hsub, hrc, hpt_ts]
    have hctr0 : (getSendRow (2 + h)).ctr = 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp sendRows_ctr_zero_hr_local h (List.mem_range.mpr hh_lt))
    refine ⟨by omega, by rw [hj_eq]; omega, hsts_odd, ?_, ?_, hskip_sum, t_seed, hPref_odd,
      ?_, ?_, ⟨sSt, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hns_eq]; exact forall₂_mem_salts_real hsalts_odd
    · rw [hns_eq]; exact forall₂_mem_salts_rev_real hsalts_odd
    · rw [hwmeta]; exact swS.hdhs_eq ▸ swS.t_dhs
    · rw [hwmeta, hj_eq, hpk_id]; exact swS.hdhs_eq ▸ swS.t_pk
    · rw [hj_eq, hrecv_sum, hclean_sSt]
    · rw [hj_eq, hsalts_list_eq, hpt_ts]
      exact List.mem_append_right _ List.mem_cons_self
    · rw [hwmeta]; exact (congrArg (·.dhs) swS.hdr).trans swS.hdhs_eq
    · rw [congrArg (·.ns) swS.hdr, swS.hns, ← hctr, hctr0]
    · rw [hj_eq]; exact outS

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
