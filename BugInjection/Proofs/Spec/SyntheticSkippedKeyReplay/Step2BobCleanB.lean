/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanA

/-!
# Clean 4-Call & 5-Call Explanations, `RecvCollisionOn` Refutation, and `ReadCollisionCli` Discharge
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

noncomputable section Step2Part2D

open Symbolic.Swarm.COMPOSED
open DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
open ByteSpecs (hmacWith sha256With)
open _root_.Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey

theorem stepView_s3Clean_eq (cl1 cl2 : Nat) :
    stepView s3Clean (tr3Clean cl1 cl2) (runWrapped ev3) =
      [{ kind := .recv, terms := [oClean.ek, oClean.ct, m2Clean cl1 cl2],
         layout := .preKeyRecv, anchor := none },
       rngEntry dhsBClean,
       { kind := .accept, terms := [randTerm 38 32], layout := .single, anchor := some 47 }] := by
  unfold stepView
  simp only [(s3Clean_runs cl1 cl2).1, ↓reduceIte, (s3Clean_runs cl1 cl2).2]
  dsimp only [s3Clean]
  rw [exposures_tr3_tr4_eq, List.append_nil]
  unfold bobVis bobOpkPk
  dsimp only [Option.bind, Option.toList]
  rw [List.append_nil]
  have hrec : received (tr3Clean cl1 cl2) [25, 26, 44] = [oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
    have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
        {st : DY.Libsignal.TripleRatchet.TRState} {pqSalt : DY.Bytes}
        {i : Nat} {e : DY.Network.ExecEntryT},
        (tr.at? i : Option DY.Network.ExecEntryT) = some e →
        ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
      intro tr me stIdx cl st pqSalt i e h
      unfold localEncTr
      exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
          (at?_append_of_some_loc h))))))
    have hat25_1 : (tr1Clean.at? 25 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ek) := by
      unfold tr1Clean localAliceStartTr
      refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc (at?_append_of_some_loc ?_))))
      exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
    have hat26_1 : (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ct) := by
      unfold tr1Clean localAliceStartTr
      refine at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
        (at?_append_of_some_loc ?_)))
      exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
    have hat25 : (tr3Clean cl1 cl2).getMessageSentAt 25 = some oClean.ek := by
      rw [DY.Trace.getMessageSentAt_eq_1]
      unfold tr3Clean tr2Clean
      rw [liftEnc (liftEnc hat25_1)]
    have hat26 : (tr3Clean cl1 cl2).getMessageSentAt 26 = some oClean.ct := by
      rw [DY.Trace.getMessageSentAt_eq_1]
      unfold tr3Clean tr2Clean
      rw [liftEnc (liftEnc hat26_1)]
    have hat44 : (tr3Clean cl1 cl2).getMessageSentAt 44 = some (m2Clean cl1 cl2) := by
      rw [DY.Trace.getMessageSentAt_eq_1]
      have h44 : 44 = (tr2Clean cl1).length + 6 := by rw [tr2Clean_len]
      rw [h44]; unfold tr3Clean m2Clean coins2Clean
      have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
      have h38 : 38 = (tr2Clean cl1).length := (tr2Clean_len cl1).symm
      rw [h39, h38]; unfold localEncTr
      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]), proj_inj_netE]
    simp [received, hat25, hat26, hat44]
  have hrnd : newRandoms (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = [(dhsBClean, 32)] := by
    have hself : newRandoms (tr3Clean cl1 cl2) (tr3Clean cl1 cl2) = [] := by
      unfold newRandoms newIndices; simp
    have hle3 : (tr3Clean cl1 cl2).length ≤ (tr3Clean cl1 cl2).length := Nat.le_refl _
    unfold tr4Clean; dsimp only
    repeat rw [newRandoms_append_loc (tr3Clean cl1 cl2) _ _
      (by simp (config := { failIfUnchanged := false }) only [length_append_entry]; omega)]
    rw [hself, tr3Clean_len]
    rfl
  have hpt : receivedPlaintext (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = some (randTerm 38 32) := by
    have hself : receivedPlaintext (tr3Clean cl1 cl2) (tr3Clean cl1 cl2) = none := by
      unfold receivedPlaintext newIndices; simp
    have hle3 : (tr3Clean cl1 cl2).length ≤ (tr3Clean cl1 cl2).length := Nat.le_refl _
    unfold tr4Clean; dsimp only
    repeat rw [receivedPlaintext_append_loc (tr3Clean cl1 cl2) _ _
      (by simp (config := { failIfUnchanged := false }) only [length_append_entry]; omega)]
    rw [hself]
    rfl
  have hevIdx : eventIdx isBobDone (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = some 47 := by
    have hself : eventIdx isBobDone (tr3Clean cl1 cl2) (tr3Clean cl1 cl2) = none := by
      unfold eventIdx newIndices; simp
    unfold tr4Clean; dsimp only
    repeat (first
      | rw [eventIdx_isBobDone_append_other (tr3Clean cl1 cl2) _ _
            (by simp (config := { failIfUnchanged := false }) only [length_append_entry]; omega) rfl]
      | rw [eventIdx_isBobDone_append_bobDone (tr3Clean cl1 cl2) _ _ _ _ _ _ _ _ _ _ _
            (by simp only [length_append_entry]; omega)])
    rw [hself]
    simp only [Option.or, length_append_entry, tr3Clean_len]
  rw [hrec, hrnd, hpt, hevIdx]
  rfl

theorem stepView_s4Clean_eq (cl1 cl2 : Nat) :
    stepView s4Clean (tr4Clean cl1 cl2) (runWrapped ev4) =
      [{ kind := .recv, terms := [m1Clean cl1],
         layout := .preKeyInner (sessionBaseKeys (tr4Clean cl1 cl2) 54), anchor := none },
       { kind := .accept, terms := [randTerm 31 32], layout := .single, anchor := none }] := by
  unfold stepView
  simp only [(s4Clean_runs cl1 cl2).1, ↓reduceIte, (s4Clean_runs cl1 cl2).2]
  dsimp only [s4Clean]
  rw [exposures_tr4_tr5_eq, List.append_nil]
  unfold decVis
  have hw4 : runWrapped ev4 = true := runWrapped_ev4
  have hm37 : (tr4Clean cl1 cl2).getMessageSentAt 37 = some (m1Clean cl1) := by
    rw [DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]
  have hrnd : newRandoms (tr4Clean cl1 cl2) (tr5Clean cl1 cl2) = [] := by
    have hself : newRandoms (tr4Clean cl1 cl2) (tr4Clean cl1 cl2) = [] := by
      unfold newRandoms newIndices; simp
    have hle4 : (tr4Clean cl1 cl2).length ≤ (tr4Clean cl1 cl2).length := Nat.le_refl _
    unfold tr5Clean; dsimp only
    repeat rw [newRandoms_append_loc (tr4Clean cl1 cl2) _ _
      (by simp (config := { failIfUnchanged := false }) only [length_append_entry]; omega)]
    rw [hself]
    rfl
  have hpt : receivedPlaintext (tr4Clean cl1 cl2) (tr5Clean cl1 cl2) = some (randTerm 31 32) := by
    have hself : receivedPlaintext (tr4Clean cl1 cl2) (tr4Clean cl1 cl2) = none := by
      unfold receivedPlaintext newIndices; simp
    have hle4 : (tr4Clean cl1 cl2).length ≤ (tr4Clean cl1 cl2).length := Nat.le_refl _
    unfold tr5Clean; dsimp only
    repeat rw [receivedPlaintext_append_loc (tr4Clean cl1 cl2) _ _
      (by simp (config := { failIfUnchanged := false }) only [length_append_entry]; omega)]
    rw [hself]
    rfl
  rw [hw4, hm37, hrnd, hpt]
  rfl

theorem getEventAt_bobDone47_tr4Clean (cl1 cl2 : Nat) :
    (tr4Clean cl1 cl2).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 47 =
      some (.BobDone "bob" "alice"
        (DY.DiffieHellman.dhPk ikBSkClean) ikAPkClean
        (DY.DiffieHellman.dhPk spkBSkClean) (DY.PQKem.kemPk pqskBClean)
        none oClean.ek oClean.ct oClean.keys) := by
  rw [DY.Trace.getEventAt_eq_1]
  unfold tr4Clean; dsimp only
  repeat rw [at?_append_other_eq _ _ rfl]
  rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry, tr3Clean_len]),
      proj_inj_pqEvE, bobOut_eq]

theorem oClean_ek_mem_bobDoneBaseKeys_tr4Clean (cl1 cl2 : Nat) :
    oClean.ek ∈ bobDoneBaseKeys (tr4Clean cl1 cl2) := by
  unfold bobDoneBaseKeys
  rw [List.mem_filterMap]
  refine ⟨47, List.mem_range.mpr (by rw [tr4Clean_len]; decide), ?_⟩
  rw [getEventAt_bobDone47_tr4Clean]

theorem oClean_ek_mem_sessionBaseKeys_tr4Clean (cl1 cl2 : Nat) :
    oClean.ek ∈ sessionBaseKeys (tr4Clean cl1 cl2) 54 := by
  unfold sessionBaseKeys
  have hat54 : ((tr4Clean cl1 cl2).at? 54 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "bob" (stB3Clean cl1 cl2)) := by
    unfold tr4Clean; dsimp only
    rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry, tr3Clean_len]), proj_inj_trStE]
  rw [getLocalStateAt_trStE hat54]
  dsimp only
  rw [List.mem_filterMap]
  refine ⟨.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikBSkClean) ikAPkClean
    (DY.DiffieHellman.dhPk spkBSkClean) (DY.PQKem.kemPk pqskBClean)
    none oClean.ek oClean.ct oClean.keys, ?_, rfl⟩
  unfold sessionHandshakeEvents
  rw [List.mem_filterMap]
  refine ⟨50, List.mem_range.mpr (by rw [tr4Clean_len]; decide), ?_⟩
  have hce50 : (tr4Clean cl1 cl2).getEventAt DY.Libsignal.Composed.ComposedEvent 50 =
      some (.HandshakeSession ((stB3Clean cl1 cl2).sessionInfo "bob") 47) := by
    rw [DY.Trace.getEventAt_eq_1]
    unfold tr4Clean; dsimp only
    repeat rw [at?_append_other_eq _ _ rfl]
    rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry, tr3Clean_len]), proj_inj_cEvE]
  rw [hce50]; simp only [↓reduceIte, getEventAt_bobDone47_tr4Clean]

theorem plaintextTerms_vis4Clean (cl1 cl2 : Nat) :
    plaintextTerms (vis4Clean cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis4Clean
  rw [List.filter_append, stepView_s3Clean_eq]
  have hf3 : ([⟨.recv, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeyRecv, none⟩,
      rngEntry dhsBClean,
      ⟨.accept, [randTerm 38 32], .single, some 47⟩] : List VisEntry).filter
      (·.kind == .pt) = [] := rfl
  rw [hf3, List.append_nil]
  exact plaintextTerms_vis3Clean cl1 cl2

theorem plaintextTerms_vis5Clean (cl1 cl2 : Nat) :
    plaintextTerms (vis5Clean cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis5Clean
  rw [List.filter_append, stepView_s4Clean_eq]
  have hf4 : ([⟨.recv, [m1Clean cl1], .preKeyInner (sessionBaseKeys (tr4Clean cl1 cl2) 54), none⟩,
      ⟨.accept, [randTerm 31 32], .single, none⟩] : List VisEntry).filter
      (·.kind == .pt) = [] := rfl
  rw [hf4, List.append_nil]
  exact plaintextTerms_vis4Clean cl1 cl2

theorem sendTerms_vis4Clean (cl1 cl2 : Nat) :
    ((vis4Clean cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis4Clean
  rw [List.filter_append, stepView_s3Clean_eq]
  have hf3 : ([⟨.recv, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeyRecv, none⟩,
      rngEntry dhsBClean,
      ⟨.accept, [randTerm 38 32], .single, some 47⟩] : List VisEntry).filter
      (·.kind == .send) = [] := rfl
  rw [hf3, List.append_nil]
  exact sendTerms_vis3Clean cl1 cl2

theorem sendTerms_vis5Clean (cl1 cl2 : Nat) :
    ((vis5Clean cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis5Clean
  rw [List.filter_append, stepView_s4Clean_eq]
  have hf4 : ([⟨.recv, [m1Clean cl1], .preKeyInner (sessionBaseKeys (tr4Clean cl1 cl2) 54), none⟩,
      ⟨.accept, [randTerm 31 32], .single, none⟩] : List VisEntry).filter
      (·.kind == .send) = [] := rfl
  rw [hf4, List.append_nil]
  exact sendTerms_vis4Clean cl1 cl2

theorem ghostWF_gClean_vis4Clean (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis4Clean cl1 cl2) := by
  have hg3 := ghostWF_gClean_vis3Clean g hcl1 hcl2
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis4Clean at hv
    rcases List.mem_append.mp hv with hv3 | hv_s3
    · exact hg3.1 v hv3 hkind ts n hne hmem
    · rw [stepView_s3Clean_eq] at hv_s3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s3
      rcases hv_s3 with rfl | rfl | rfl
      · cases hkind
      · simp only [rngEntry, dhsBClean, List.mem_singleton] at hmem
        obtain ⟨rfl, rfl⟩ := randTerm_inj_loc hmem
        change (dagBytes 127).length = 32; decide +kernel
      · cases hkind
  · intro v hv hkind
    unfold vis4Clean at hv
    rcases List.mem_append.mp hv with hv3 | hv_s3
    · exact hg3.2.2 v hv3 hkind
    · rw [stepView_s3Clean_eq] at hv_s3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s3
      rcases hv_s3 with rfl | rfl | rfl <;> cases hkind

theorem ghostWF_gClean_vis5Clean (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis5Clean cl1 cl2) := by
  have hg4 := ghostWF_gClean_vis4Clean g hcl1 hcl2
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis5Clean at hv
    rcases List.mem_append.mp hv with hv4 | hv_s4
    · exact hg4.1 v hv4 hkind ts n hne hmem
    · rw [stepView_s4Clean_eq] at hv_s4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s4
      rcases hv_s4 with rfl | rfl <;> cases hkind
  · intro v hv hkind
    unfold vis5Clean at hv
    rcases List.mem_append.mp hv with hv4 | hv_s4
    · exact hg4.2.2 v hv4 hkind
    · rw [stepView_s4Clean_eq] at hv_s4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s4
      rcases hv_s4 with rfl | rfl <;> cases hkind

theorem matchesEventsAt_snoc_run1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {evs : List CliEvent} {ev : RunEvent}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {ss : List Step} {s : Step} {vis v : List VisEntry}
    (hM : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hRun : ∀ ids, RunMatches interp r S g (runSteps ss tr) s ev v ids) :
    MatchesEventsAt interp r S g initIds tr (ss ++ [s]) (evs ++ [.run ev]) (vis ++ v) := by
  induction hM with
  | nil hinv =>
    simp only [List.nil_append]
    rw [show v = v ++ [] from (List.append_nil v).symm]
    exact MatchesEventsAt.run1 hinv (hRun _) (MatchesEventsAt.nil (fun _ h => nomatch h))
  | @run1 initIds tr pre s₀ ss₀ ev₀ evs₀ v₀ vis₀ hinv hrun₀ _ ih =>
    have hassoc_ss : (pre ++ s₀ :: ss₀) ++ [s] = pre ++ s₀ :: (ss₀ ++ [s]) := by simp [List.append_assoc]
    have hassoc_vis : (v₀ ++ vis₀) ++ v = v₀ ++ (vis₀ ++ v) := by simp [List.append_assoc]
    rw [hassoc_ss, List.cons_append, hassoc_vis]
    refine MatchesEventsAt.run1 hinv hrun₀ (ih fun ids => ?_)
    have hrs : runSteps (pre ++ s₀ :: ss₀) tr = runSteps ss₀ (s₀.next (runSteps pre tr)) := by
      rw [runSteps_append_local]; rfl
    rw [← hrs]; exact hRun ids
  | @run0 initIds tr pre ss₀ ev₀ evs₀ vis₀ hinv hrej₀ _ ih =>
    have hassoc_ss : (pre ++ ss₀) ++ [s] = pre ++ (ss₀ ++ [s]) := by simp [List.append_assoc]
    rw [hassoc_ss, List.cons_append]
    refine MatchesEventsAt.run0 hinv hrej₀ (ih fun ids => ?_)
    have hrs : runSteps (pre ++ ss₀) tr = runSteps ss₀ (runSteps pre tr) :=
      runSteps_append_local pre ss₀ tr
    rw [← hrs]; exact hRun ids
  | @env initIds tr pre s₀ ss₀ e₀ evs₀ v₀ vis₀ hinv henv₀ _ ih =>
    have hassoc_ss : (pre ++ s₀ :: ss₀) ++ [s] = pre ++ s₀ :: (ss₀ ++ [s]) := by simp [List.append_assoc]
    have hassoc_vis : (v₀ ++ vis₀) ++ v = v₀ ++ (vis₀ ++ v) := by simp [List.append_assoc]
    rw [hassoc_ss, List.cons_append, hassoc_vis]
    refine MatchesEventsAt.env hinv henv₀ (ih fun ids => ?_)
    have hrs : runSteps (pre ++ s₀ :: ss₀) tr = runSteps ss₀ (s₀.next (runSteps pre tr)) := by
      rw [runSteps_append_local]; rfl
    rw [← hrs]; exact hRun ids

theorem bobDoneBaseKeys_tr3Clean_nil (cl1 cl2 : Nat) :
    bobDoneBaseKeys (tr3Clean cl1 cl2) = [] := by
  refine bobDoneBaseKeys_nil_of_noBobBefore3 ?_
  have h0 : NoBobBefore3 (setupTrace r0) := noBobBefore3_setupTrace r0
  have h1 : NoBobBefore3 tr1Clean := by
    rw [← s0Clean_runs.2]
    dsimp only [s0Clean, Step.next, Step.toInput]
    rw [stepIn_next DY.Libsignal.Composed.aliceStart.reachability
      ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
      (setupTrace r0)]
    exact preserves_aliceStart 4 6 ⟨14, 15, 20, 21, none⟩ (setupTrace r0) h0
  have h2 : NoBobBefore3 (tr2Clean cl1) := by
    rw [← (s1Clean_runs cl1).2]
    dsimp only [s1Clean, Step.next, Step.toInput]
    rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      ("alice", 30, cl1, 33) tr1Clean]
    exact preserves_messageEncrypt_alice 30 cl1 33 tr1Clean h1
  rw [← (s2Clean_runs cl1 cl2).2]
  dsimp only [s2Clean, Step.next, Step.toInput]
  rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 36, cl2, 40) (tr2Clean cl1)]
  exact preserves_messageEncrypt_alice 36 cl2 40 (tr2Clean cl1) h2

theorem partyStep_matchesEventsAt_run1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {s : Step} {ss : List Step} {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hs : s.cls = .party)
    (hnr : ¬ RunRejected ev)
    (hM : MatchesEventsAt interp r S g initIds tr (s :: ss) (.run ev :: evs) vis) :
    ∃ vis', vis = stepView s tr (runWrapped ev) ++ vis' ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next tr) ss evs vis' := by
  generalize hss_eq : (s :: ss : List Step) = ss_all at hM
  generalize hevs_eq : (CliEvent.run ev :: evs : List CliEvent) = evs_all at hM
  cases hM with
  | nil _ => cases hevs_eq
  | @run1 _ _ pre s₀ ss₀ ev₀ evs₀ v₀ vis₀ hinv hrun htail =>
    simp only [List.cons.injEq, CliEvent.run.injEq] at hevs_eq
    rcases hevs_eq with ⟨rfl, rfl⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hss_eq
      rcases hss_eq with ⟨rfl, rfl⟩
      dsimp only [runSteps] at hrun htail
      exact ⟨vis₀, by rw [hrun.2.2.2.2.2.2.1], htail⟩
    | cons x _ =>
      simp only [List.cons_append, List.cons.injEq] at hss_eq
      have hx := hinv x List.mem_cons_self
      rw [← hss_eq.1, hs] at hx; cases hx
  | run0 _ hrej _ =>
    simp only [List.cons.injEq, CliEvent.run.injEq] at hevs_eq
    rcases hevs_eq with ⟨rfl, _⟩
    exact False.elim (hnr hrej)
  | env _ _ _ => cases hevs_eq

end Step2Part2D

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
