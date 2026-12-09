/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Part2DSetup

/-!
# Bob Session-Start & Whisper Trial `SafeMemo` and Reselect-Collision Refutation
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

local macro "at?_localEncTr_tac" : tactic =>
  `(tactic| (dsimp only [localEncTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem s0Clean_runs :
    s0Clean.ok (setupTrace r0) = true ∧ s0Clean.next (setupTrace r0) = tr1Clean := by
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.length_eq_1]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 registerIdentityTr
    simp [hl1]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 genSignedPrekeyTr
    simp [hl2]
  have hat4 : (setupTrace r0).at? 4 =
      some (Runs.StP "alice" { kind := .identity, sk := ikASkClean }) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 registerIdentityTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    unfold setupTr1 registerIdentityTr; dsimp only
    rw [DY.Trace.length_eq_1]
    refine at?_append_eq_of_eq _ _ ?_
    simp only [DY.Trace.length_eq_1, length_append_entry]
  have hat6 : (setupTrace r0).at? 6 =
      some (Runs.EvP (.IdentityRegistered "bob" ikBPkClean (DY.Signature.vk ikBSkClean) true)) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)])
    unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    refine at?_append_eq_of_eq _ _ ?_
    simp only [hl1, length_append_entry]
  have hat14 : (setupTrace r0).at? 14 = some (Runs.NetE spkBPkClean) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
    refine at?_append_eq_of_eq _ _ ?_
    simp only [hl2, length_append_entry]
  have hat15 : (setupTrace r0).at? 15 = some (Runs.NetE (setupPublic r0 5)) := by
    rw [setupPublic_r0_5, setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
    refine at?_append_eq_of_eq _ _ ?_
    simp only [hl2, length_append_entry]
  have hat20 : (setupTrace r0).at? 20 = some (Runs.NetE pqpkBClean) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
    refine at?_append_eq_of_eq _ _ ?_
    simp only [hl3, length_append_entry]
  have hat21 : (setupTrace r0).at? 21 = some (Runs.NetE (setupPublic r0 7)) := by
    rw [setupPublic_r0_7, setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
    refine at?_append_eq_of_eq _ _ ?_
    simp only [hl3, length_append_entry]
  have hv_spk : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeEC spkBPkClean) (setupPublic r0 5) = true := by
    rw [setupPublic_r0_5]; exact DY.Signature.verify_sign _ _ _
  have hv_pq : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeKEM pqpkBClean) (setupPublic r0 7) = true := by
    rw [setupPublic_r0_7]; exact DY.Signature.verify_sign _ _ _
  have hlow : DY.X25519.x25519LowOrder spkBPkClean = false := by
    change DY.X25519.x25519LowOrder (DY.DiffieHellman.dhPk spkBSkClean) = false
    have hv_var : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    have hv_lit : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.Literal.Literal.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    unfold DY.X25519.x25519LowOrder DY.X25519.normalizeX25519Key
    dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
    rw [hv_var, hv_lit]
  have hrun := Runs.Runs.aliceStart (h := (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    hat4 hat6 hat14 hat15 hat20 hat21 hv_spk hv_pq rfl hlow
  have hok_eq := stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles)) (setupTrace r0)
  have hnext_eq := stepIn_next DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles)) (setupTrace r0)
  have h1 : ((DY.Libsignal.Composed.aliceStart "alice" "bob" 4 6 ⟨14, 15, 20, 21, none⟩).run (setupTrace r0)).1.isSome = true := by
    rw [hrun.1]; rfl
  exact ⟨hok_eq.trans h1, hnext_eq.trans hrun.2⟩

theorem messageEncrypt_clean_runs {tr : ExecTrace} {me : DY.Participant}
    {stIdx cl pqIdx : Nat} {st : DY.Libsignal.TripleRatchet.TRState}
    (hst : (tr.at? stIdx : Option CompTrace.TRStEntry) = some (CompTrace.TRStE me st))
    (hns : st.ns ≠ DY.Libsignal.TripleRatchet.u32Max)
    (hpq : pqIdx = tr.length + 2) :
    (Step.messageEncrypt me stIdx cl pqIdx).ok tr = true ∧
    (Step.messageEncrypt me stIdx cl pqIdx).next tr =
      localEncTr tr me stIdx cl st (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
  have hok_eq := stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr
  have hnext_eq := stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr
  set pqSalt := (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
  have hpq_at : (((tr.append (Runs.RndE 32)).append (Runs.RndE cl)).append
      (Runs.NetE pqSalt)).at? pqIdx = some (Runs.NetE pqSalt) := by
    subst hpq
    exact at?_append_eq_of_eq _ _ (by simp only [Runs.RndE, length_append_entry])
  have hrun : Runs.Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx) tr
      (tr.length + 6) (localEncTr tr me stIdx cl st pqSalt) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    refine Runs.Runs.bind (Runs.Runs.getLocalState hst) ?_
    refine Runs.Runs.bind (Runs.Runs.guard _ hns) ?_
    refine Runs.Runs.bind (Runs.Runs.genRand _ _) ?_
    refine Runs.Runs.bind (Runs.Runs.genRand _ _) ?_
    dsimp only
    have hr1 : Runs.rnd (tr.length + 1) cl = randTerm (tr.length + 1) cl := rfl
    have hl1 : (tr.append (Runs.RndE 32)).length = tr.length + 1 := length_append_entry tr _
    rw [hl1, hr1]
    refine Runs.Runs.bind (Runs.Runs.sendMessage _ _) ?_
    refine Runs.Runs.bind (Runs.Runs.receiveMessage hpq_at) ?_
    refine Runs.Runs.bind (Runs.Runs.logEvent _ _) ?_
    refine Runs.Runs.bind (Runs.Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_
    have hdone := Runs.Runs.sendMessage
      ((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE cl)).append
        (CompTrace.NetE pqSalt)).append
        (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)))).append
        (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
          (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
        (CompTrace.TRStE me (localEncState st (randTerm (tr.length + 1) cl))))
      (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt (randTerm tr.length 32))
    have hlen6 : ((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE cl)).append
        (CompTrace.NetE pqSalt)).append
        (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)))).append
        (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
          (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
        (CompTrace.TRStE me (localEncState st (randTerm (tr.length + 1) cl)))).length = tr.length + 6 := by
      simp only [length_append_entry]
    rw [hlen6] at hdone
    exact hdone
  have h1 : ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).1.isSome = true := by
    rw [hrun.1]; rfl
  exact ⟨hok_eq.trans h1, hnext_eq.trans hrun.2⟩

theorem s1Clean_runs (cl1 : Nat) :
    (s1Clean cl1).ok tr1Clean = true ∧ (s1Clean cl1).next tr1Clean = tr2Clean cl1 := by
  have hst : (tr1Clean.at? 30 : Option CompTrace.TRStEntry) = some (CompTrace.TRStE "alice" stA0Clean) := by
    unfold tr1Clean localAliceStartTr stA0Clean
    exact at?_append_eq_of_eq _ _ (by simp [setupTrace_r0_len])
  have h := messageEncrypt_clean_runs (cl := cl1) (pqIdx := 33) hst (by decide)
    (by rw [tr1Clean_len])
  simpa [s1Clean, tr2Clean, salt1Clean, coins1Clean, tr1Clean_len] using h

theorem s2Clean_runs (cl1 cl2 : Nat) :
    (s2Clean cl2).ok (tr2Clean cl1) = true ∧ (s2Clean cl2).next (tr2Clean cl1) = tr3Clean cl1 cl2 := by
  have hst : ((tr2Clean cl1).at? 36 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "alice" (stA1Clean cl1)) := by
    have h36 : 36 = tr1Clean.length + 5 := by rw [tr1Clean_len]
    rw [h36]
    unfold tr2Clean stA1Clean coins1Clean
    have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
    rw [h32]
    at?_localEncTr_tac
  have hns : (stA1Clean cl1).ns ≠ DY.Libsignal.TripleRatchet.u32Max := by
    change (1 : UInt32) ≠ DY.Libsignal.TripleRatchet.u32Max; decide
  have h := messageEncrypt_clean_runs (cl := cl2) (pqIdx := 40) hst hns
    (by rw [tr2Clean_len])
  have h39 : (tr2Clean cl1).length + 1 = 39 := by rw [tr2Clean_len]
  have hs : (DY.Spqr.spqrSend (stA1Clean cl1).spqr (randTerm ((tr2Clean cl1).length + 1) cl2)).2.1 =
      salt2Clean cl1 cl2 := by
    rw [h39]; rfl
  rw [hs] at h
  exact h

theorem runTrace_ss3Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    runTrace r (ss3Clean cl1 cl2) = tr3Clean cl1 cl2 := by
  unfold runTrace ss3Clean
  rw [setupTrace_eq_of_fits hp]
  dsimp only [runSteps]
  rw [s0Clean_runs.2, (s1Clean_runs cl1).2, (s2Clean_runs cl1 cl2).2]

theorem honestSaltsOf_ss3Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    honestSaltsOf r (ss3Clean cl1 cl2) = [DY.Spqr.zeroKey, salt1Clean cl1, salt2Clean cl1 cl2] := by
  unfold honestSaltsOf ss3Clean
  rw [setupTrace_eq_of_fits hp]
  rw [honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_1]
  rw [s0Clean_runs.2, (s1Clean_runs cl1).2]
  have hp0 : s0Clean.publishedSpqrKey? (setupTrace r0) = none := rfl
  have hp1 : (s1Clean cl1).publishedSpqrKey? tr1Clean = some (salt1Clean cl1) := by
    have hnext1 := (s1Clean_runs cl1).2
    dsimp only [s1Clean] at hnext1 ⊢
    unfold Step.publishedSpqrKey? encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx
    dsimp only
    rw [hnext1, tr1Clean_len]
    simp only [show ¬ (33 = 31 + 3) by decide, ↓reduceIte, DY.Trace.getMessageSentAt_eq_1]
    have hat : ((tr2Clean cl1).at? 33 : Option DY.Network.ExecEntryT) =
        some (CompTrace.NetE (salt1Clean cl1)) := by
      have h33 : 33 = tr1Clean.length + 2 := by rw [tr1Clean_len]
      rw [h33]; unfold tr2Clean salt1Clean coins1Clean
      have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
      rw [h32]; at?_localEncTr_tac
    simp [hat, CompTrace.NetE]
  have hp2 : (s2Clean cl2).publishedSpqrKey? (tr2Clean cl1) = some (salt2Clean cl1 cl2) := by
    have hnext2 := (s2Clean_runs cl1 cl2).2
    dsimp only [s2Clean] at hnext2 ⊢
    unfold Step.publishedSpqrKey? encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx
    dsimp only
    rw [hnext2, tr2Clean_len]
    simp only [show ¬ (40 = 38 + 3) by decide, ↓reduceIte, DY.Trace.getMessageSentAt_eq_1]
    have hat : ((tr3Clean cl1 cl2).at? 40 : Option DY.Network.ExecEntryT) =
        some (CompTrace.NetE (salt2Clean cl1 cl2)) := by
      have h40 : 40 = (tr2Clean cl1).length + 2 := by rw [tr2Clean_len]
      rw [h40]; unfold tr3Clean salt2Clean coins2Clean
      have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
      rw [h39]; at?_localEncTr_tac
    simp [hat, CompTrace.NetE]
  simp [hp0, hp1, hp2]

noncomputable def vis3Clean (cl1 cl2 : Nat) : List VisEntry :=
  stepView s0Clean (setupTrace r0) (runWrapped ev0) ++
  stepView (s1Clean cl1) tr1Clean (runWrapped ev1) ++
  stepView (s2Clean cl2) (tr2Clean cl1) (runWrapped ev2)

theorem filterMap_congr_loc {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (.head _), filterMap_congr_loc (fun y hy => h y (.tail _ hy))]

theorem pendingPreKey_tr1Clean :
    pendingPreKey tr1Clean 30 = some (oClean.ek, oClean.ct) := by
  have hat30 : tr1Clean.getLocalStateAt DY.Libsignal.TripleRatchet.TRState 30 =
      some ⟨"alice", stA0Clean⟩ := by
    unfold DY.ExecTrace.getLocalStateAt tr1Clean stA0Clean
    have h : ((localAliceStartTr (setupTrace r0) "alice" "bob" oClean).at? 30 : Option CompTrace.TRStEntry) =
        some (CompTrace.TRStE "alice" (localAliceStartState (setupTrace r0) "bob" oClean)) := by
      unfold localAliceStartTr
      exact at?_append_eq_of_eq _ _ (by simp only [setupTrace_r0_len, length_append_entry])
    rw [h]; rfl
  have htr_ev : ∀ j < 30, (tr1Clean.at? j : Option CompTrace.TREntry) =
      if j = 28 then some (CompTrace.TREvE (.InitSession "alice" "bob"
        (DY.DiffieHellman.dhPk (randTerm 24 32)) oClean.spk))
      else none := by
    intro j hj
    unfold tr1Clean localAliceStartTr
    rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]
    by_cases hj28 : j = 28
    · subst hj28
      simp only [↓reduceIte]
      have heq : ((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
          (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
          (CompTrace.NetE oClean.ct)).append
          (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
          (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).at? 28 =
          some (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk)) := by
        refine at?_append_eq_of_eq _ _ ?_
        have hlen0 := setupTrace_r0_len
        simp only [length_append_entry]; omega
      rw [heq, setupTrace_r0_len]
    · simp only [hj28, ↓reduceIte]
      by_cases hj29 : j = 29
      · subst hj29
        exact Symbolic.Swarm.CREF.at?_ge_length _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [setupTrace_r0_eq]
        unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
        repeat rw [at?_append_other_eq _ _ rfl]
        exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
          (by simp [DY.Trace.length_eq_1])
  have hdecF : sessionHasDecrypted tr1Clean (stA0Clean.sessionInfo "alice") 30 = false := by
    unfold sessionHasDecrypted
    rw [List.any_eq_false]
    intro j hj
    simp only [DY.Trace.getEventAt_eq_1, htr_ev j (List.mem_range.mp hj)]
    split_ifs <;> simp
  have hpq27 : tr1Clean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 27 =
      some (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (setupTrace r0) "alice" "bob" oClean).2.2.2.2.2.1
    rw [setupTrace_r0_len] at hp; exact hp
  have hce_only : ∀ i < 31, tr1Clean.getEventAt DY.Libsignal.Composed.ComposedEvent i =
      if i = 29 then some (.HandshakeSession (stA0Clean.sessionInfo "alice") 27) else none := by
    intro i hi
    simp only [DY.Trace.getEventAt_eq_1]
    have hat : (tr1Clean.at? i : Option CompTrace.CEntry) =
        if i = 29 then some (CompTrace.CEvE (.HandshakeSession (stA0Clean.sessionInfo "alice") 27))
        else none := by
      unfold tr1Clean localAliceStartTr stA0Clean
      rw [at?_append_other_eq _ _ rfl]
      by_cases h29 : i = 29
      · subst h29
        simp only [↓reduceIte]
        have heq : (((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
            (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
            (CompTrace.NetE oClean.ct)).append
            (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
            (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).append
            (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5)))).at? 29 =
            some (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5))) := by
          refine at?_append_eq_of_eq _ _ ?_
          have hlen0 := setupTrace_r0_len
          simp only [length_append_entry]; omega
        rw [heq, setupTrace_r0_len]
      · simp only [h29, ↓reduceIte]
        by_cases h30 : i = 30
        · subst h30
          exact Symbolic.Swarm.CREF.at?_ge_length _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
          rw [setupTrace_r0_eq]
          unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
          repeat rw [at?_append_other_eq _ _ rfl]
          exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
            (by simp [DY.Trace.length_eq_1])
    rw [hat]
    split_ifs <;> rfl
  unfold pendingPreKey
  rw [hat30]
  dsimp only
  rw [hdecF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold sessionHandshakeEvents
  rw [tr1Clean_len]
  refine (congrArg (List.findSome? _) (filterMap_congr_loc (g := fun i =>
    if i = 29 then some (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys)
    else none) fun i hi => ?_)).trans rfl
  rw [hce_only i (List.mem_range.mp hi)]
  by_cases hx : i = 29 <;> simp [hx, hpq27]

theorem pendingPreKey_tr2Clean (cl1 : Nat) :
    pendingPreKey (tr2Clean cl1) 36 = some (oClean.ek, oClean.ct) := by
  have hat36 : (tr2Clean cl1).getLocalStateAt DY.Libsignal.TripleRatchet.TRState 36 =
      some ⟨"alice", stA1Clean cl1⟩ := by
    unfold DY.ExecTrace.getLocalStateAt
    have h36 : 36 = tr1Clean.length + 5 := by rw [tr1Clean_len]
    have h : ((tr2Clean cl1).at? 36 : Option CompTrace.TRStEntry) =
        some (CompTrace.TRStE "alice" (stA1Clean cl1)) := by
      rw [h36]; unfold tr2Clean stA1Clean coins1Clean
      have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
      rw [h32]; at?_localEncTr_tac
    rw [h]; rfl
  have hsinfo : (stA1Clean cl1).sessionInfo "alice" = stA0Clean.sessionInfo "alice" := rfl
  have hdec2F : sessionHasDecrypted (tr2Clean cl1) (stA0Clean.sessionInfo "alice") 36 = false := by
    unfold sessionHasDecrypted
    rw [List.any_eq_false]
    intro j hj
    have hj36 : j < 36 := List.mem_range.mp hj
    simp only [DY.Trace.getEventAt_eq_1]
    by_cases hj30 : j < 30
    · have hlt : j < tr1Clean.length := by rw [tr1Clean_len]; omega
      have hat : ((tr2Clean cl1).at? j : Option CompTrace.TREntry) = (tr1Clean.at? j : Option CompTrace.TREntry) := by
        unfold tr2Clean localEncTr
        repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
        exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt
      rw [hat]
      unfold tr1Clean localAliceStartTr
      rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]
      by_cases hj28 : j = 28
      · subst hj28
        have heq : ((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
            (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
            (CompTrace.NetE oClean.ct)).append
            (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
            (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).at? 28 =
            some (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk)) := by
          refine at?_append_eq_of_eq _ _ ?_
          have hlen0 := setupTrace_r0_len
          simp only [length_append_entry]; omega
        rw [heq]; simp
      · by_cases hj29 : j = 29
        · subst hj29
          rw [Symbolic.Swarm.CREF.at?_ge_length _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
          simp
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [setupTrace_r0_eq]
          unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])]
          simp
    · have hcases : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · have hlt : 30 < tr1Clean.length := by rw [tr1Clean_len]; decide
        have hat : ((tr2Clean cl1).at? 30 : Option CompTrace.TREntry) = (tr1Clean.at? 30 : Option CompTrace.TREntry) := by
          unfold tr2Clean localEncTr
          repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
          exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt
        rw [hat]; unfold tr1Clean localAliceStartTr
        rw [at?_append_other_eq _ _ rfl]
        rw [Symbolic.Swarm.CREF.at?_ge_length _ (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
        simp
      · have t : ((tr2Clean cl1).at? 31 : Option CompTrace.TREntry) = none := by
          rw [show 31 = tr1Clean.length from tr1Clean_len.symm]; unfold tr2Clean; at?_localEncTr_tac
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 32 : Option CompTrace.TREntry) = none := by
          rw [show 32 = tr1Clean.length + 1 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_tac
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 33 : Option CompTrace.TREntry) = none := by
          rw [show 33 = tr1Clean.length + 2 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_tac
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 34 : Option CompTrace.TREntry) =
            some (CompTrace.TREvE (.Sent "alice" "bob" (DY.DiffieHellman.dhPk stA0Clean.dhs) 0 (randTerm tr1Clean.length 32))) := by
          rw [show 34 = tr1Clean.length + 3 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_tac
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 35 : Option CompTrace.TREntry) =
            some (CompTrace.TREvE (.MessageKey (stA0Clean.sessionInfo "alice") .sender (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2 (salt1Clean cl1) 0 stA0Clean.rIdx 30)) := by
          rw [show 35 = tr1Clean.length + 4 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_tac
        rw [t]; simp
  have hpq27 : (tr2Clean cl1).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 27 =
      some (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (setupTrace r0) "alice" "bob" oClean).2.2.2.2.2.1
    rw [setupTrace_r0_len] at hp
    simp only [DY.Trace.getEventAt_eq_1] at hp ⊢
    have hat : ((tr2Clean cl1).at? 27 : Option CompTrace.PQXDHEntry) =
        (tr1Clean.at? 27 : Option CompTrace.PQXDHEntry) := by
      unfold tr2Clean localEncTr
      repeat rw [at?_append_other_eq _ _ rfl]
    rw [hat]; exact hp
  have hce2_only : ∀ i < 38, (tr2Clean cl1).getEventAt DY.Libsignal.Composed.ComposedEvent i =
      if i = 29 then some (.HandshakeSession (stA0Clean.sessionInfo "alice") 27) else none := by
    intro i hi
    simp only [DY.Trace.getEventAt_eq_1]
    have hat0 : ((tr2Clean cl1).at? i : Option CompTrace.CEntry) =
        (tr1Clean.at? i : Option CompTrace.CEntry) := by
      unfold tr2Clean localEncTr
      repeat rw [at?_append_other_eq _ _ rfl]
    rw [hat0]
    unfold tr1Clean localAliceStartTr stA0Clean
    rw [at?_append_other_eq _ _ rfl]
    by_cases h29 : i = 29
    · subst h29
      simp only [↓reduceIte]
      have heq : (((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
          (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
          (CompTrace.NetE oClean.ct)).append
          (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
          (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).append
          (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5)))).at? 29 =
          some (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5))) := by
        refine at?_append_eq_of_eq _ _ ?_
        have hlen0 := setupTrace_r0_len
        simp only [length_append_entry]; omega
      rw [heq, setupTrace_r0_len]
    · simp only [h29, ↓reduceIte]
      by_cases hge30 : 30 ≤ i
      · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
        rw [setupTrace_r0_eq]
        unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
          (by simp [DY.Trace.length_eq_1])]
  unfold pendingPreKey
  rw [hat36]
  dsimp only
  rw [hsinfo, hdec2F]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold sessionHandshakeEvents
  rw [tr2Clean_len]
  refine (congrArg (List.findSome? _) (filterMap_congr_loc (g := fun i =>
    if i = 29 then some (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys)
    else none) fun i hi => ?_)).trans rfl
  rw [hce2_only i (List.mem_range.mp hi)]
  by_cases hx : i = 29 <;> simp [hx, hpq27]

theorem plaintextTerms_vis3Clean (cl1 cl2 : Nat) :
    plaintextTerms (vis3Clean cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis3Clean
  have hv0 : (stepView s0Clean (setupTrace r0) (runWrapped ev0)).filter (·.kind == .pt) = [] := by
    unfold stepView
    simp only [s0Clean_runs.1, ↓reduceIte, s0Clean_runs.2]
    dsimp only [s0Clean]
    unfold tr1Clean
    rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr]
    rw [List.filter_eq_nil_iff]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · simp
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · simp [rngEntry]
      · rcases List.mem_append.mp hw2 with hkc | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
        · rcases List.mem_singleton.mp hdhs with rfl; simp [rngEntry]
  have hv1 : (stepView (s1Clean cl1) tr1Clean (runWrapped ev1)).filter (·.kind == .pt) =
      [(⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry)] := by
    unfold stepView
    simp only [(s1Clean_runs cl1).1, ↓reduceIte, (s1Clean_runs cl1).2]
    dsimp only [s1Clean]
    unfold tr2Clean
    rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr1Clean_len, runWrapped_ev1_fast]
    unfold encDraws encSendEntry
    rw [lastSent_localEncTr, tr1Clean_len, pendingPreKey_tr1Clean]
    simp only [List.cons_append, List.filter_cons, show (VisEventKind.pt == VisEventKind.pt) = true from rfl, ↓reduceIte]
    congr 1
    rw [List.filter_eq_nil_iff]
    intro w hw
    rcases List.mem_append.mp hw with hrng | hse
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; simp [rngEntry]
    · rcases List.mem_singleton.mp hse with rfl; simp
  have hv2 : (stepView (s2Clean cl2) (tr2Clean cl1) (runWrapped ev2)).filter (·.kind == .pt) =
      [(⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry)] := by
    unfold stepView
    simp only [(s2Clean_runs cl1 cl2).1, ↓reduceIte, (s2Clean_runs cl1 cl2).2]
    dsimp only [s2Clean]
    unfold tr3Clean
    rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr2Clean_len, runWrapped_ev2_fast]
    unfold encDraws encSendEntry
    rw [lastSent_localEncTr, tr2Clean_len, pendingPreKey_tr2Clean]
    simp only [List.cons_append, List.filter_cons, show (VisEventKind.pt == VisEventKind.pt) = true from rfl, ↓reduceIte]
    congr 1
    rw [List.filter_eq_nil_iff]
    intro w hw
    rcases List.mem_append.mp hw with hrng | hse
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; simp [rngEntry]
    · rcases List.mem_singleton.mp hse with rfl; simp
  rw [List.filter_append, List.filter_append, hv0, hv1, hv2]
  rfl

theorem sendTerms_vis3Clean (cl1 cl2 : Nat) :
    ((vis3Clean cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis3Clean
  have hv0 : (stepView s0Clean (setupTrace r0) (runWrapped ev0)).filter (·.kind == .send) = [] := by
    unfold stepView
    simp only [s0Clean_runs.1, ↓reduceIte, s0Clean_runs.2]
    dsimp only [s0Clean]
    unfold tr1Clean
    rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr]
    rw [List.filter_eq_nil_iff]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · simp
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · simp [rngEntry]
      · rcases List.mem_append.mp hw2 with hkc | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
        · rcases List.mem_singleton.mp hdhs with rfl; simp [rngEntry]
  have hv1 : ((stepView (s1Clean cl1) tr1Clean (runWrapped ev1)).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1] := by
    unfold stepView
    simp only [(s1Clean_runs cl1).1, ↓reduceIte, (s1Clean_runs cl1).2]
    dsimp only [s1Clean]
    unfold tr2Clean
    rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr1Clean_len, runWrapped_ev1_fast]
    unfold encDraws encSendEntry
    rw [lastSent_localEncTr, tr1Clean_len, pendingPreKey_tr1Clean]
    rw [List.filter_append]
    have hf1 : ((⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) :: (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)).filter (·.kind == .send) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hmr
      · simp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmr; simp [rngEntry]
    rw [hf1, List.nil_append]
    rfl
  have hv2 : ((stepView (s2Clean cl2) (tr2Clean cl1) (runWrapped ev2)).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
    unfold stepView
    simp only [(s2Clean_runs cl1 cl2).1, ↓reduceIte, (s2Clean_runs cl1 cl2).2]
    dsimp only [s2Clean]
    unfold tr3Clean
    rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr2Clean_len, runWrapped_ev2_fast]
    unfold encDraws encSendEntry
    rw [lastSent_localEncTr, tr2Clean_len, pendingPreKey_tr2Clean]
    rw [List.filter_append]
    have hf1 : ((⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) :: (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)).filter (·.kind == .send) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hmr
      · simp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmr; simp [rngEntry]
    rw [hf1, List.nil_append]
    rfl
  rw [List.filter_append, List.filter_append, hv0, List.nil_append, List.flatMap_append, hv1, hv2]
  rfl

end Step2Part2D

theorem randTerm_inj_loc {t1 n1 t2 n2 : Nat}
    (h : randTerm t1 n1 = randTerm t2 n2) : t1 = t2 ∧ n1 = n2 := by
  have hv := congrArg (fun t : DY.Bytes => t.view? DY.Random.Random) h
  dsimp only [randTerm] at hv
  simp only [_root_.DY.BytesView.view_pack, Option.some.injEq] at hv
  exact ⟨congrArg DY.Random.Random.timestamp hv, congrArg DY.Random.Random.size hv⟩

def ev0CoinsLit : HwBytes :=
  [0x88#8, 0xef#8, 0x4f#8, 0xeb#8, 0x90#8, 0xec#8, 0x69#8, 0xba#8, 0x4b#8, 0x03#8, 0x60#8, 0x2e#8, 0x85#8, 0x98#8, 0xde#8, 0x9c#8,
   0x67#8, 0x58#8, 0x68#8, 0x85#8, 0xaa#8, 0x24#8, 0xc6#8, 0x6e#8, 0x7f#8, 0xab#8, 0xfd#8, 0x4b#8, 0x50#8, 0xfe#8, 0x9f#8, 0xd4#8,
   0xff#8, 0x91#8, 0xd5#8, 0x72#8, 0x1b#8, 0xf8#8, 0x6f#8, 0x00#8, 0xfe#8, 0xcb#8, 0xae#8, 0x95#8, 0x09#8, 0x7d#8, 0xe4#8, 0x18#8,
   0x88#8, 0x2e#8, 0x16#8, 0x5d#8, 0xdd#8, 0xb4#8, 0x3f#8, 0x52#8, 0x3a#8, 0xb6#8, 0xa0#8, 0x64#8, 0xd0#8, 0x53#8, 0x2a#8, 0xe2#8,
   0x96#8, 0xac#8, 0x2d#8, 0xb9#8, 0xbf#8, 0xb5#8, 0x80#8, 0xa6#8, 0xd2#8, 0x7d#8, 0xfe#8, 0x18#8, 0x34#8, 0xfd#8, 0x21#8, 0x2e#8,
   0x60#8, 0xf6#8, 0xc9#8, 0x46#8, 0xb1#8, 0x51#8, 0x00#8, 0xbf#8, 0xd1#8, 0xf8#8, 0xed#8, 0xb4#8, 0xba#8, 0x40#8, 0xbf#8, 0x1e#8,
   0xd2#8, 0x30#8, 0x26#8, 0x69#8, 0x8c#8, 0x9c#8, 0x94#8, 0xe5#8, 0x0d#8, 0x3c#8, 0x44#8, 0xd7#8, 0xdd#8, 0x6d#8, 0xe1#8, 0xb1#8,
   0x6b#8, 0x8e#8, 0xf8#8, 0x7a#8, 0xb0#8, 0x0d#8, 0x18#8, 0x59#8, 0x68#8, 0xc0#8, 0xea#8, 0x13#8, 0x67#8, 0x95#8, 0x92#8, 0x54#8,
   0x2d#8, 0xc0#8, 0x69#8, 0x15#8, 0x5c#8, 0x69#8, 0xf9#8, 0x09#8, 0xd7#8, 0x89#8, 0x0a#8, 0xcd#8, 0x21#8, 0x48#8, 0xbd#8, 0x09#8,
   0xc8#8, 0x1f#8, 0x2e#8, 0xf6#8, 0x64#8, 0x1f#8, 0xeb#8, 0x39#8, 0x7c#8, 0x9d#8, 0x90#8, 0x22#8, 0xa1#8, 0xbb#8, 0x8e#8, 0xf7#8,
   0x25#8, 0x29#8, 0x06#8, 0x87#8, 0x7b#8, 0xd8#8, 0x90#8, 0x2b#8, 0x3e#8, 0x10#8, 0x9e#8, 0xf6#8, 0xa9#8, 0x06#8, 0x76#8, 0x99#8,
   0x94#8, 0xa8#8, 0x21#8, 0xad#8, 0xac#8, 0xd8#8, 0x27#8, 0xf6#8, 0xf2#8, 0x47#8, 0xec#8, 0xc4#8, 0x36#8, 0x15#8, 0x46#8, 0x12#8]

def ev0CoinsHexStr : String :=
  "88ef4feb90ec69ba4b03602e8598de9c67586885aa24c66e7fabfd4b50fe9fd4ff91d5721bf86f00fecbae95097de418882e165dddb43f523ab6a064d0532ae296ac2db9bfb580a6d27dfe1834fd212e60f6c946b15100bfd1f8edb4ba40bf1ed23026698c9c94e50d3c44d7dd6de1b16b8ef87ab00d185968c0ea13679592542dc069155c69f909d7890acd2148bd09c81f2ef6641feb397c9d9022a1bb8ef7252906877bd8902b3e109ef6a906769994a821adacd827f6f247ecc436154612"

theorem ev0_coins_eq_hex : ev0.coins = hexBytes ev0CoinsHexStr := rfl
def ev0CoinsWrap : HwBytes := hexBytes ev0CoinsHexStr
def ev0CoinsChars : List Char := chars_of_hex_def ev0CoinsWrap
theorem ev0CoinsHexStr_eq : ev0CoinsHexStr = String.ofList ev0CoinsChars := rfl
def ev0CoinsFast : HwBytes := hexBytes.go hexDigit ev0CoinsChars

theorem ev0_coins_eq_lit : ev0.coins = ev0CoinsLit := by
  rw [ev0_coins_eq_hex, ev0CoinsHexStr_eq, hexBytes_ofList]
  exact (by decide +kernel : ev0CoinsFast = ev0CoinsLit)

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
