/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev1

/-!
# Call-2 Send Collision Discharge (`¬ NextEventCollides` at `ev2`)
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

theorem assumedInjective_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.TrWire.TrWireMsg.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

def localEncState (st : DY.Libsignal.TripleRatchet.TRState) (coins : DY.Bytes) :
    DY.Libsignal.TripleRatchet.TRState :=
  { st with cks := (DY.Libsignal.TripleRatchet.kdfCk st.cks).1, ns := st.ns + 1,
            spqr := (DY.Spqr.spqrSend st.spqr coins).1 }

def localEncMsg (st : DY.Libsignal.TripleRatchet.TRState) (coins pqSalt m : DY.Bytes) :
    DY.Bytes :=
  let (_, seed) := DY.Libsignal.TripleRatchet.kdfCk st.cks
  let keys := DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed
  let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg
    (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn (DY.SymEnc.symEnc keys.cipherKey keys.iv m)
    (DY.Spqr.spqrSend st.spqr coins).2.2
  DY.Concat.concat wire (DY.Libsignal.TripleRatchet.computeMac keys.macKey st.myIk st.peerIk wire)

def localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) : ExecTrace :=
  let m := randTerm tr.length 32
  let coins := randTerm (tr.length + 1) cl
  ((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE cl)).append
    (CompTrace.NetE (DY.Spqr.spqrSend st.spqr coins).2.1)).append
    (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
    (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
      (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
    (CompTrace.TRStE me (localEncState st coins))).append
    (CompTrace.NetE (localEncMsg st coins pqSalt m))

local macro "at?_localEncTr_tac" : tactic =>
  `(tactic| (dsimp only [localEncTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem newIndices_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    newIndices tr (localEncTr tr me stIdx cl st pqSalt) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3,
       tr.length + 4, tr.length + 5, tr.length + 6] := by
  unfold newIndices
  have hlen : (localEncTr tr me stIdx cl st pqSalt).length = tr.length + 7 := by
    dsimp only [localEncTr]; simp only [length_append_entry]
  rw [hlen, Nat.add_sub_cancel_left]; simp [List.range', Nat.add_assoc]

theorem newRandoms_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    newRandoms tr (localEncTr tr me stIdx cl st pqSalt) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
  unfold newRandoms; rw [newIndices_localEncTr]
  have h0 : ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option DY.Random.ExecEntryT) = some (CompTrace.RndE 32) := by at?_localEncTr_tac
  have h1 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 1) : Option DY.Random.ExecEntryT) = some (CompTrace.RndE cl) := by at?_localEncTr_tac
  have h2 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 2) : Option DY.Random.ExecEntryT) = none := by at?_localEncTr_tac
  have h3 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 3) : Option DY.Random.ExecEntryT) = none := by at?_localEncTr_tac
  have h4 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 4) : Option DY.Random.ExecEntryT) = none := by at?_localEncTr_tac
  have h5 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 5) : Option DY.Random.ExecEntryT) = none := by at?_localEncTr_tac
  have h6 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option DY.Random.ExecEntryT) = none := by at?_localEncTr_tac
  simp [h0, h1, h2, h3, h4, h5, h6, CompTrace.RndE]

theorem exposures_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    exposures tr (localEncTr tr me stIdx cl st pqSalt) = [] := by
  unfold exposures; rw [newIndices_localEncTr]
  have p0 : ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p1 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 1) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p2 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 2) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p3 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 3) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p4 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 4) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p5 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 5) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have p6 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option CompTrace.PQXDHEntry) = none := by at?_localEncTr_tac
  have t0 : ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option CompTrace.TREntry) = none := by at?_localEncTr_tac
  have t1 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 1) : Option CompTrace.TREntry) = none := by at?_localEncTr_tac
  have t2 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 2) : Option CompTrace.TREntry) = none := by at?_localEncTr_tac
  have t3 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 3) : Option CompTrace.TREntry) =
      some (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32))) := by at?_localEncTr_tac
  have t4 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 4) : Option CompTrace.TREntry) =
      some (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
        (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx)) := by at?_localEncTr_tac
  have t5 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 5) : Option CompTrace.TREntry) = none := by at?_localEncTr_tac
  have t6 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option CompTrace.TREntry) = none := by at?_localEncTr_tac
  simp [pqExposureAt, trExposureAt, DY.Trace.getEventAt_eq_1,
    p0, p1, p2, p3, p4, p5, p6, t0, t1, t2, t3, t4, t5, t6, CompTrace.TREvE]

theorem lastSent_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    lastSent tr (localEncTr tr me stIdx cl st pqSalt) =
      some (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt (randTerm tr.length 32)) := by
  unfold lastSent
  have hlen : (localEncTr tr me stIdx cl st pqSalt).length = tr.length + 7 := by
    dsimp only [localEncTr]; simp only [length_append_entry]
  have hlt : tr.length < (localEncTr tr me stIdx cl st pqSalt).length := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  have hsub : (localEncTr tr me stIdx cl st pqSalt).length - 1 = tr.length + 6 := by omega
  rw [hsub, DY.Trace.getMessageSentAt_eq_1]
  have hat6 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some (CompTrace.NetE (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt (randTerm tr.length 32))) := by
    at?_localEncTr_tac
  simp [hat6, CompTrace.NetE]

theorem receiveMessage_run (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 =
      ((tr.at? idx : Option DY.Network.ExecEntryT).map (·.msg)) ∧
    ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  simp only [DY.Network.receiveMessage_eq_1,
    DY.getEntry_eq_1, CompTrace.run_bind_fst, CompTrace.run_bind_snd,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact ⟨by cases (tr.at? idx : Option DY.Network.ExecEntryT) <;> rfl,
         by cases (tr.at? idx : Option DY.Network.ExecEntryT) <;> rfl⟩

theorem messageEncrypt_ok_eq_localEncTr {tr : ExecTrace}
    {me : DY.Participant} {stIdx cl pqIdx : Nat}
    (hok : (Step.messageEncrypt me stIdx cl pqIdx).ok tr = true)
    (hlok : (Step.messageEncrypt me stIdx cl pqIdx).LocalOk tr) :
    ∃ st : DY.Libsignal.TripleRatchet.TRState,
      (tr.at? stIdx : Option CompTrace.TRStEntry) = some (CompTrace.TRStE me st) ∧
      (cl = 0 ∨ cl = 32 ∨ cl = 64) ∧
      (Step.messageEncrypt me stIdx cl pqIdx).next tr =
        localEncTr tr me stIdx cl st
          (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
  have hnext_eq : (Step.messageEncrypt me stIdx cl pqIdx).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).2.val :=
    stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr
  have hok_eq : ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).1.isSome = true :=
    (stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr).symm.trans hok
  obtain ⟨hcl, hpq_cases⟩ := hlok
  rw [hnext_eq]
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_eq ⊢
  obtain ⟨st, hst, h1, htr1⟩ := run_bind_isSome hok_eq
  rw [CompTrace.getLocalState_tr_snd] at h1 htr1
  have hst_at : (tr.at? stIdx : Option CompTrace.TRStEntry) = some (CompTrace.TRStE me st) :=
    getLocalState_tr_some hst
  obtain ⟨_, hgns, h2, htr2⟩ := run_bind_isSome h1
  have hg_snd := (guard_some (Option.isSome_iff_exists.mpr ⟨_, hgns⟩)).2
  rw [hg_snd] at h2 htr2
  obtain ⟨m, hm, h3, htr3⟩ := run_bind_isSome h2
  have hm_run := genRand_run 32 tr
  have hm_eq : m = randTerm tr.length 32 := by
    rw [hm_run.1] at hm; injection hm with h; exact h.symm
  rw [hm_run.2, hm_eq] at h3 htr3
  set trM := tr.append (CompTrace.RndE 32)
  obtain ⟨coins, hc, h4, htr4⟩ := run_bind_isSome h3
  have hc_run := genRand_run cl trM
  have htrM_len : trM.length = tr.length + 1 := length_append_entry tr _
  have hc_eq : coins = randTerm (tr.length + 1) cl := by
    rw [hc_run.1, htrM_len] at hc; injection hc with h; exact h.symm
  rw [hc_run.2, hc_eq] at h4 htr4
  dsimp only at h4 htr4
  set trC := trM.append (CompTrace.RndE cl)
  obtain ⟨_, hsk, h5, htr5⟩ := run_bind_isSome h4
  rw [(sendMessage_run _ trC).2] at h5 htr5
  obtain ⟨pqSalt, hpq, h6, htr6⟩ := run_bind_isSome h5
  rw [(receiveMessage_run pqIdx _).1] at hpq
  rw [(receiveMessage_run pqIdx _).2] at htr6
  have hpq_eq : pqSalt = (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
    rcases hpq_cases with rfl | rfl
    · unfold encryptOwnSpqrKeyIdx at hpq
      rw [at?_append_eq_of_eq trC _ (by dsimp only [trC, trM]; simp only [length_append_entry])] at hpq
      injection hpq with h; exact h.symm
    · unfold encryptAbortAfterSpqrIdx at hpq
      rw [Symbolic.Swarm.CREF.at?_ge_length _
        (by dsimp only [trC, trM]; simp only [length_append_entry]; omega)] at hpq
      cases hpq
  rw [hpq_eq] at htr6
  refine ⟨st, hst_at, hcl, ?_⟩
  rw [htr1, htr2, htr3, htr4, htr5, htr6]
  dsimp only [DY.Libsignal.TripleRatchet.logMessageKeyAndStore, DY.Spqr.spqrSend]
  simp only [DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1,
    DY.appendEntry_eq_1,
    CompTrace.run_bind_fst, CompTrace.run_bind_snd, DY.Traceful.run_mk, DY.Traceful.run_pure]
  rfl

def NoAliceDone (tr : ExecTrace) : Prop :=
  ∀ j a b ikA ikB spk pq opk ek ct keys,
    (tr.at? j : Option CompTrace.PQXDHEntry) ≠
      some (CompTrace.PQEvE (.AliceDone a b ikA ikB spk pq opk ek ct keys))

theorem noAliceDone_setupTrace (r : ProtocolSetup) : NoAliceDone (setupTrace r) := by
  have hnil : NoAliceDone (DY.Trace.nil : ExecTrace) := fun j _ _ _ _ _ _ _ _ _ _ h => by
    rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
      (by simp [DY.Trace.length_eq_1])] at h
    cases h
  have hother {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} (h : NoAliceDone tr) (e : E)
      (hn : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option CompTrace.PQXDHEntry) = none) : NoAliceDone (tr.append e) := by
    intro j a b ikA ikB spk pq opk ek ct keys hat
    rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
    · exact h j a b ikA ikB spk pq opk ek ct keys h0
    · rw [hn] at hp; cases hp
  have hpq {tr : ExecTrace} (h : NoAliceDone tr) (ev : DY.Libsignal.PQXDH.PQXDHEvent)
      (hev : ∀ a b ikA ikB spk pq opk ek ct keys,
        ev ≠ .AliceDone a b ikA ikB spk pq opk ek ct keys) :
      NoAliceDone (tr.append (CompTrace.PQEvE ev)) := by
    intro j a b ikA ikB spk pq opk ek ct keys hat
    rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
    · exact h j a b ikA ikB spk pq opk ek ct keys h0
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with hp'; injection hp' with hp''; exact hev _ _ _ _ _ _ _ _ _ _ hp''
  have hgen (n : Nat) : CompTrace.Preserves NoAliceDone (DY.Random.genRand n) :=
    fun tr h => (genRand_run n tr).2 ▸ hother h (CompTrace.RndE n) rfl
  have hsend (m : DY.Bytes) : CompTrace.Preserves NoAliceDone (DY.Network.sendMessage m) :=
    fun tr h => (sendMessage_run m tr).2 ▸ hother h (CompTrace.NetE m) rfl
  have hst (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
      CompTrace.Preserves NoAliceDone (DY.PersistentLocalState.storeLocalState me st) :=
    fun tr h => (storeLocalState_pq_run me st tr).2 ▸ hother h (CompTrace.PQStE me st) rfl
  have hlog (ev : DY.Libsignal.PQXDH.PQXDHEvent)
      (hev : ∀ a b ikA ikB spk pq opk ek ct keys, ev ≠ .AliceDone a b ikA ikB spk pq opk ek ct keys) :
      CompTrace.Preserves NoAliceDone (DY.ProtocolEvent.logEvent ev) :=
    fun tr h => (logEvent_pq_run ev tr).2 ▸ hpq h ev hev
  have hgk (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
      CompTrace.Preserves NoAliceDone (DY.Libsignal.PQXDH.getKey p idx k) := by
    unfold DY.Libsignal.PQXDH.getKey
    exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p idx) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _
  have hreg (p : Participant) : CompTrace.Preserves NoAliceDone (DY.Libsignal.PQXDH.registerIdentity p) := by
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _ (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => hst p _
  have hspk (b : Participant) (idS : Nat) : CompTrace.Preserves NoAliceDone (DY.Libsignal.PQXDH.genSignedPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _ (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hpqk (b : Participant) (idS : Nat) : CompTrace.Preserves NoAliceDone (DY.Libsignal.PQXDH.genPQPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genPQPrekey
    exact CompTrace.Preserves.bind (hgk b idS .identity) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hgen 64) fun _ =>
      CompTrace.Preserves.bind (hlog _ (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hopk (b : Participant) : CompTrace.Preserves NoAliceDone (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
    unfold DY.Libsignal.PQXDH.genOneTimePrekey
    exact CompTrace.Preserves.bind (hgen 32) fun _ =>
      CompTrace.Preserves.bind (hlog _ (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)) fun _ =>
      CompTrace.Preserves.bind (hst b _) fun _ =>
      CompTrace.Preserves.bind (hsend _) fun _ => CompTrace.Preserves.pure _
  have hact : CompTrace.Preserves NoAliceDone (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine CompTrace.Preserves.bind (hreg r.alice) fun _ => ?_
    refine CompTrace.Preserves.bind (hreg r.bob) fun hB => ?_
    refine CompTrace.Preserves.bind (hspk r.bob hB) fun _ => ?_
    refine CompTrace.Preserves.bind (hpqk r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact CompTrace.Preserves.pure ()
    · simp only [↓reduceIte]
      exact CompTrace.Preserves.bind (hopk r.bob) fun _ => CompTrace.Preserves.pure ()
  exact hact DY.Trace.nil hnil

theorem aliceDone_on_tr2_eq
    {r : ProtocolSetup} {tr₁ tr₂ : ExecTrace} {pre mid : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hmid_inv : ∀ x ∈ mid, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (htr₂ : tr₂ = runSteps mid (localAliceStartTr tr₁ a r.bob o))
    {d : Nat} {a' b' : DY.Participant} {ikA' ikB' spk' pq' : DY.Bytes}
    {opk' : Option DY.Bytes} {ek' ct' : DY.Bytes} {keys' : DY.Libsignal.PQXDH.HandshakeKeys}
    (hev : tr₂.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d =
      some (.AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys')) :
    ek' = o.ek ∧ ct' = o.ct := by
  rw [DY.Trace.getEventAt_eq_1] at hev
  rw [htr₂, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv d] at hev
  rcases hd_opt : ((localAliceStartTr tr₁ a r.bob o).at? d : Option CompTrace.PQXDHEntry) with _ | ⟨⟨ev_d⟩⟩
  · simp [hd_opt] at hev
  · simp only [hd_opt, Option.some.injEq] at hev
    subst hev
    by_cases hd_lt : d < tr₁.length
    · exfalso
      have hat₁ : (tr₁.at? d : Option CompTrace.PQXDHEntry) =
          some (CompTrace.PQEvE (.AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys')) := by
        dsimp only [localAliceStartTr] at hd_opt
        rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
          Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hd_lt] at hd_opt
        exact hd_opt
      rw [htr₁, at?_runSteps_invisible (fun _ => rfl) (setupTrace r) hpre_inv d] at hat₁
      exact noAliceDone_setupTrace r d a' b' ikA' ikB' spk' pq' opk' ek' ct' keys' hat₁
    · have hd_lt2 : d < tr₁.length + 9 := by
        by_contra hge
        rw [Symbolic.Swarm.CREF.at?_ge_length _ (by dsimp only [localAliceStartTr]; simp only [length_append_entry]; omega)] at hd_opt
        cases hd_opt
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr₁ a r.bob o
      simp only [DY.Trace.getEventAt_eq_1] at p0 p1 p2 p3 p4 p5 p6 p7 p8
      have hcases : d = tr₁.length ∨ d = tr₁.length + 1 ∨ d = tr₁.length + 2 ∨ d = tr₁.length + 3 ∨
          d = tr₁.length + 4 ∨ d = tr₁.length + 5 ∨ d = tr₁.length + 6 ∨ d = tr₁.length + 7 ∨
          d = tr₁.length + 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hd_opt] at p0; cases p0
      · rw [hd_opt] at p1; cases p1
      · rw [hd_opt] at p2; cases p2
      · rw [hd_opt] at p3; cases p3
      · rw [hd_opt] at p4; cases p4
      · rw [hd_opt] at p5; simp only [Option.some.injEq] at p5
        injection p5 with _ _ _ _ _ _ _ hek hct _
        exact ⟨hek, hct⟩
      · rw [hd_opt] at p6; cases p6
      · rw [hd_opt] at p7; cases p7
      · rw [hd_opt] at p8; cases p8

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
