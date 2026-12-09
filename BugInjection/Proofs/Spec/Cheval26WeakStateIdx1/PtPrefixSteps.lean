/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixReach
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Concat

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixSteps
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 Symbolic.BugInjection.Proofs.Common443.CompI0Laws Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown hiding bytes_rec_gAll
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixReach Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
def UpTo (T : ExecTrace) (Inv : ExecTrace → Prop) (tr : ExecTrace) : Prop := tr ≤ T → Inv tr
theorem Preserves.upTo {T : ExecTrace} {Inv : ExecTrace → Prop} {α : Type} {m : Traceful α} (h : CompTrace.Preserves Inv m) : CompTrace.Preserves (UpTo T Inv) m := fun tr hI hle => h tr (hI (Trace.le_trans _ _ _ (XplSteps.xrun_le _ tr) hle))
theorem upTo_genRand_bind {T : ExecTrace} {Inv : ExecTrace → Prop} {α : Type} (n : Nat) {f : DY.Bytes → Traceful α} (hInv : ∀ tr : ExecTrace, Inv tr → Inv (tr.append (RndE n))) (hf : ∀ tr : ExecTrace, RandAt T tr.length n → CompTrace.Preserves (UpTo T Inv) (f (mkRand tr.length n))) : CompTrace.Preserves (UpTo T Inv) (Random.genRand n >>= f) := by
  intro tr hI; rw [CompTrace.run_genRand_bind_snd]; intro hle; have h1 : tr.append (RndE n) ≤ T := Trace.le_trans _ _ _ (XplSteps.xrun_le _ _) hle
  exact hf tr (randAt_mono h1 (randAt_here tr n)) _ (fun _ => hInv tr (hI (Trace.le_trans _ _ _ (Trace.append_le _ _) h1))) hle
theorem baseGood_append_rnd {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} (tr : ExecTrace) (n : Nat) (h : BaseGood i r S g ms b tr) : BaseGood i r S g ms b (tr.append (RndE n)) := fun u hu => h u ((CompTrace.baseAttackerKnows_append_rnd tr n u).mp hu)
theorem preserves_storePQ_baseGood {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) : CompTrace.Preserves (BaseGood i r S g ms b) (PersistentLocalState.storeLocalState p st) := fun tr h u hu => h u ((CompTrace.baseAttackerKnows_append_pqSt tr p st u).mp ((TR.Runs.storeLocalState tr p st).2 ▸ hu))
theorem ptAvoidFull_mkRand_of_runRandSafe {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} {T : ExecTrace} {j n : Nat} (hrs : RunRandSafe g b T) (hat : RandAt T j n) : PtAvoidFull i r S g ms b (mkRand j n) := ptAvoidFull_randTerm_of_aesSafe fun hn => hrs j n hat hn
theorem preserves_logC_baseGood {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} (ev : CEvent) : CompTrace.Preserves (BaseGood i r S g ms b) (ProtocolEvent.logEvent ev) := fun tr h u hu => h u ((CompTrace.baseAttackerKnows_append_cEv tr ev u).mp (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.logEvent_snd_eq ev tr ▸ hu))
theorem preserves_storeTR_baseGood {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} (p : Participant) (st : DY.Libsignal.TripleRatchet.TRState) : CompTrace.Preserves (BaseGood i r S g ms b) (PersistentLocalState.storeLocalState p st) := fun tr h u hu => h u ((CompTrace.baseAttackerKnows_append_trSt tr p st u).mp (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.storeLocalState_tr_snd_eq p st tr ▸ hu))
theorem attackerKnows_pqRatchet_of_parseTrSignalMsg {tr : ExecTrace} {t : DY.Bytes} {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} (ht : t.AttackerKnows tr) (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg) : msg.pqRatchet.AttackerKnows tr := by
  unfold DY.Libsignal.TripleRatchet.parseTrSignalMsg at hparse; dsimp only [bind, Option.bind] at hparse
  rcases hsp : Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩ <;> rw [hsp] at hparse
  · cases hparse
  · dsimp only at hparse
    rcases hfw : DY.TrWire.trWireMsgFields? wire with _ | x <;> rw [hfw] at hparse
    · cases hparse
    · injection hparse with hmsg; subst hmsg
      have hsp_ak := Concat.attacker_knows_split t (t.length - DY.Trunc.trunc8Length) tr ht; rw [hsp] at hsp_ak; have hw := hsp_ak.1; rw [DY.TrWire.trWireMsg_of_fields? hfw] at hw; exact (DY.TrWire.attacker_knows_trWireMsg_args x.version x.senderRatchetKey x.counter x.previousCounter x.ciphertext x.pqRatchet x.encodingVariation tr hw).2.2
theorem bind_receiveSignalMsg_ak {Inv : ExecTrace → Prop} {α : Type} (msgH : Nat) {f : DY.Libsignal.TripleRatchet.TRSignalMsg → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : ∀ msg : DY.Libsignal.TripleRatchet.TRSignalMsg, msg.pqRatchet.AttackerKnows tr → Inv ((f msg).run tr).2.val) : Inv ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgH >>= f).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg; rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at msgH tr hInv fun raw _ hraw => ?_
  rcases hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg raw with _ | msg
  · dsimp only
    simp only [CompTrace.run_bind_snd,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.traceful_run_failure_fst,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.traceful_run_failure_snd]
    exact hInv
  · dsimp only; rw [CompTrace.run_bind_assoc_snd]
    exact CompTrace.bind_guardP_at _ tr hInv fun _ => hf msg (attackerKnows_pqRatchet_of_parseTrSignalMsg hraw hp)
theorem preserves_ensureReceiverChain_bind {Inv : ExecTrace → Prop} {α : Type} (st₀ : DY.Libsignal.TripleRatchet.TRState) (pk : DY.Bytes) {f : DY.Libsignal.TripleRatchet.TRState × DY.Libsignal.TripleRatchet.RecvChain × Bool → Traceful α} (hInv : ∀ tr : ExecTrace, Inv tr → Inv (tr.append (RndE 32))) (hf : ∀ x : DY.Libsignal.TripleRatchet.TRState × DY.Libsignal.TripleRatchet.RecvChain × Bool, x.1.spqr = st₀.spqr → CompTrace.Preserves Inv (f x)) : CompTrace.Preserves Inv (DY.Libsignal.TripleRatchet.ensureReceiverChain st₀ pk >>= f) := by
  intro tr h
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · rw [CompTrace.run_pure_bind_snd]; exact hf _ rfl tr h
  · simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_bind_assoc_snd]
    refine CompTrace.bind_guardP_at _ tr h fun _ => ?_
    rw [CompTrace.run_bind_assoc_snd, CompTrace.run_genRand_bind_snd]
    dsimp only
    rw [CompTrace.run_pure_bind_snd, CompTrace.run_pure_bind_snd]
    exact hf _ rfl _ (hInv tr h)
  · simp only [CompTrace.run_bind_snd,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.traceful_run_failure_fst,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.traceful_run_failure_snd]
    exact h
theorem preserves_logSkippedKeys_baseGood {i : ExternInterpretation} {r : Records} {S : Sem}
    {g : Ghost} {ms : List Move} {b : HwBytes} (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (count : Nat) (ck : DY.Bytes) (idx : UInt32), CompTrace.Preserves (BaseGood i r S g ms b) (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck idx count)
  | 0, _, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact CompTrace.Preserves.pure ()
  | count + 1, ck, idx => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ => preserves_logSkippedKeys_baseGood s pk rIdx src count _ _
theorem preserves_logMessageKeyAndStore_baseGood {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} (me : Participant) (s : DY.Libsignal.TripleRatchet.SessionInfo) (dir : DY.Libsignal.TripleRatchet.KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx p : Nat) (st : DY.Libsignal.TripleRatchet.TRState) : CompTrace.Preserves (BaseGood i r S g ms b) (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx p st) := CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ => preserves_storeTR_baseGood _ _
theorem upTo_receiveMessage_bind {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms : List Move} {b : HwBytes} {α : Type} (h : Nat) {f : DY.Bytes → Traceful α} (hf : ∀ (x : DY.Bytes) (tr : ExecTrace), tr ≤ runTraceMoves r ms → BaseGood i r S g ms b tr → x.AttackerKnows tr → UpTo (runTraceMoves r ms) (BaseGood i r S g ms b) ((f x).run tr).2.val) : CompTrace.Preserves (UpTo (runTraceMoves r ms) (BaseGood i r S g ms b)) (Network.receiveMessage h >>= f) := by
  intro tr hI
  refine CompTrace.bind_receiveMessage_at h tr hI fun x _ hx hle => ?_
  have htr : tr ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ tr) hle; exact hf x tr htr (hI htr) hx hle
def RunPKIGood (i : ExternInterpretation) (r : Records) (S : Sem) (g : Ghost) (ms : List Move) (b : HwBytes) (tr : ExecTrace) : Prop := ∀ (p : Participant) (ik vk : DY.Bytes) (hon : Bool) (j : Nat), tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p ik vk hon) j → PtAvoidFull i r S g ms b ik
private theorem ai_kemRejKey_eq (sk ct : DY.Bytes) :
    assumedInjective (DY.PQKem.kemRejKey sk ct) = false := by
  let x : DY.PQKem.RejKey.SubF DY.Bytes := { sk := sk, cipher := ct }
  rw [show DY.PQKem.kemRejKey sk ct = DY.BytesView.pack x from rfl]
  unfold assumedInjective
  rw [DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x,
      DY.BytesView.view?_pack_eq_none _ x]
  rfl

theorem ptAvoidFull_kemRejKey {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {b : HwBytes} {sk ct : DY.Bytes}
    (hsk : PtAvoidFull i r S g ms b sk) (hct : PtAvoidFull i r S g ms b ct) :
    PtAvoidFull i r S g ms b (DY.PQKem.kemRejKey sk ct) := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [show DY.PQKem.kemRejKey sk ct = ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (gKemRej S) (gAll i S g)] at hx
  simp only [gKemRej, concretizeKemRej, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxsk | hxct
  · rw [show (({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack) = DY.PQKem.kemRejKey sk ct from rfl,
      ai_kemRejKey_eq] at hinj
    cases hinj
  · exact hsk x hxsk hnpt hinj hnk
  · exact hct x hxct hnpt hinj hnk

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixSteps
