/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeStepInv -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Network Randomness Bounds and Fresh-`dhs` Decryption Contradiction

Tracks the network-entry randomness invariant `NetRandAt` relative to a fixed prefix trace `T`
across DH-ratchet `messageDecrypt` transitions and subsequent `.network` steps, and proves that a
ciphertext on `tr` cannot decrypt under a message key derived from a fresh `randTerm L 32` (`L =
T.length`) DH secret (`not_symDec_ratchet_dhs_fresh`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealRand

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant Traceful ExecTrace ExecTraceTypes TraceEntryHas)
open DY.Libsignal (HwBytes)
open DY.X25519 (agree)
open DY.Libsignal.TripleRatchet
  (SessionInfo TRState TREvent TRSignalMsg parseTrSignalMsg
   hmac createChain kdfCk trMsgKeys)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost Step ConcretizedTerm
   node concretizeConcat concretizeDh concretizeKdf concretizeSym concretizeTrWire
   concretizeAll gamma' randTerm runSteps StepsWF)
open Symbolic.Swarm.CREF (bks_stored_of_getLocalState rpkT_at?_of_getMessageSentAt at?_append_length)
open Symbolic.Swarm.CREF.TR.RecvDec
  (at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
   trDhRatchetState decRatchetPreTr logSkippedKeysTr decTailTr)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
  (RandAt MemoRandAt TermRandAt StEntry TREntry
   termRandAt_dhPk_pack termRandAt_spqrRecv attackerKnows_termRandAt
   TraceEntriesRand traceEntriesRand_at?_net traceEntriesRand_at?_st)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (traceEntriesRand_of_reachable gamma'_randTerm_32)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (lt_of_randAt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace (preCond_of_stepIn)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv (DecryptRatchetWitness)

/-- Every base attacker-known term and every network message on `tr` draws only `Random` subterms
recorded at indices `< T.length` (`RandAt T`). -/
def NetRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → TermRandAt i S g T b) ∧
  (∀ j (e : DY.Network.ExecEntryT),
    (tr.at? j : Option DY.Network.ExecEntryT) = some e → TermRandAt i S g T e.msg)

private theorem memoRandAt_node_local {tr : ExecTrace} {v : HwBytes} {self sh : DY.Bytes}
    {cs : List ConcretizedTerm} (hself : self.view? DY.Random.Random = none) :
    MemoRandAt tr (node v self sh cs) ↔ ∀ c ∈ cs, MemoRandAt tr c := by
  refine ⟨fun h c hc t sh' v' r hm hv =>
    h t sh' v' r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hm⟩)) hv,
    fun h t sh' v' r hm hv => ?_⟩
  rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | hm'
  · rw [hself] at hv; cases hv
  · obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hm'; exact h c hc t sh' v' r hcm hv

section UnsealedRandInv
unseal DY.Bytes

private theorem rec_eq_concretizeAll_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (concretizeAll i S g) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [concretizeAll,
        DY.Libsignal.Composed.Refinement.allFuns,
        DY.Libsignal.Composed.Refinement.litFuns,
        DY.Libsignal.Composed.Refinement.concatFuns,
        DY.Libsignal.Composed.Refinement.dhFuns,
        DY.Libsignal.Composed.Refinement.kdfFuns,
        DY.Libsignal.Composed.Refinement.symFuns,
        DY.Libsignal.Composed.Refinement.truncFuns,
        DY.Libsignal.Composed.Refinement.x25519Funs,
        DY.Libsignal.Composed.Refinement.kemFuns,
        DY.Libsignal.Composed.Refinement.sigFuns,
        DY.Libsignal.Composed.Refinement.spqrFuns,
        DY.Libsignal.Composed.Refinement.trWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    DY.Bytes.rec (concretizeAll i S g) (DY.BytesView.pack x) =
      pf x (fun y _ => DY.Bytes.rec (concretizeAll i S g) y) := by
  have := hsub
  exact DY.Bytes.rec_eq pf (concretizeAll i S g) x

private theorem termRandAt_concat_pack_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (x : DY.Concat.Concat.SubF DY.Bytes) :
    TermRandAt i S g tr x.pack ↔ TermRandAt i S g tr x.lhs ∧ TermRandAt i S g tr x.rhs := by
  unfold TermRandAt gamma'
  rw [rec_eq_concretizeAll_local i S g concretizeConcat x]
  dsimp only [concretizeConcat]
  rw [memoRandAt_node_local (DY.BytesView.view?_pack_eq_none DY.Random.Random x)]
  simp

private theorem termRandAt_dh_pack_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    TermRandAt i S g tr x.pack ↔ TermRandAt i S g tr x.pk ∧ TermRandAt i S g tr x.sk := by
  unfold TermRandAt gamma'
  rw [rec_eq_concretizeAll_local i S g (concretizeDh i) x]
  dsimp only [concretizeDh]
  rw [memoRandAt_node_local (DY.BytesView.view?_pack_eq_none DY.Random.Random x)]
  simp

private theorem termRandAt_kdf_pack_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    TermRandAt i S g tr x.pack ↔ TermRandAt i S g tr x.salt ∧ TermRandAt i S g tr x.ikm := by
  unfold TermRandAt gamma'
  rw [rec_eq_concretizeAll_local i S g (concretizeKdf i) x]
  dsimp only [concretizeKdf]
  rw [memoRandAt_node_local (DY.BytesView.view?_pack_eq_none DY.Random.Random x)]
  simp

private theorem termRandAt_sym_pack_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    TermRandAt i S g tr x.pack ↔
      TermRandAt i S g tr x.key ∧ TermRandAt i S g tr x.iv ∧ TermRandAt i S g tr x.msg := by
  unfold TermRandAt gamma'
  rw [rec_eq_concretizeAll_local i S g (concretizeSym i) x]
  dsimp only [concretizeSym]
  rw [memoRandAt_node_local (DY.BytesView.view?_pack_eq_none DY.Random.Random x)]
  simp

private theorem termRandAt_trWire_pack_local (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    TermRandAt i S g tr x.pack ↔
      TermRandAt i S g tr x.senderRatchetKey ∧
      TermRandAt i S g tr x.ciphertext ∧
      TermRandAt i S g tr x.pqRatchet := by
  unfold TermRandAt gamma'
  rw [rec_eq_concretizeAll_local i S g (concretizeTrWire g) x]
  dsimp only [concretizeTrWire]
  rw [memoRandAt_node_local (DY.BytesView.view?_pack_eq_none DY.Random.Random x)]
  simp

private theorem randAt_of_termRandAt_rand32 {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T : ExecTrace} {ts : Nat} (h : TermRandAt i S g T (randTerm ts 32)) :
    RandAt T ts 32 := by
  have hmem : (randTerm ts 32, randTerm ts 32, g.σ ts 32) ∈ (gamma' i S g (randTerm ts 32)).memo := by
    rw [(gamma'_randTerm_32 i S g ts).1]
    exact List.mem_singleton_self _
  have hview : (randTerm ts 32).view? DY.Random.Random =
      some ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes) :=
    DY.BytesView.view_pack ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes)
  exact h _ _ _ ⟨ts, 32⟩ hmem hview

end UnsealedRandInv

private theorem termRandAt_parseTrSignalMsg_fields {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : TermRandAt i S g T t) (hp : parseTrSignalMsg t = some msg) :
    TermRandAt i S g T msg.ciphertext ∧ TermRandAt i S g T msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  simp only [bind, Option.bind] at hp
  split at hp <;> try cases hp
  next p hsp =>
    rcases p with ⟨wire, mac⟩
    rw [← DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp] at ht
    obtain ⟨hw, _⟩ := (termRandAt_concat_pack_local i S g T ⟨wire, mac⟩).mp ht
    dsimp only at hp
    split at hp <;> try cases hp
    next x hx =>
      have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hx
      rw [hx] at hpv
      rw [← hpv] at hw
      have h3 := (termRandAt_trWire_pack_local i S g T x).mp hw
      exact ⟨h3.2.1, h3.2.2⟩

private theorem termRandAt_sk_of_agree {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T : ExecTrace} {pk sk : DY.Bytes}
    (h : TermRandAt i S g T (agree pk sk)) :
    TermRandAt i S g T sk := by
  unfold agree at h
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh] at h
  split at h
  · split at h
    · exact ((termRandAt_dh_pack_local i S g T _).mp h).2
    · exact (termRandAt_dhPk_pack i S g T ⟨sk⟩).mp ((termRandAt_dh_pack_local i S g T _).mp h).1
  · exact ((termRandAt_dh_pack_local i S g T _).mp h).2

private theorem netRandAt_of_traceEntriesRand {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} (htr : TraceEntriesRand i S g T tr) :
    NetRandAt i S g T tr :=
  ⟨htr.1, fun _ _ h => traceEntriesRand_at?_net htr h⟩

private theorem at?_append_nonNet {E : Type} [ExecTraceTypes.Has E] {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T tr : ExecTrace} (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Network.ExecEntryT) = none)
    (hnet : ∀ j (en : DY.Network.ExecEntryT),
      (tr.at? j : Option DY.Network.ExecEntryT) = some en → TermRandAt i S g T en.msg) :
    ∀ j (en : DY.Network.ExecEntryT),
      ((tr.append e).at? j : Option DY.Network.ExecEntryT) = some en → TermRandAt i S g T en.msg := by
  intro j en hat
  rw [at?_append_non_entry _ _ hnone] at hat
  exact hnet j en hat

private theorem netRandAt_append_net {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} {msg : DY.Bytes}
    (hn : NetRandAt i S g T tr) (hm : TermRandAt i S g T msg) :
    NetRandAt i S g T (tr.append (⟨msg⟩ : DY.Network.ExecEntryT)) := by
  refine ⟨fun b hb => ?_, fun j en hat => ?_⟩
  · rw [DY.Trace.append_eq_1,
        DY.Trace.BaseAttackerKnows_eq_2] at hb
    rcases hb with h0 | hb'
    · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
          DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
          (TraceEntryHas.inj (DY.Network.ExecEntryT.mk msg) : ExecTrace.Entry) b).trans
        (DY.Network.baseAttackerKnowledge_attackerKnows tr
          (DY.Network.ExecEntryT.mk msg) b)
      exact (Eq.mp h1 h0) ▸ hm
    · exact hn.1 b hb'
  · by_cases hlt : j < tr.length
    · rw [at?_append_of_lt _ _ hlt] at hat
      exact hn.2 j en hat
    · by_cases heq : j = tr.length
      · subst heq
        rw [at?_append_length] at hat
        injection hat with he
        subst he
        exact hm
      · rw [at?_eq_none_of_le (tr.append (⟨msg⟩ : DY.Network.ExecEntryT))
            (by simp only [DY.Trace.append_eq_1,
                  DY.Trace.length_eq_2]; omega)] at hat
        cases hat

private theorem netRandAt_append_rnd {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} (n : Nat) (hn : NetRandAt i S g T tr) :
    NetRandAt i S g T (tr.append (⟨n⟩ : DY.Random.ExecEntryT)) := by
  refine ⟨fun b hb => ?_, at?_append_nonNet (⟨n⟩ : DY.Random.ExecEntryT) rfl hn.2⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
        (TraceEntryHas.inj (DY.Random.ExecEntryT.mk n) : ExecTrace.Entry) b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr
        (DY.Random.ExecEntryT.mk n) b)
    exact False.elim (Eq.mp h1 h0)
  · exact hn.1 b hb'

private theorem netRandAt_append_trev {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} (ev : TREvent) (hn : NetRandAt i S g T tr) :
    NetRandAt i S g T (tr.append (⟨ev⟩ : TREntry)) := by
  refine ⟨fun b hb => ?_, at?_append_nonNet (⟨ev⟩ : TREntry) rfl hn.2⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
        (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact hn.1 b hb'

private theorem netRandAt_append_trst {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} (p : Participant) (st : TRState) (hn : NetRandAt i S g T tr) :
    NetRandAt i S g T (tr.append (⟨⟨p, st⟩⟩ : StEntry)) := by
  refine ⟨fun b hb => ?_, at?_append_nonNet (⟨⟨p, st⟩⟩ : StEntry) rfl hn.2⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : StEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
          DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
        (DY.SubBaseAttackerKnowledge.combine_attackerKnows
          (DY.PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal TRState)
          tr e.entry b)).trans
        (DY.SubBaseAttackerKnowledge.combine_attackerKnows
          (DY.PersistentLocalState.State.baseAttackerKnowledge.internal TRState)
          tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (DY.PersistentLocalState.LocalState TRState) tr ⟨⟨p, st⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact hn.1 b hb'

private theorem netRandAt_logSkippedKeysTr {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T : ExecTrace} (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat) {tr : ExecTrace},
      NetRandAt i S g T tr →
      NetRandAt i S g T (logSkippedKeysTr s pk rIdx src ck n k tr)
  | _, _, 0, _, hn => hn
  | ck, n, k + 1, _, hn =>
    netRandAt_logSkippedKeysTr s pk rIdx src (kdfCk ck).1 (n + 1) k
      (netRandAt_append_trev _ hn)

theorem netRandAt_decTailTr_ratchet {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqr : UInt32}
    {tr : ExecTrace} {st : TRState}
    (hreach : tr.Reachable reachability)
    (hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (w : DecryptRatchetWitness me stateIdx msgIdx pqIdx spqr tr st) :
    let st1 := (trDhRatchetState st w.msg.ratchetKey tr.length).1
    let c := (trDhRatchetState st w.msg.ratchetKey tr.length).2
    NetRandAt i S g tr
      (decTailTr (decRatchetPreTr tr me st1 w.msg.ratchetKey w.key) me stateIdx st1 c w.c'
        w.msg.ratchetKey w.seed w.pqSalt w.ptTerm w.spqr' w.msg.counter) := by
  have htr := traceEntriesRand_of_reachable i S g hreach
  have hst_rand := traceEntriesRand_at?_st htr (bks_stored_of_getLocalState hst)
  have ht_rand := traceEntriesRand_at?_net htr (rpkT_at?_of_getMessageSentAt w.hmsg)
  have hpq_rand := (termRandAt_parseTrSignalMsg_fields ht_rand w.hparse).2
  have hspqr_st : TermRandAt i S g tr (trDhRatchetState st w.msg.ratchetKey tr.length).1.spqr :=
    hst_rand.2.2.2.2.2.2.1
  have hkey_rand := (termRandAt_spqrRecv hspqr_st hpq_rand w.hspqr).2
  have hn0 := netRandAt_of_traceEntriesRand htr
  have hn_pre : NetRandAt i S g tr
      (decRatchetPreTr tr me (trDhRatchetState st w.msg.ratchetKey tr.length).1
        w.msg.ratchetKey w.key) := by
    unfold decRatchetPreTr
    exact netRandAt_append_trev _
      (netRandAt_append_trev _
        (netRandAt_append_net (netRandAt_append_rnd 32 hn0) hkey_rand))
  unfold decTailTr
  exact netRandAt_append_trst me _
    (netRandAt_append_trev _
      (netRandAt_append_trev _
        (netRandAt_logSkippedKeysTr _ _ _ _ _ _ _ hn_pre)))

theorem netRandAt_runSteps_network {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T : ExecTrace} :
    ∀ (pre : List Step) {tr : ExecTrace},
      NetRandAt i S g T tr →
      StepsWF pre tr →
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      NetRandAt i S g T (runSteps pre tr)
  | [], _, hn, _, _ => hn
  | x :: xs, tr, hn, hwf, hnet => by
    obtain ⟨msg, rfl⟩ := hnet x List.mem_cons_self
    obtain ⟨hpre, _, hwf_xs⟩ := hwf
    have hkn : msg.AttackerKnows tr := preCond_of_stepIn DY.Network.reachability msg tr hpre
    have hm : TermRandAt i S g T msg := attackerKnows_termRandAt hn.1 hkn
    have hnext : NetRandAt i S g T ((Step.network msg).next tr) := by
      rw [next_network]
      exact netRandAt_append_net hn hm
    exact netRandAt_runSteps_network xs hnext hwf_xs
      (fun y hy => hnet y (List.mem_cons_of_mem _ hy))

theorem not_symDec_ratchet_dhs_fresh {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {T tr : ExecTrace} {L msgIdx : Nat}
    {t rk pqSalt seed ptTerm : DY.Bytes} {msg : TRSignalMsg}
    (hT : T.length = L)
    (hnet : NetRandAt i S g T tr)
    (hmsg : tr.getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg)
    (hseed : seed = (kdfCk (createChain rk msg.ratchetKey (randTerm L 32)).2).2)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    False := by
  have ht : TermRandAt i S g T t := hnet.2 msgIdx ⟨t⟩ (rpkT_at?_of_getMessageSentAt hmsg)
  have hct : TermRandAt i S g T msg.ciphertext := (termRandAt_parseTrSignalMsg_fields ht hparse).1
  rw [DY.SymEnc.symDec_eq_some _ _ _ _ hdec] at hct
  have hck : TermRandAt i S g T (trMsgKeys pqSalt seed).cipherKey :=
    ((termRandAt_sym_pack_local i S g T ⟨_, _, _⟩).mp hct).1
  have hprk : TermRandAt i S g T (hmac pqSalt seed) :=
    ((termRandAt_kdf_pack_local i S g T ⟨_, _⟩).mp hck).1
  have hs : TermRandAt i S g T seed :=
    ((termRandAt_kdf_pack_local i S g T ⟨_, _⟩).mp hprk).2
  rw [hseed] at hs
  have hcc : TermRandAt i S g T (createChain rk msg.ratchetKey (randTerm L 32)).2 :=
    ((termRandAt_kdf_pack_local i S g T ⟨_, _⟩).mp hs).1
  have hrk_prk : TermRandAt i S g T (hmac rk (agree msg.ratchetKey (randTerm L 32))) :=
    ((termRandAt_kdf_pack_local i S g T ⟨_, _⟩).mp hcc).1
  have hag : TermRandAt i S g T (agree msg.ratchetKey (randTerm L 32)) :=
    ((termRandAt_kdf_pack_local i S g T ⟨_, _⟩).mp hrk_prk).2
  have hdhs : TermRandAt i S g T (randTerm L 32) := termRandAt_sk_of_agree hag
  have hrnd : RandAt T L 32 := randAt_of_termRandAt_rand32 hdhs
  have hlt : L < T.length := lt_of_randAt hrnd
  omega

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealRand
