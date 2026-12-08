/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTightClosed -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompLineage
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Reachable-Trace Attacker-Knowledge Closure (`TightClosedInv` / `CompClosedInv`)

Defines the parametric trace invariant `TightClosedInv MsgEnc` pairing `TightClosed` closure of base
network messages and stored SPQR states, proves its preservation across the 22 `MsgEnc`-independent
transitions of `Composed.reachability` once for all monotone `MsgEnc`, and instantiates
`CompClosedInv := TightClosedInv MsgEncRandAt`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain KeyComponent createChain kdfCk
  findRecvChain setRecvChain recvChainFor consumeMessageKey x25519LowOrder maxReceiverChains
  computeMac)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles guardTrace opkUsedB registerIdentity registerCorruptIdentity genSignedPrekey
  genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH
  breakKEM invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg trMsgKeys spqrA2B parseTrSignalMsg
  receiveSignalMsg ensureReceiverChain dhRatchetStep verifyMacAndDecrypt logSkippedKeys
  logMessageKeyAndStore messageEncrypt messageEncryptAbort messageDecrypt messageDecryptSkipped
  exposeKey exposeSpqr exposeSkipped traceLength)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH

open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_logEvent_bind_snd run_sendMessage_bind_snd
  run_sendMessage_snd)

/-! ## Parametric `TightClosedInv` and Single-Entry Preservation -/

/-- Parametric trace invariant asserting `TightClosed (StructuredExposure MsgEnc tr)` for every
base attacker-known message and every stored `TRState.spqr` state. -/
structure TightClosedInv (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) : Prop where
  baseClosed : ∀ b, tr.BaseAttackerKnows b → TightClosed (StructuredExposure MsgEnc tr) b
  spqrClosed : ∀ me st idx, TRStoredAt tr me st idx → TightClosed (StructuredExposure MsgEnc tr) st.spqr

theorem tightClosedInv_nil (MsgEnc : ExecTrace → Bytes → Prop) : TightClosedInv MsgEnc Trace.nil :=
  { baseClosed := fun _ h => False.elim ((DY.Trace.BaseAttackerKnows_eq_1 _).mp h)
    spqrClosed := fun _ _ idx h => by simp [TRStoredAt, Trace.at?, DY.Trace.length_eq_1] at h }

theorem TightClosedInv.of_attackerKnows {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    (hc : TightClosedInv MsgEnc tr) {b : Bytes} (hk : b.AttackerKnows tr) :
    TightClosed (StructuredExposure MsgEnc tr) b :=
  TightClosed.of_attackerKnows (isAtomic_structuredExposure MsgEnc tr) hc.baseClosed hk

private theorem tight_mono {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes} (h : TightClosed (StructuredExposure MsgEnc tr) b) :
    TightClosed (StructuredExposure MsgEnc tr') b :=
  TightClosed.mono_pred (fun _ => StructuredExposure.mono hM hle) h

private theorem TightClosedInv.append_inert {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → tr.BaseAttackerKnows b)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.TRStEntry) = none)
    (hc : TightClosedInv MsgEnc tr) : TightClosedInv MsgEnc (tr.append e) :=
  ⟨fun b hb => tight_mono hM (Trace.append_le tr e) (hc.baseClosed b (hbase b hb)),
   fun me st idx hst => tight_mono hM (Trace.append_le tr e)
     (hc.spqrClosed me st idx (CompPresBob.trStoredAt_append_other hnone hst))⟩

theorem TightClosedInv.append_rnd {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (n : Nat) :
    TightClosedInv MsgEnc (tr.append (RndE n)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_rnd tr n b).mp) rfl

theorem TightClosedInv.append_ev {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : PQXDHEvent) :
    TightClosedInv MsgEnc (tr.append (EvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_pqEv tr ev b).mp) rfl

theorem TightClosedInv.append_trEv {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : TREvent) :
    TightClosedInv MsgEnc (tr.append (TREvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_trEv tr ev b).mp) rfl

theorem TightClosedInv.append_cEv {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : ComposedEvent) :
    TightClosedInv MsgEnc (tr.append (CEvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_cEv tr ev b).mp) rfl

theorem TightClosedInv.append_st {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (me : Participant) (st : PQXDHState) :
    TightClosedInv MsgEnc (tr.append (StE me st)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_pqSt tr me st b).mp) rfl

theorem TightClosedInv.append_net {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) {msg : Bytes}
    (hmsg : TightClosed (StructuredExposure MsgEnc (tr.append (NetE msg))) msg) :
    TightClosedInv MsgEnc (tr.append (NetE msg)) :=
  ⟨fun b hb => ((CompTrace.baseAttackerKnows_append_net tr msg b).mp hb).elim
     (fun h => h ▸ hmsg) (fun hb' => tight_mono hM (Trace.append_le tr _) (hc.baseClosed b hb')),
   fun me st idx hst => tight_mono hM (Trace.append_le tr _)
     (hc.spqrClosed me st idx (CompPresBob.trStoredAt_append_other rfl hst))⟩

theorem TightClosedInv.append_net_of_closed {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) {msg : Bytes}
    (hmsg : TightClosed (StructuredExposure MsgEnc tr) msg) :
    TightClosedInv MsgEnc (tr.append (NetE msg)) :=
  hc.append_net hM (tight_mono hM (Trace.append_le tr _) hmsg)

theorem TightClosedInv.append_net_rnd {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (t n : Nat) :
    TightClosedInv MsgEnc (tr.append (NetE (mkRand t n))) :=
  hc.append_net hM (.exposed (.rand (.inl (Bytes.AttackerKnows.prove_from_base _ _
    ((CompTrace.baseAttackerKnows_append_net tr (mkRand t n) (mkRand t n)).mpr (.inl rfl))))))

theorem TightClosedInv.append_trSt_at {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) {me : Participant} {st : TRState}
    (hspqr : TightClosed (StructuredExposure MsgEnc (tr.append (TRStE me st))) st.spqr) :
    TightClosedInv MsgEnc (tr.append (TRStE me st)) :=
  ⟨fun b hb => tight_mono hM (Trace.append_le tr _)
     (hc.baseClosed b ((CompTrace.baseAttackerKnows_append_trSt tr me st b).mp hb)),
   fun me' st' idx hst => (CompPresBob.trStoredAt_append_same hst).elim
     (fun ⟨_, hst'⟩ => tight_mono hM (Trace.append_le tr _) (hc.spqrClosed me' st' idx hst'))
     (fun ⟨_, _, h⟩ => h ▸ hspqr)⟩

theorem TightClosedInv.append_trSt {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) {me : Participant} {st : TRState}
    (hspqr : TightClosed (StructuredExposure MsgEnc tr) st.spqr) :
    TightClosedInv MsgEnc (tr.append (TRStE me st)) :=
  hc.append_trSt_at hM (tight_mono hM (Trace.append_le tr _) hspqr)

theorem TightClosedInv.logSkippedKeys_preserves {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b) (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) (tr : ExecTrace), TightClosedInv MsgEnc tr →
      TightClosedInv MsgEnc ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val
  | 0, _, _, _, hc => by rw [DY.Traceful.run_eq_1]; exact hc
  | k + 1, ck, n, tr, hc => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [run_logEvent_bind_snd (Ev := TREvent)]
    exact TightClosedInv.logSkippedKeys_preserves hM s pk rIdx src k (kdfCk ck).1 (n + 1) _ (hc.append_trEv hM _)

theorem TightClosedInv.append_logMessageKeyAndStore {MsgEnc : ExecTrace → Bytes → Prop}
    (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (me : Participant) (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes)
    (n : UInt32) (rIdx prev : Nat) (st : TRState) (hspqr : TightClosed (StructuredExposure MsgEnc tr) st.spqr) :
    TightClosedInv MsgEnc ((logMessageKeyAndStore me s dir seed pqSalt n rIdx prev st).run tr).2.val := by
  rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logMessageKeyAndStore_snd]
  exact (hc.append_trEv hM _).append_trSt hM (tight_mono hM (Trace.append_le tr _) hspqr)

/-! ## Shared Preservation Across the 22 `MsgEnc`-Independent Transitions -/

section SharedPreservation

variable {MsgEnc : ExecTrace → Bytes → Prop}

theorem tight_receiveSignalMsg_at {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) {α : Type}
    (msgIdx : Nat) {f : TRSignalMsg → Traceful α}
    (hf : ∀ msg, TightClosed (StructuredExposure MsgEnc tr) msg.pqRatchet →
      TightClosedInv MsgEnc ((f msg).run tr).2.val) :
    TightClosedInv MsgEnc (((receiveSignalMsg msgIdx >>= f).run tr).2.val) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg; rw [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at msgIdx tr hc fun raw _ hraw => ?_
  rcases hparse : parseTrSignalMsg raw with _ | msg
  · rw [DY.Traceful.run_eq_1]; exact hc
  · dsimp only [MonadLiftT.monadLift, MonadLift.monadLift]; rw [CompTrace.run_bind_assoc_snd]
    refine CompTrace.bind_guardP_at _ tr hc fun _ => ?_
    exact hf msg (TightClosed.parseTrSignalMsg_pqRatchet (isAtomic_structuredExposure MsgEnc tr)
      (hc.of_attackerKnows hraw) hparse)

variable (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
include hM

local macro "tight_run_simp" : tactic =>
  `(tactic| simp only [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1, DY.Libsignal.TripleRatchet.traceLength,
    DY.Random.genRand_eq_1, DY.ProtocolEvent.logEvent_eq_1, DY.Network.sendMessage_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1])

theorem tight_preserves_net (msg : Bytes) (tr : ExecTrace) (hPre : msg.AttackerKnows tr)
    (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((Network.sendMessage msg).run tr).2.val := by
  rw [run_sendMessage_snd]
  exact hc.append_net_of_closed hM (hc.of_attackerKnows hPre)

theorem tight_preserves_registerIdentity (p : Participant) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((registerIdentity p).run tr).2.val := by
  unfold registerIdentity; refine bind_guardOnTrace_at _ tr hc fun _ => ?_; tight_run_simp
  exact ((((hc.append_rnd hM 32).append_ev hM _).append_net_of_closed hM
    (.dhPkRand ⟨tr.length, 32, rfl⟩)).append_net_of_closed hM (.vk _)).append_st hM p _

theorem tight_preserves_registerCorruptIdentity (p : Participant) (skIdx : Nat) (tr : ExecTrace)
    (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((registerCorruptIdentity p skIdx).run tr).2.val := by
  unfold registerCorruptIdentity; refine bind_guardOnTrace_at _ tr hc fun _ => ?_
  refine bind_receiveMessage_at skIdx tr hc fun _ _ _ => ?_; tight_run_simp
  exact (hc.append_ev hM _).append_ev hM _

theorem tight_preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) (tr : ExecTrace)
    (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((genSignedPrekey b idStateIdx).run tr).2.val := by
  unfold genSignedPrekey; refine bind_getKey_at b idStateIdx .identity tr hc fun _ _ => ?_; tight_run_simp
  exact (((((hc.append_rnd hM 32).append_rnd hM 64).append_ev hM _).append_st hM b _).append_net_of_closed hM
    (.dhPkRand ⟨tr.length, 32, rfl⟩)).append_net_of_closed hM (.sign _ _ _)

theorem tight_preserves_genPQPrekey (b : Participant) (idStateIdx : Nat) (tr : ExecTrace)
    (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((genPQPrekey b idStateIdx).run tr).2.val := by
  unfold genPQPrekey; refine bind_getKey_at b idStateIdx .identity tr hc fun _ _ => ?_; tight_run_simp
  exact (((((hc.append_rnd hM 64).append_rnd hM 64).append_ev hM _).append_st hM b _).append_net_of_closed hM
    (.kemPkRand ⟨tr.length, 64, rfl⟩)).append_net_of_closed hM (.sign _ _ _)

theorem tight_preserves_genOneTimePrekey (b : Participant) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((genOneTimePrekey b).run tr).2.val := by
  unfold genOneTimePrekey; tight_run_simp
  exact (((hc.append_rnd hM 32).append_ev hM _).append_st hM b _).append_net_of_closed hM
    (.dhPkRand ⟨tr.length, 32, rfl⟩)

theorem tight_preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val := by
  sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hc (hc.append_rnd hM 32)
    fun ikA ikBPk _ spkPk _ pqPk _ opk _ _ _ _ _ _ _ => ?_
  tight_run_simp
  exact (((((((hc.append_rnd hM 32).append_rnd hM 32).append_rnd hM 32).append_net_of_closed hM
    (.dhPkRand ⟨tr.length, 32, rfl⟩)).append_net_of_closed hM
    (.kemEncap pqPk (rnd (tr.length + 1) 32))).append_ev hM _).append_trEv hM _).append_cEv hM _
    |>.append_trSt hM (.spqrInit (.exposed .pqr) (.literal _))

theorem tight_bobStart_commit {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (b a : Participant) (sB sS sQ : Bytes) (o : Option Bytes) (ikA ek ct : Bytes)
    (keys : HandshakeKeys) (msg : TRSignalMsg) (dhs spqr' seed pqSalt m : Bytes) (c' : RecvChain)
    (hspqr : TightClosed (StructuredExposure MsgEnc tr) spqr') :
    let st := CompPresBob.bobRatchetedSt a (DiffieHellman.dhPk sB) ikA keys sS msg.ratchetKey dhs
    let c := CompPresBob.bobRatchetedChain keys msg.ratchetKey sS
    TightClosedInv MsgEnc (((do
      let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
      ProtocolEvent.logEvent (PQXDHEvent.BobDone b a (DiffieHellman.dhPk sB) ikA
        (DiffieHellman.dhPk sS) (PQKem.kemPk sQ) (o.map DiffieHellman.dhPk) ek ct keys)
      if true then
        ProtocolEvent.logEvent (TREvent.DHRatchet b st.peer msg.ratchetKey (DiffieHellman.dhPk st.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
      ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
      let skipped := msg.counter.toNat - c.index.toNat
      let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
      DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt
        msg.counter c.rIdx childIdx
        { st with recv := setRecvChain st.recv c', spqr := spqr' }).run tr).2.val) := by
  intro st c
  have h_tl : ∀ {α : Type} (f : Nat → Traceful α) (t : ExecTrace),
      ((DY.Libsignal.TripleRatchet.traceLength >>= f).run t).2.val = ((f t.length).run t).2.val :=
    fun f t => by unfold DY.Libsignal.TripleRatchet.traceLength; rw [Traceful.run_bind, Traceful.run_mk]
  simp only [↓reduceIte, h_tl, run_logEvent_bind_snd]
  let tr₁ := tr.append (EvE (.BobDone b a (DiffieHellman.dhPk sB) ikA
    (DiffieHellman.dhPk sS) (PQKem.kemPk sQ) (o.map DiffieHellman.dhPk) ek ct keys))
  let tr₂ := tr₁.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (DiffieHellman.dhPk st.dhs)))
  let tr₃ := tr₂.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
  let tr₄ := tr₃.append (CEvE (.HandshakeSession (st.sessionInfo b) tr.length))
  have hc₄ : TightClosedInv MsgEnc tr₄ := (((hc.append_ev hM _).append_trEv hM _).append_trEv hM _).append_cEv hM _
  have hle₀₄ : tr ≤ tr₄ := Trace.le_trans _ _ _ (Trace.append_le tr _)
    (Trace.le_trans _ _ _ (Trace.append_le tr₁ _) (Trace.le_trans _ _ _ (Trace.append_le tr₂ _) (Trace.append_le tr₃ _)))
  let skipped := msg.counter.toNat - c.index.toNat
  let childIdx := tr₄.length + skipped + 2
  let skipAct := DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
  let restAct : Unit → Traceful Nat := fun _ => do
    ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
    DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt
      msg.counter c.rIdx childIdx { st with recv := setRecvChain st.recv c', spqr := spqr' }
  change TightClosedInv MsgEnc (((skipAct >>= restAct).run tr₄).2.val)
  rw [CompPresBob.run_logSkippedKeys_bind_snd]
  let tr₅ := (skipAct.run tr₄).2.val
  have hle₄₅ : tr₄ ≤ tr₅ := (skipAct.run tr₄).2.property
  have hc₅ : TightClosedInv MsgEnc tr₅ :=
    TightClosedInv.logSkippedKeys_preserves hM (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx skipped c.chainKey c.index tr₄ hc₄
  dsimp only [restAct]; rw [run_logEvent_bind_snd (Ev := TREvent)]
  exact (hc₅.append_trEv hM _).append_logMessageKeyAndStore hM b (st.sessionInfo b) .receiver seed pqSalt
    msg.counter c.rIdx childIdx { st with recv := setRecvChain st.recv c', spqr := spqr' }
    (tight_mono hM (Trace.le_trans _ _ _ hle₀₄ (Trace.le_trans _ _ _ hle₄₅ (Trace.append_le tr₅ _))) hspqr)

theorem tight_preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val := by
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  refine CompTrace.bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr hc
    fun sB sS sQ o ikA _ ek ct _ keys _ _ _ _ _ _ _ _ hbob => ?_
  refine tight_receiveSignalMsg_at hc mh.msg fun msg hpq => ?_; dsimp only
  refine CompPresBob.bind_ensureReceiverChain_bobInitSt
    a (DiffieHellman.dhPk sB) ikA keys sS msg.ratchetKey tr hc fun _ => ?_
  let dhs := rnd tr.length 32
  let st := CompPresBob.bobRatchetedSt a (DiffieHellman.dhPk sB) ikA keys sS msg.ratchetKey dhs
  let c := CompPresBob.bobRatchetedChain keys msg.ratchetKey sS
  let tr₁ := tr.append (RndE 32); have hc₁ : TightClosedInv MsgEnc tr₁ := hc.append_rnd hM 32
  rcases hConsume : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc₁
  · dsimp only
    rcases hSpqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc₁
    · dsimp only; rw [run_sendMessage_bind_snd]
      obtain ⟨_, _, hkeys_eq⟩ := CompPresBob.kemDecap_of_bobAgreement hbob
      have hspqr₁ : TightClosed (StructuredExposure MsgEnc tr₁) spqr' :=
        TightClosed.spqrRecvState_of hSpqr (.spqrInit (by rw [hkeys_eq]; exact .exposed .pqr) (.literal _))
          (tight_mono hM (Trace.append_le tr _) hpq)
      let tr₂ := tr₁.append (NetE key)
      have hc₂ : TightClosedInv MsgEnc tr₂ := hc₁.append_net_of_closed hM (TightClosed.spqrRecvKey_of hSpqr)
      have hspqr₂ : TightClosed (StructuredExposure MsgEnc tr₂) spqr' := tight_mono hM (Trace.append_le tr₁ _) hspqr₁
      refine CompTrace.bind_receiveMessage_at pqIdx tr₂ hc₂ fun pqSalt _ _ => ?_
      refine CompPresBob.bind_verifyMacAndDecrypt_at st msg pqSalt seed tr₂ hc₂ fun m _ => ?_
      cases o with
      | none =>
        dsimp only [Option.map]
        exact tight_bobStart_commit hM hc₂ b a sB sS sQ none ikA ek ct keys msg dhs spqr' seed pqSalt m c' hspqr₂
      | some oSk =>
        dsimp only [Option.map]
        refine bind_guardOnTrace_at (!opkUsedB · b (DiffieHellman.dhPk oSk)) tr₂ hc₂ fun _ => ?_
        rw [run_logEvent_bind_snd (Ev := PQXDHEvent)]
        exact tight_bobStart_commit hM (hc₂.append_ev hM _) b a sB sS sQ (some oSk) ikA ek ct keys msg dhs spqr' seed pqSalt m c'
          (tight_mono hM (Trace.append_le tr₂ _) hspqr₂)

theorem tight_preserves_messageEncryptAbort (me : Participant) (stateIdx : Nat) (tr : ExecTrace)
    (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((messageEncryptAbort me stateIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro _ _
  rw [CompTrace.run_genRand_bind_snd, Traceful.run_failure]; exact hc.append_rnd hM 32

theorem tight_preserves_messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro st hst
  have hspqr0 := hc.spqrClosed me st stateIdx hst
  apply tight_receiveSignalMsg_at hc msgIdx; intro msg hpq_closed
  apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_getEntry_at (E := CompTrace.TREntry) skippedKeyEventIdx tr hc
  intro e _; rcases e with ⟨ev⟩; cases ev with
  | SkippedKeyStored s pk n seed rIdx sourceStateIdx =>
    dsimp only; apply CompTrace.bind_guardP_at _ tr hc; intro _
    apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_guardTrace_at _ tr hc; intro _
    rcases hspqr_recv : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc
    · dsimp only; rw [run_sendMessage_bind_snd]
      let tr1 := tr.append (NetE key)
      have hc1 : TightClosedInv MsgEnc tr1 := hc.append_net_of_closed hM (TightClosed.spqrRecvKey_of hspqr_recv)
      apply CompTrace.bind_receiveMessage_at pqIdx tr1 hc1; intro pqSalt _ _
      apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_verifyMacAndDecrypt_at st msg pqSalt seed tr1 hc1; intro m
      rw [run_logEvent_bind_snd (Ev := TREvent), run_logEvent_bind_snd (Ev := TREvent)]
      have hle03 : tr ≤ (tr1.append (TREvE (TREvent.SkippedKeyUsed s skippedKeyEventIdx))).append (TREvE (TREvent.Received me st.peer pk n m)) :=
        Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le tr _) (Trace.append_le tr1 _)) (Trace.append_le _ _)
      exact ((hc1.append_trEv hM _).append_trEv hM _).append_logMessageKeyAndStore hM me s .receiver seed pqSalt n rIdx stateIdx
        { st with spqr := spqr' } (tight_mono hM hle03 (TightClosed.spqrRecvState_of hspqr_recv hspqr0 hpq_closed))
  | _ => dsimp only; rw [DY.Traceful.run_eq_1]; exact hc

private theorem tight_decrypt_tail {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (me : Participant) (stateIdx pqIdx : Nat) (spqrMsgIdx : UInt32)
    (st1 : TRState) (c c' : RecvChain) (didRatchet : Bool) (msg : TRSignalMsg)
    (seed spqr' key : Bytes) (hspqr_recv : Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hspqr1 : TightClosed (StructuredExposure MsgEnc tr) st1.spqr)
    (hpq1 : TightClosed (StructuredExposure MsgEnc tr) msg.pqRatchet) :
    TightClosedInv MsgEnc ((do
      let _ ← Network.sendMessage key
      let pqSalt ← Network.receiveMessage pqIdx
      let m ← verifyMacAndDecrypt st1 msg pqSalt seed
      if didRatchet then
        ProtocolEvent.logEvent (TREvent.DHRatchet me st1.peer msg.ratchetKey (DiffieHellman.dhPk st1.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2))
      logSkippedKeys (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx c.chainKey c.index
        (msg.counter.toNat - c.index.toNat)
      ProtocolEvent.logEvent (TREvent.Received me st1.peer msg.ratchetKey msg.counter m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx
        stateIdx { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }).run tr).2.val := by
  rw [run_sendMessage_bind_snd]
  let tr1 := tr.append (NetE key)
  have hc1 : TightClosedInv MsgEnc tr1 := hc.append_net_of_closed hM (TightClosed.spqrRecvKey_of hspqr_recv)
  apply CompTrace.bind_receiveMessage_at pqIdx tr1 hc1; intro pqSalt _ _
  apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_verifyMacAndDecrypt_at st1 msg pqSalt seed tr1 hc1; intro m
  have hpost : ∀ (trA : ExecTrace), tr ≤ trA → TightClosedInv MsgEnc trA → TightClosedInv MsgEnc ((do
        logSkippedKeys (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx c.chainKey c.index
          (msg.counter.toNat - c.index.toNat)
        ProtocolEvent.logEvent (TREvent.Received me st1.peer msg.ratchetKey msg.counter m)
        logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx
          stateIdx { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }).run trA).2.val := by
    intro trA hleA hcA
    rw [CompTrace.run_bind_snd]
    have hcB := TightClosedInv.logSkippedKeys_preserves hM (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
      (msg.counter.toNat - c.index.toNat) c.chainKey c.index trA hcA
    have hleAB := ((logSkippedKeys (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
      c.chainKey c.index (msg.counter.toNat - c.index.toNat)).run trA).2.property
    rcases hsk : (logSkippedKeys (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
        c.chainKey c.index (msg.counter.toNat - c.index.toNat)).run trA with ⟨_ | u, trB⟩
    · rw [hsk] at hcB; exact hcB
    · rw [hsk] at hcB hleAB; dsimp only
      rw [run_logEvent_bind_snd (Ev := TREvent)]
      have hle0C : tr ≤ trB.val.append (TREvE (TREvent.Received me st1.peer msg.ratchetKey msg.counter m)) :=
        Trace.le_trans _ _ _ hleA (Trace.le_trans _ _ _ hleAB (Trace.append_le trB.val _))
      exact (hcB.append_trEv hM _).append_logMessageKeyAndStore hM me (st1.sessionInfo me) .receiver
        seed pqSalt msg.counter c.rIdx stateIdx { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
        (tight_mono hM hle0C (TightClosed.spqrRecvState_of hspqr_recv hspqr1 hpq1))
  cases didRatchet with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hpost tr1 (Trace.append_le tr _) hc1
  | true =>
    simp only [↓reduceIte]
    rw [run_logEvent_bind_snd (Ev := TREvent), run_logEvent_bind_snd (Ev := TREvent)]
    exact hpost _ (Trace.le_trans _ _ _ (Trace.append_le tr _) (Trace.le_trans _ _ _ (Trace.append_le tr1 _) (Trace.append_le _ _)))
      ((hc1.append_trEv hM _).append_trEv hM _)

theorem tight_preserves_messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr).2.val := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro st hst
  have hspqr0 := hc.spqrClosed me st stateIdx hst
  apply tight_receiveSignalMsg_at hc msgIdx; intro msg hpq_closed
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; unfold recvChainFor
  rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
  · dsimp only
    rcases hlow : x25519LowOrder msg.ratchetKey with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte, DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
      rw [CompTrace.run_bind_assoc_snd, CompTrace.run_bind_assoc_snd]
      apply CompTrace.bind_guardP_at _ tr hc; intro _
      rw [CompTrace.run_bind_assoc_snd, CompTrace.run_genRand_bind_snd,
        CompTrace.run_pure_bind_snd, CompTrace.run_pure_bind_snd]
      let dhs' := rnd tr.length 32
      let rk1 := (createChain st.rk msg.ratchetKey st.dhs).1
      let ckr := (createChain st.rk msg.ratchetKey st.dhs).2
      let rk2 := (createChain rk1 msg.ratchetKey dhs').1
      let cks2 := (createChain rk1 msg.ratchetKey dhs').2
      let c_new : RecvChain := { ratchetKey := msg.ratchetKey, chainKey := ckr, index := 0, rIdx := st.rIdx + 2 }
      let st1 : TRState :=
        { st with rk := rk2, dhs := dhs', cks := cks2, ns := 0,
                  pn := if st.ns = 0 then 0 else st.ns - 1, rIdx := st.rIdx + 2,
                  recv := (st.recv ++ [c_new]).drop ((st.recv.length + 1) - maxReceiverChains) }
      rcases hcons : consumeMessageKey c_new msg.counter with _ | ⟨seed, c'⟩
      · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc.append_rnd hM 32
      · dsimp only
        rcases hspqr_recv : Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc.append_rnd hM 32
        · dsimp only
          exact tight_decrypt_tail hM (hc.append_rnd hM 32) me stateIdx pqIdx spqrMsgIdx st1 c_new c' true msg
            seed spqr' key hspqr_recv (tight_mono hM (Trace.append_le tr _) hspqr0)
            (tight_mono hM (Trace.append_le tr _) hpq_closed)
    · simp only [↓reduceIte]; rw [DY.Traceful.run_eq_1]; exact hc
  · dsimp only; rw [CompTrace.run_pure_bind_snd]; dsimp only
    rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
    · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc
    · dsimp only
      rcases hspqr_recv : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc
      · dsimp only
        exact tight_decrypt_tail hM hc me stateIdx pqIdx spqrMsgIdx st c c' false msg
          seed spqr' key hspqr_recv hspqr0 hpq_closed

theorem tight_preserves_exposeSpqr (me : Participant) (stateIdx : Nat)
    (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((exposeSpqr me stateIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeSpqr
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro st hst
  rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
  exact (hc.append_trEv hM _).append_net_of_closed hM (tight_mono hM (Trace.append_le tr _) (hc.spqrClosed me st stateIdx hst))

theorem tight_preserves_exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((exposeKey me stateIdx k).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro st hst
  obtain ⟨_, keys, _, hkeys, _, hdhs, _, hrk, hcks, hrecv⟩ := hinv.trStOK me st stateIdx hst
  cases k with
  | rk =>
    dsimp only
    rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
    exact (hc.append_trEv hM _).append_net_of_closed hM (.exposed (.exposedRK hrk (CompTrace.eventLogged_here tr _)))
  | dhs =>
    dsimp only
    rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
    have hc1 := hc.append_trEv hM (TREvent.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)
    rcases hdhs with ⟨t, hdhs_eq, _⟩ | ⟨t, _, hdhs_eq, _, _⟩
    · rw [hdhs_eq] at hc1 ⊢; exact hc1.append_net_rnd hM (t + 2) 32
    · rw [hdhs_eq] at hc1 ⊢; exact hc1.append_net_rnd hM t 32
  | cks =>
    dsimp only
    rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
    obtain ⟨rkChain, pk, sk, n, _, hcks_eq⟩ := hcks
    exact (hc.append_trEv hM _).append_net_of_closed hM
      (.exposed (.exposedCKs (hcks_eq ▸ isScheduleKey_chainKeyAt_createChain_snd rkChain pk sk n)
        (CompTrace.eventLogged_here tr _)))
  | ckr pk =>
    dsimp only
    rcases hfind : findRecvChain st.recv pk with _ | c
    · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc
    · dsimp only
      have hc_mem := Symbolic.Swarm.COMPOSED.CompPresTRExp.findRecvChain_mem hfind
      rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
      exact (hc.append_trEv hM _).append_net_of_closed hM
        (.exposed (.exposedCKr (isScheduleKey_of_recvChainInv hinv hkeys (hrecv c hc_mem))
          (CompTrace.eventLogged_here tr _)))

theorem tight_preserves_exposeSkipped (skippedKeyEventIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((exposeSkipped skippedKeyEventIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_getEntry_at (E := CompTrace.TREntry) skippedKeyEventIdx tr hc
  intro e he; rcases e with ⟨ev⟩; cases ev with
  | SkippedKeyStored s pk n seed rIdx src =>
    dsimp only
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK s pk n seed rIdx src skippedKeyEventIdx
      ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he)
    apply Symbolic.Swarm.COMPOSED.CompPresTRExp.bind_guardTrace_at _ tr hc; intro _
    rw [run_logEvent_bind_snd (Ev := TREvent), run_sendMessage_snd]
    have hseed_shape : ∃ c, seed = (kdfCk c).2 := by
      rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    exact (hc.append_trEv hM _).append_net_of_closed hM (.exposed (.exposedMK hseed_shape (CompTrace.eventLogged_here tr _)))
  | _ => dsimp only; rw [DY.Traceful.run_eq_1]; exact hc

theorem tight_preserves_compromiseIK (p : Participant) (stateIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((compromiseIK p stateIdx).run tr).2.val := by
  unfold compromiseIK; refine bind_getKey_at p stateIdx .identity tr hc fun sk hst => ?_
  obtain ⟨t, rfl, _, _⟩ := hinv.stOK p { kind := .identity, sk := sk } stateIdx hst
  tight_run_simp; exact (hc.append_ev hM _).append_net_rnd hM t 32

theorem tight_preserves_compromiseSPK (b : Participant) (stateIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((compromiseSPK b stateIdx).run tr).2.val := by
  unfold compromiseSPK; refine bind_getKey_at b stateIdx .signedPrekey tr hc fun sk hst => ?_
  obtain ⟨t, rfl, _, _, _⟩ := hinv.stOK b { kind := .signedPrekey, sk := sk } stateIdx hst
  tight_run_simp; exact (hc.append_ev hM _).append_net_rnd hM t 32

theorem tight_preserves_compromisePQSPK (b : Participant) (stateIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((compromisePQSPK b stateIdx).run tr).2.val := by
  unfold compromisePQSPK; refine bind_getKey_at b stateIdx .pqPrekey tr hc fun sk hst => ?_
  obtain ⟨t, rfl, _, _, _⟩ := hinv.stOK b { kind := .pqPrekey, sk := sk } stateIdx hst
  tight_run_simp; exact (hc.append_ev hM _).append_net_rnd hM t 64

theorem tight_preserves_compromiseOPK (b : Participant) (stateIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((compromiseOPK b stateIdx).run tr).2.val := by
  unfold compromiseOPK; refine bind_getKey_at b stateIdx .oneTimePrekey tr hc fun sk hst => ?_
  refine bind_guardOnTrace_at (fun tr => !opkUsedB tr b (DiffieHellman.dhPk sk)) tr hc fun _ => ?_
  obtain ⟨t, rfl, _, _⟩ := hinv.stOK b { kind := .oneTimePrekey, sk := sk } stateIdx hst
  tight_run_simp; exact (hc.append_ev hM _).append_net_rnd hM t 32

theorem tight_preserves_breakDH (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc (breakDH.run tr).2.val := by
  unfold breakDH; tight_run_simp; exact hc.append_ev hM _

theorem tight_preserves_breakKEM (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc (breakKEM.run tr).2.val := by
  unfold breakKEM; tight_run_simp; exact hc.append_ev hM _

theorem tight_preserves_invertDH (pkIdx : Nat) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((invertDH pkIdx).run tr).2.val := by
  unfold invertDH
  refine Preserves.bind_guardOnTrace DY.Libsignal.PQXDH.brokenDHB (fun tr hc _ => ?_) tr hc
  refine bind_receiveMessage_at pkIdx tr hc fun pk _ hpk => ?_
  have hpk_closed := TightClosed.normalizeX25519Key (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hpk)
  rcases hdh : DY.Libsignal.PQXDH.extractDhSecretKey (X25519.normalizeX25519Key pk) with _ | sk
  · dsimp only; rw [DY.Traceful.run_eq_1]; exact hc
  · dsimp only; rw [run_sendMessage_snd]
    rw [dhSkOf_eq_some hdh] at hpk_closed
    rcases TightClosed.inv_dhPk (fun _ => StructuredExposure.exists_mkRand_or_kdfExtract) hpk_closed with ⟨t, n, rfl⟩ | hsk
    · exact hc.append_net_rnd hM t n
    · exact hc.append_net_of_closed hM hsk

theorem tight_preserves_invertKEM (pkIdx : Nat) (tr : ExecTrace) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((invertKEM pkIdx).run tr).2.val := by
  unfold invertKEM
  refine Preserves.bind_guardOnTrace DY.Libsignal.PQXDH.brokenKEMB (fun tr hc _ => ?_) tr hc
  refine bind_receiveMessage_at pkIdx tr hc fun pk _ hpk => ?_
  have hpk_closed := hc.of_attackerKnows hpk
  rcases hkem : PQKem.invertKemPublicKey pk with _ | sk
  · dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_bind, Traceful.run_mk]; exact hc
  · dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_bind, Traceful.run_mk]; dsimp only
    rw [run_sendMessage_snd]
    rw [kemPkInvert_eq_some hkem] at hpk_closed
    rcases TightClosed.inv_kemPk (fun _ => StructuredExposure.exists_mkRand_or_kdfExtract) hpk_closed with ⟨t, n, rfl⟩ | hsk
    · exact hc.append_net_rnd hM t n
    · exact hc.append_net_of_closed hM hsk

theorem tight_preserves_messageEncrypt_of
    (hCoins : ∀ (me : Participant) (st : TRState) (stateIdx coinsLen : Nat) (pqSalt : Bytes) (tr : ExecTrace),
      let m := mkRand tr.length 32
      let tr1 := tr.append (RndE 32)
      let coins := mkRand tr1.length coinsLen
      let tr2 := tr1.append (RndE coinsLen)
      let tr3 := tr2.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
      let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (DiffieHellman.dhPk st.dhs) st.ns m))
      let tr5 := tr4.append (TREvE (TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx))
      let st' : TRState := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
      MsgEnc (tr5.append (TRStE me st')) coins)
    (hMsg : ∀ (me : Participant) (st : TRState) (stateIdx coinsLen : Nat) (pqSalt : Bytes) (tr : ExecTrace),
      let m := mkRand tr.length 32
      let tr1 := tr.append (RndE 32)
      let coins := mkRand tr1.length coinsLen
      let tr2 := tr1.append (RndE coinsLen)
      let tr3 := tr2.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
      let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (DiffieHellman.dhPk st.dhs) st.ns m))
      let tr5 := tr4.append (TREvE (TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx))
      let st' : TRState := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
      let tr6 := tr5.append (TRStE me st')
      let mk := trMsgKeys pqSalt (kdfCk st.cks).2
      let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg (DiffieHellman.dhPk st.dhs) st.ns st.pn
        (SymEnc.symEnc mk.cipherKey mk.iv m) (Spqr.spqrSend st.spqr coins).2.2
      let mac := computeMac mk.macKey st.myIk st.peerIk wire
      MsgEnc (tr6.append (NetE (Concat.concat wire mac))) m)
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) (tr : ExecTrace)
    (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  apply CompTrace.bind_getLocalState_tr_at me stateIdx tr hc; intro st hst
  obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
  have hspqr0 := hc.spqrClosed me st stateIdx hst
  apply CompTrace.bind_guardP_at _ tr hc; intro _
  rw [CompTrace.run_genRand_bind_snd, CompTrace.run_genRand_bind_snd, run_sendMessage_bind_snd]
  let m := mkRand tr.length 32; let tr1 := tr.append (RndE 32)
  let coins := mkRand tr1.length coinsLen; let tr2 := tr1.append (RndE coinsLen)
  let key := (Spqr.spqrSend st.spqr coins).2.1; let tr3 := tr2.append (NetE key)
  have hc3 : TightClosedInv MsgEnc tr3 :=
    ((hc.append_rnd hM 32).append_rnd hM coinsLen).append_net_of_closed hM (TightClosed.spqrSendKey_of st.spqr coins)
  have hle03 : tr ≤ tr3 := Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le tr _) (Trace.append_le tr1 _)) (Trace.append_le tr2 _)
  apply CompTrace.bind_receiveMessage_at pqIdx tr3 hc3; intro pqSalt _ _
  rw [run_logEvent_bind_snd (Ev := TREvent), Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logMessageKeyAndStore_bind_snd,
    run_sendMessage_snd]
  let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (DiffieHellman.dhPk st.dhs) st.ns m))
  let tr5 := tr4.append (TREvE (TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx))
  let st' : TRState := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
  let tr6 := tr5.append (TRStE me st')
  have hle06 : tr ≤ tr6 := Trace.le_trans _ _ _ hle03
    (Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le tr3 _) (Trace.append_le tr4 _)) (Trace.append_le tr5 _))
  have hc6 : TightClosedInv MsgEnc tr6 :=
    ((hc3.append_trEv hM _).append_trEv hM _).append_trSt_at hM
      (.spqrSendState (tight_mono hM hle06 hspqr0) (.exposed (.rand (.inr (hCoins me st stateIdx coinsLen pqSalt tr)))))
  have hdhs_rnd : ∃ ts sz, st.dhs = mkRand ts sz := by
    rcases hdhs with ⟨t, h, _⟩ | ⟨t, _, h, _, _⟩ <;> exact ⟨_, 32, h⟩
  exact hc6.append_net hM (.concat (.trWireMsg (.dhPkRand hdhs_rnd)
    (.symEnc (.exposed (.rand (.inr (hMsg me st stateIdx coinsLen pqSalt tr)))))
    (TightClosed.spqrSendMsg_of st.spqr coins)) (.trunc8 _))

theorem tightClosedInv_of_reachable (hEnc : ∀ me stateIdx coinsLen pqIdx tr, SpqrInv tr → TightClosedInv MsgEnc tr →
      TightClosedInv MsgEnc ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val)
    {tr : ExecTrace} (hr : tr.Reachable DY.Libsignal.Composed.reachability) :
    TightClosedInv MsgEnc tr := by
  induction hr with
  | Base => exact tightClosedInv_nil MsgEnc
  | @Step tr input hPre hReachPre hc =>
    have hinv : SpqrInv tr := spqrInv_of_reachable tr hReachPre
    rcases input with ⟨⟨i, hi⟩, inp⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact tight_preserves_net hM inp tr hPre hc
    · exact tight_preserves_registerIdentity hM inp tr hc
    · exact tight_preserves_registerCorruptIdentity hM inp.1 inp.2 tr hc
    · exact tight_preserves_genSignedPrekey hM inp.1 inp.2 tr hc
    · exact tight_preserves_genPQPrekey hM inp.1 inp.2 tr hc
    · exact tight_preserves_genOneTimePrekey hM inp tr hc
    · exact tight_preserves_aliceStart hM inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 tr hc
    · exact tight_preserves_bobStart hM inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2.1 inp.2.2.2.2.2.2 tr hc
    · exact hEnc inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 tr hinv hc
    · exact tight_preserves_messageEncryptAbort hM inp.1 inp.2 tr hc
    · exact tight_preserves_messageDecrypt hM inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 tr hc
    · exact tight_preserves_messageDecryptSkipped hM inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2 tr hc
    · exact tight_preserves_exposeKey hM inp.1 inp.2.1 inp.2.2 tr hinv hc
    · exact tight_preserves_exposeSpqr hM inp.1 inp.2 tr hc
    · exact tight_preserves_exposeSkipped hM inp tr hinv hc
    · exact tight_preserves_compromiseIK hM inp.1 inp.2 tr hinv hc
    · exact tight_preserves_compromiseSPK hM inp.1 inp.2 tr hinv hc
    · exact tight_preserves_compromisePQSPK hM inp.1 inp.2 tr hinv hc
    · exact tight_preserves_compromiseOPK hM inp.1 inp.2 tr hinv hc
    · exact tight_preserves_breakDH hM tr hc
    · exact tight_preserves_breakKEM hM tr hc
    · exact tight_preserves_invertDH hM inp tr hc
    · exact tight_preserves_invertKEM hM inp tr hc
    · omega

end SharedPreservation

/-! ## `CompClosedInv` Instantiation (`MsgEncRandAt`) -/

/-- Trace invariant asserting `CompTightClosed tr` for every base attacker-known message and every
stored `TRState.spqr` state. -/
abbrev CompClosedInv : ExecTrace → Prop := TightClosedInv MsgEncRandAt

private theorem msgEncRandAt_of_messageEncrypt_tr4 (me : Participant) (st : TRState)
    (coinsLen : Nat) (tr : ExecTrace) :
    let m := mkRand tr.length 32
    let tr1 := tr.append (RndE 32)
    let coins := mkRand tr1.length coinsLen
    let tr2 := tr1.append (RndE coinsLen)
    let tr3 := tr2.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
    let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (DiffieHellman.dhPk st.dhs) st.ns m))
    MsgEncRandAt tr4 m ∧ MsgEncRandAt tr4 coins := by
  intro m tr1 coins tr2 tr3 tr4
  have hle14 : tr1 ≤ tr4 := Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le tr1 _) (Trace.append_le tr2 _)) (Trace.append_le tr3 _)
  have hle24 : tr2 ≤ tr4 := Trace.le_trans _ _ _ (Trace.append_le tr2 _) (Trace.append_le tr3 _)
  have hlen1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlen2 : tr2.length = tr.length + 2 := by simp [tr2, hlen1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlen3 : tr3.length = tr.length + 3 := by simp [tr3, hlen2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hr_m : RandAt tr4 tr.length 32 := RandAt.mono hle14 (CompTrace.randAt_here tr 32)
  have hr_c : RandAt tr4 (tr.length + 1) coinsLen := hlen1 ▸ RandAt.mono hle24 (CompTrace.randAt_here tr1 coinsLen)
  have hn_k : NetAt tr4 (Spqr.spqrSend st.spqr coins).2.1 (tr.length + 2) :=
    hlen2 ▸ NetAt.mono (Trace.append_le tr3 _) (CompTrace.at?_append_here tr2 _)
  have hev : tr4.EventLoggedAt (TREvent.Sent me st.peer (DiffieHellman.dhPk st.dhs) st.ns m) (tr.length + 3) :=
    (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr (hlen3 ▸ CompTrace.at?_append_here tr3 _)
  exact ⟨.inl ⟨tr.length, coinsLen, _, rfl, hr_m, hr_c, hn_k, _, hev⟩,
    by rw [show coins = mkRand (tr.length + 1) coinsLen by dsimp [coins]; rw [hlen1]]
       exact .inr ⟨tr.length, coinsLen, _, rfl, hr_m, hr_c, hn_k, _, hev⟩⟩

theorem compClosedInv_of_reachable {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) : CompClosedInv tr :=
  tightClosedInv_of_reachable MsgEncRandAt.mono (tight_preserves_messageEncrypt_of MsgEncRandAt.mono
      (fun me st _ coinsLen _ tr =>
        MsgEncRandAt.mono (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _))
          (msgEncRandAt_of_messageEncrypt_tr4 me st coinsLen tr).2)
      (fun me st _ coinsLen _ tr =>
        MsgEncRandAt.mono (Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)) (Trace.append_le _ _))
          (msgEncRandAt_of_messageEncrypt_tr4 me st coinsLen tr).1)) hr

/-- On any reachable trace `tr` of `Composed.reachability`, every attacker-known term belongs to
`CompTrClosed (CompStructuredExposure tr)`. -/
theorem attackerKnows_implies_compTrClosed {tr : ExecTrace} (hr : tr.Reachable DY.Libsignal.Composed.reachability)
    {t : Bytes} (hk : t.AttackerKnows tr) :
    CompTrClosed (CompStructuredExposure tr) t :=
  (TightClosedInv.of_attackerKnows (compClosedInv_of_reachable hr) hk).to_compTrClosed

end Symbolic.Swarm.COMPOSED.CompRatchet
