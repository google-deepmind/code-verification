/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkPeel -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrDHS -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SupplyVck -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.ProvBAux -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedNotJunkFixPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.G1.SkippedPkLineage -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA

/-!
# Skipped-Key Provenance and `spb_ProvRIdx2Inv` Preservation Helpers

Defines `spb_RecvKeysUnique` and `spb_ProvRIdx2Inv`, and proves `SpineRkK` closure lemmas and
per-step preservation helpers for skipped message keys.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalSessionRepr
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain findRecvChain setRecvChain
  recvChainFor consumeMessageKey chainKeyAt kdfCk litByte)
open DY.Libsignal.TripleRatchet (TRState TREvent)
open Symbolic.Swarm.CREF.TR hiding StEntry
open Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry logSkippedKeysTr decTailTr run_bind_fst run_bind_snd at?_trEntry_logSkippedKeysTr_lt at?_trEntry_logSkippedKeysTr_add logSkippedKeysTr_length at?_eq_none_of_le
open Symbolic.Swarm.CREF.TR.G1

theorem good_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    TR.G1.Spine.Good T seed :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.good_of_skippedKeyStored hT hlog

theorem exists_kdfCk_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2 :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.exists_kdfCk_of_skippedKeyStored hT hlog

theorem pk_attackerKnows_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    pk.AttackerKnows T :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.pk_attackerKnows_of_skippedKeyStored hT hlog

/-- `SeedSepAK` for `Good T` holds on any reachable trace `T` satisfying `AliceKemLen32`. -/
theorem seedSepAK_good_of_reachable
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g T)
    (t₁ t₂ : DY.Bytes) :
    TR.G1.Spine.SeedSepAK interpretation S g T (TR.G1.Spine.Good T) t₁ t₂ :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.seedSepAK_good_of_reachable interpretation S g hT hKem32 t₁ t₂

theorem spineRkK_chainKeyAt {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {c : Bool} :
    ∀ (n : Nat) {ck : DY.Bytes},
      TR.G1.Spine.SpineRkK K B c ck →
      TR.G1.Spine.SpineRkK K B c (chainKeyAt ck n) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_chainKeyAt

theorem spineRkK_of_kdfCk_fst {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {c : Bool} {ck : DY.Bytes}
    (h : TR.G1.Spine.SpineRkK K B c (kdfCk ck).1) :
    TR.G1.Spine.SpineRkK K B c ck :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_kdfCk_fst h

theorem spineRkK_of_chainKeyAt {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {c : Bool} :
    ∀ (n : Nat) {ck : DY.Bytes},
      TR.G1.Spine.SpineRkK K B c (chainKeyAt ck n) →
      TR.G1.Spine.SpineRkK K B c ck :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_chainKeyAt

theorem spb_compSessionAt_resp_ikm_dh_eq {tr : ExecTrace} {s : SessionInfo}
    {d₁ d₂ : Nat} {ikm₁ ikm₂ dh₁ dh₂ : DY.Bytes}
    (hs₁ : Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d₁ ikm₁ dh₁)
    (hs₂ : Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d₂ ikm₂ dh₂)
    (hinit : s.initiator = false) :
    ikm₁ = ikm₂ ∧ dh₁ = dh₂ :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_compSessionAt_resp_ikm_dh_eq hs₁ hs₂ hinit

@[expose] def spb_RecvKeysUnique (l : List RecvChain) : Prop :=
  ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.ratchetKey = c₂.ratchetKey → c₁ = c₂

theorem spb_recvKeysUnique_drop {l : List RecvChain} (k : Nat) (h : spb_RecvKeysUnique l) :
    spb_RecvKeysUnique (l.drop k) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_drop k h

theorem spb_recvKeysUnique_append_singleton {l : List RecvChain} {c1 : RecvChain}
    (h : spb_RecvKeysUnique l) (hfind : findRecvChain l c1.ratchetKey = none) :
    spb_RecvKeysUnique (l ++ [c1]) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_append_singleton h hfind

theorem spb_recvKeysUnique_singleton (c : RecvChain) : spb_RecvKeysUnique [c] :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_singleton c

section ProvRIdx2Proof
open Symbolic.Swarm.COMPOSED.CompTrace hiding run_bind_fst run_bind_snd NetE
open Symbolic.Swarm.COMPOSED.CompRatchet.TrDHS (InertOnNonTR)
open DY.Libsignal.TripleRatchet (logSkippedKeys logMessageKeyAndStore)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry)

@[expose] def SkippedEventRIdx2At (tr : ExecTrace) (pk : DY.Bytes) (n : UInt32) (rIdx src : Nat) : Prop :=
  (∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain) (fresh : Bool) (seed' : DY.Bytes) (c₀' : RecvChain),
    TR.G1.TRStateStoredAt p₀ st₀ src tr ∧
    recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
    consumeMessageKey c₀ n = some (seed', c₀')) ∨ rIdx = 2

@[expose] def spb_ProvRIdx2Inv (tr : ExecTrace) : Prop :=
  (∀ p st i, TR.G1.TRStateStoredAt p st i tr → spb_RecvKeysUnique st.recv) ∧
  (∀ s pk n seed rIdx src skIdx,
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) skIdx →
    SkippedEventRIdx2At tr pk n rIdx src)

theorem spb_provRIdx2Inv_nil : spb_ProvRIdx2Inv Trace.nil :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_nil

theorem spb_provRIdx2Inv_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {x : E}
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option TREntry) = none)
    (h : spb_ProvRIdx2Inv tr) : spb_ProvRIdx2Inv (tr.append x) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_append_other hnone_st hnone_tr h

theorem spb_provRIdx2Inv_append_tr {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s pk n seed rIdx src, ev ≠ TREvent.SkippedKeyStored s pk n seed rIdx src)
    (h : spb_ProvRIdx2Inv tr) : spb_ProvRIdx2Inv (tr.append (TREvE ev)) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_append_tr hev h

theorem spb_provRIdx2Inv_inertOnNonTR : InertOnNonTR spb_ProvRIdx2Inv :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_inertOnNonTR

theorem spb_decTailTr_run_rIdx2 (me : Participant) (stH : Nat) (st1 : TRState) (c c' : RecvChain)
    (pk seed pqSalt m spqr' : DY.Bytes) (n : UInt32) (tr : ExecTrace) :
    ((do
      let _ ← logSkippedKeys (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index (n.toNat - c.index.toNat)
      let _ ← DY.ProtocolEvent.logEvent (TREvent.Received me st1.peer pk n m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt n
        c.rIdx stH { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } : Traceful Nat).run tr).2.val =
      decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_decTailTr_run_rIdx2 me stH st1 c c' pk seed pqSalt m spqr' n tr

theorem spb_provRIdx2Inv_decTailTr {tr : ExecTrace} {me : Participant} {stH : Nat}
    {st₀ st1 : TRState} {c c' : RecvChain} {fresh : Bool} {pk seed pqSalt m spqr' : DY.Bytes} {n : UInt32}
    (hInv : spb_ProvRIdx2Inv tr) (hst₀ : TR.G1.TRStateStoredAt me st₀ stH tr)
    (huniq1 : spb_RecvKeysUnique st1.recv)
    (hrc : recvChainFor st₀.toDRState pk = some (c, fresh))
    (hcons : consumeMessageKey c n = some (seed, c')) :
    spb_ProvRIdx2Inv (decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_decTailTr hInv hst₀ huniq1 hrc hcons

theorem spb_provRIdx2Inv_decTailTr_bob {tr : ExecTrace} {me : Participant} {stH : Nat}
    {st1 : TRState} {c c' : RecvChain} {pk seed pqSalt m spqr' : DY.Bytes} {n : UInt32}
    (hInv : spb_ProvRIdx2Inv tr) (huniq1 : spb_RecvKeysUnique st1.recv) (hrIdx2 : c.rIdx = 2) :
    spb_ProvRIdx2Inv (decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_decTailTr_bob hInv huniq1 hrIdx2

theorem spb_provRIdx2Inv_logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (mk pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState)
    {l : List RecvChain} (hrecv : st.recv = l) (huniq : spb_RecvKeysUnique l) :
    Preserves spb_ProvRIdx2Inv (logMessageKeyAndStore me s dir mk pqSalt n rIdx par st) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_logMessageKeyAndStore me s dir mk pqSalt n rIdx par st hrecv huniq

theorem spb_provRIdx2Inv_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : DY.Libsignal.PQXDH.BundleHandles) :
    Preserves spb_ProvRIdx2Inv (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh) :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_aliceStart a b idStateIdx regIdxB bh

theorem spb_run_sendMessage_bind_snd_rIdx2 {α : Type} (msg : DY.Bytes) (f : Nat → Traceful α) (tr : ExecTrace) :
    ((Network.sendMessage msg >>= f).run tr).2.val = ((f tr.length).run (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.NetE msg))).2.val :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_run_sendMessage_bind_snd_rIdx2 msg f tr

theorem spb_receiveMessage_trace_rIdx2 (idx : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage idx).run tr).2.val = tr :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_receiveMessage_trace_rIdx2 idx tr

theorem spb_receiveSignalMsg_trace_rIdx2 (msgH : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgH).run tr).2.val = tr :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_receiveSignalMsg_trace_rIdx2 msgH tr

end ProvRIdx2Proof

end Symbolic.Swarm.CREF.CliPure
