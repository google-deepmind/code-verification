/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Step-Level Forward Simulation for `KeygenSpecBridge`

Connects `setupTraceN ks` (`nA = 0`, `nB ∈ {0, 1}`) to `setupTrace r0` extended with `padNetSteps`
(yielding equal trace lengths and lockstep indices for every post-setup step), proves `projTerm`
preserves `Bytes.length` and `parseTrSignalMsg`, and simulates all 9 reachable composed-model steps
(`network`, `aliceStart`, `bobStart`, `messageEncrypt`, `messageDecrypt`, `messageDecryptSkipped`,
`exposeKey`, `exposeSpqr`, `exposeSkipped`) along with `stepView` commutation.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim

open CryptoVerification.SignalSession (realCrypto)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles
   encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent KeyDir MessageKeys PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg
   TRState chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain findRecvChain initAliceState initBobState isCurrentSnapshot
   isSkippedChainCurrent kdfCk logMessageKeyAndStore logSkippedKeys parseTrSignalMsg pushRecvChain
   receiveSignalMsg recvHalfStep setRecvChain skippedKeyUsedB skippedSeeds trHonestWireMsg
   trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step StepClass VisByteLayout VisEntry VisEventKind aliceDraws aliceVis
   bobDoneBaseKeys bobOpkPk bobVis clamp decVis encDraws encSendEntry encryptAbortAfterSpqrIdx
   encryptOwnSpqrKeyIdx eventIdx exposures isAliceDone isBobDone lastSent litOf newIndices
   newRandoms pendingPreKey pqExposureAt pubBytes randTerm received receivedPlaintext rngEntry
   runSteps sessionBaseKeys sessionHandshakeEvents sessionHasDecrypted setupTrace stepIn stepView
   trExposureAt)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup RealPrimsMatchKg bobDoneBaseKeysKg bobDoneLrBaseKeysKg keygenCoinsLen keygenSpkSec
   setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_cases at?_append_eq at?_append_of_lt baseAttackerKnows_append_cEv
   baseAttackerKnows_append_ev baseAttackerKnows_append_net baseAttackerKnows_append_rnd
   baseAttackerKnows_append_st baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt
   proj_inj)
open Symbolic.Swarm.CREF.TR
  (EvE NetE RndE StE at?_append_eq_of_proj setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (appendGenPq appendGenSpk baseLen extraDelta setupTraceNExplicit
   setupTraceN_at?_lt setupTraceN_eq_explicit setupTraceN_length_eq setupTrace_eq_explicit
   setupTrace_length_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (tagTerm termDepth termDepth_concat termDepth_dhPk termDepth_kemPk termDepth_lit termDepth_rand
   termDepth_sign termDepth_trWire termDepth_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign projTerm projTerm_concat projTerm_dhPk
   projTerm_kdf projTerm_kemPk projTerm_sign projTerm_trunc projTerm_vk safeTerm_concat
   safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf safeTerm_kemEncap safeTerm_kemPk safeTerm_kemRej
   safeTerm_kemSS safeTerm_lit safeTerm_rand safeTerm_sign safeTerm_spqrChainKey safeTerm_spqrInit
   safeTerm_spqrRecvKey safeTerm_spqrRecvSt safeTerm_spqrSendKey safeTerm_spqrSendMsg
   safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire safeTerm_trunc safeTerm_var safeTerm_vk
   unprojTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_dh_pack fillAllowed_kdf
   fillAllowed_kemEncap fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS fillAllowed_lit
   fillAllowed_rand fillAllowed_sign fillAllowed_spqrChainKey fillAllowed_spqrInit
   fillAllowed_spqrRecvKey fillAllowed_spqrRecvSt fillAllowed_spqrSendKey fillAllowed_spqrSendMsg
   fillAllowed_spqrSendSt fillAllowed_sym fillAllowed_trWire fillAllowed_trunc fillAllowed_var
   fillAllowed_vk projTerm_inj projTerm_literalToBytes projTerm_randTerm safeTerm_randTerm
   unprojTerm_projTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (EncapKnown ExtraSetupKnown NoIkBInUnwrap ProjKnowsInv PureLitConcat
   encapKnown_concat encapKnown_dh encapKnown_dhPk encapKnown_dh_pack encapKnown_kdf
   encapKnown_kemEncap encapKnown_kemPk encapKnown_kemRej encapKnown_kemSS encapKnown_lit
   encapKnown_mono encapKnown_rand encapKnown_sign encapKnown_spqrChainKey encapKnown_spqrInit
   encapKnown_spqrRecvKey encapKnown_spqrRecvSt encapKnown_spqrSendKey encapKnown_spqrSendMsg
   encapKnown_spqrSendSt encapKnown_sym encapKnown_trWire encapKnown_trunc encapKnown_var
   encapKnown_vk fillAllowed_agree fillAllowed_chainKeyAt fillAllowed_computeMac
   fillAllowed_createChain fillAllowed_dh fillAllowed_kdfCk fillAllowed_lit fillAllowed_litByte
   fillAllowed_literalToBytes fillAllowed_mono fillAllowed_normalizeX25519Key fillAllowed_pqxdhIkm
   fillAllowed_pqxdhKdf fillAllowed_spqrRecv fillAllowed_spqrSend fillAllowed_trMsgKeys
   kdfExtract_length kemDecap_eq_some_iff noIkB_concat noIkB_dh noIkB_dhPk noIkB_dh_pack noIkB_kdf
   noIkB_kemEncap noIkB_kemPk noIkB_kemRej noIkB_kemSS noIkB_lit noIkB_ne_ikB noIkB_rand
   noIkB_sign noIkB_spqrChainKey noIkB_spqrInit noIkB_spqrRecvKey noIkB_spqrRecvSt
   noIkB_spqrSendKey noIkB_spqrSendMsg noIkB_spqrSendSt noIkB_sym noIkB_trWire noIkB_trunc
   noIkB_var noIkB_vk projDRState projHandshakeKeys projRecvChain projSessionInfo projTRSignalMsg
   projTRState projTerm_agree projTerm_attackerKnows_inv projTerm_chainKeyAt projTerm_computeMac
   projTerm_consumeMessageKey projTerm_createChain projTerm_dh projTerm_findRecvChain
   projTerm_initAliceState projTerm_initBobState projTerm_isCanonicalKey projTerm_kdfCk
   projTerm_kemDecap_bob projTerm_kemPk_eq_bob_iff projTerm_normalizeX25519Key
   projTerm_parseTrSignalMsg_of_mac_length8 projTerm_pqxdhIkm projTerm_pqxdhKdf
   projTerm_pushRecvChain projTerm_recvHalfStep projTerm_setRecvChain projTerm_skippedSeeds
   projTerm_spqrRecv projTerm_spqrSend projTerm_symDec projTerm_trHonestWireMsg projTerm_trMsgKeys
   projTerm_x25519LowOrder pureLitConcat_litOf pureLitConcat_setupPayload pureLitConcat_zeroPad
   safeTerm_agree safeTerm_chainKeyAt safeTerm_computeMac safeTerm_createChain safeTerm_dh
   safeTerm_kdfCk safeTerm_lit safeTerm_litByte safeTerm_literalToBytes safeTerm_normalizeX25519Key
   safeTerm_pqxdhIkm safeTerm_pqxdhKdf safeTerm_spqrRecv safeTerm_spqrSend safeTerm_trMsgKeys
   safeTerm_verify_bob_eq_true unprojTerm_attackerKnows unprojTerm_pureLitConcat_attackerKnows)

/-! ## 1. `parseTrSignalMsg` Commutation & Subterm Depth Lemmas -/

/-- Commutation of `projTerm` with `parseTrSignalMsg = some` whenever `msg.mac` is a `trunc8`
of a `kdfExtract` term (as guaranteed by `verifyMacAndDecrypt` and `messageEncrypt`). -/
theorem projTerm_parseTrSignalMsg_of_trunc8_kdf (cfg : ProjCfg) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) :
    parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) := by
  obtain ⟨a, b, hu⟩ := hmac
  exact projTerm_parseTrSignalMsg_of_mac_length8 cfg hp (by
    rw [hu, projTerm_trunc, projTerm_kdf, DY.Trunc.length_trunc8, kdfExtract_length]; rfl)

theorem parseTrSignalMsg_subterms {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) :
    t = DY.Concat.concat msg.wire msg.mac ∧
    ∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      msg.wire = x.pack ∧
      x.senderRatchetKey = msg.ratchetKey ∧
      x.ciphertext = msg.ciphertext ∧
      x.pqRatchet = msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hp; cases hp
  · rw [hsp] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; injection hp with hmsg; subst hmsg
      have hcat := DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp
      have hwp := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      unfold DY.TrWire.trWireMsgFields? at hwf
      rw [hwf] at hwp
      exact ⟨hcat.symm, x, hwp.symm, rfl, rfl, rfl⟩

theorem parseTrSignalMsg_termDepth_lt {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) :
    termDepth msg.wire < termDepth t ∧
    termDepth msg.mac < termDepth t ∧
    termDepth msg.ratchetKey < termDepth t ∧
    termDepth msg.ciphertext < termDepth t ∧
    termDepth msg.pqRatchet < termDepth t := by
  obtain ⟨ht, x, hwire, hrk, hct, hpq⟩ := parseTrSignalMsg_subterms hp
  have hdt : termDepth t = 1 + max (termDepth msg.wire) (termDepth msg.mac) := by
    rw [ht, termDepth_concat]
  have hdw : termDepth msg.wire =
      1 + max (termDepth msg.ratchetKey) (max (termDepth msg.ciphertext) (termDepth msg.pqRatchet)) := by
    rw [hwire, termDepth_trWire, hrk, hct, hpq]
  omega

theorem safeTerm_ne_baseA (cfg : ProjCfg) {t : DY.Bytes} (h : SafeTerm cfg t) :
    t ≠ randTerm cfg.baseA 32 := by
  intro heq; rw [heq, safeTerm_randTerm] at h; exact h.2.2.2.1 rfl

/-! ## 2. Step, Event, and Visibility Projections + Trace Depth Bounds -/

open scoped DY.Libsignal.Composed

/-- Total length of `setupTraceN ks` for `nA = 0`, `nB = if withOpk then 1 else 0` (`34` or `44`). -/
@[expose] def baseTotal (withOpk : Bool) : Nat :=
  baseLen withOpk + extraDelta withOpk

@[expose] noncomputable def projKeyComponent (cfg : ProjCfg) : KeyComponent → KeyComponent
  | .rk => .rk
  | .dhs => .dhs
  | .cks => .cks
  | .ckr pk => .ckr (projTerm cfg pk)

@[expose] noncomputable def projStep (cfg : ProjCfg) : Step → Step
  | .network msg => .network (projTerm cfg msg)
  | .exposeKey me stateIdx k => .exposeKey me stateIdx (projKeyComponent cfg k)
  | s => s

@[expose] noncomputable def projPQXDHEvent (cfg : ProjCfg) : PQXDHEvent → PQXDHEvent
  | .IdentityRegistered p ik vk hon => .IdentityRegistered p (projTerm cfg ik) (projTerm cfg vk) hon
  | .SignedPrekeyPublished b spk => .SignedPrekeyPublished b (projTerm cfg spk)
  | .PQPrekeyPublished b pq => .PQPrekeyPublished b (projTerm cfg pq)
  | .OneTimePrekeyPublished b opk => .OneTimePrekeyPublished b (projTerm cfg opk)
  | .AliceDone a b ikA ikB spk pqpk opk ek ct keys =>
    .AliceDone a b (projTerm cfg ikA) (projTerm cfg ikB) (projTerm cfg spk) (projTerm cfg pqpk)
      (opk.map (projTerm cfg)) (projTerm cfg ek) (projTerm cfg ct) (projHandshakeKeys cfg keys)
  | .BobDone b a ikB ikA spk pqpk opk ek ct keys =>
    .BobDone b a (projTerm cfg ikB) (projTerm cfg ikA) (projTerm cfg spk) (projTerm cfg pqpk)
      (opk.map (projTerm cfg)) (projTerm cfg ek) (projTerm cfg ct) (projHandshakeKeys cfg keys)
  | .CompromisedIK p ik => .CompromisedIK p (projTerm cfg ik)
  | .CompromisedSPK b spk => .CompromisedSPK b (projTerm cfg spk)
  | .CompromisedPQSPK b pq => .CompromisedPQSPK b (projTerm cfg pq)
  | .CompromisedOPK b opk => .CompromisedOPK b (projTerm cfg opk)
  | .BrokenDH => .BrokenDH
  | .BrokenKEM => .BrokenKEM
  | .OPKUsed b opk => .OPKUsed b (projTerm cfg opk)

@[expose] noncomputable def projTREvent (cfg : ProjCfg) : TREvent → TREvent
  | .InitSession a b pkA pkB => .InitSession a b (projTerm cfg pkA) (projTerm cfg pkB)
  | .Sent me peer pk n m => .Sent me peer (projTerm cfg pk) n (projTerm cfg m)
  | .Received me peer pk n m => .Received me peer (projTerm cfg pk) n (projTerm cfg m)
  | .DHRatchet me peer theirPk myPk =>
    .DHRatchet me peer (projTerm cfg theirPk) (projTerm cfg myPk)
  | .ExposedRK s rk rIdx => .ExposedRK (projSessionInfo cfg s) (projTerm cfg rk) rIdx
  | .ExposedDHs s dhs rIdx => .ExposedDHs (projSessionInfo cfg s) (projTerm cfg dhs) rIdx
  | .ExposedCKs s ck n rIdx => .ExposedCKs (projSessionInfo cfg s) (projTerm cfg ck) n rIdx
  | .ExposedCKr s ck n rIdx => .ExposedCKr (projSessionInfo cfg s) (projTerm cfg ck) n rIdx
  | .ExposedMK s seed n rIdx => .ExposedMK (projSessionInfo cfg s) (projTerm cfg seed) n rIdx
  | .ExposedSpqr s spqr rIdx => .ExposedSpqr (projSessionInfo cfg s) (projTerm cfg spqr) rIdx
  | .HonestDH s dhs rIdx => .HonestDH (projSessionInfo cfg s) (projTerm cfg dhs) rIdx
  | .MessageKey s dir seed pqSalt n rIdx parentIdx =>
    .MessageKey (projSessionInfo cfg s) dir (projTerm cfg seed) (projTerm cfg pqSalt) n rIdx parentIdx
  | .SkippedKeyStored s pk n seed rIdx srcIdx =>
    .SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (projTerm cfg seed) rIdx srcIdx
  | .SkippedKeyUsed s skIdx => .SkippedKeyUsed (projSessionInfo cfg s) skIdx

@[expose] noncomputable def projComposedEvent (cfg : ProjCfg) : ComposedEvent → ComposedEvent
  | .HandshakeSession s d => .HandshakeSession (projSessionInfo cfg s) d

@[expose] noncomputable def projVisLayout (cfg : ProjCfg) : VisByteLayout → VisByteLayout
  | .preKeyInner eks => .preKeyInner (eks.map (projTerm cfg))
  | l => l

@[expose] noncomputable def projVisEntry (cfg : ProjCfg) (v : VisEntry) : VisEntry :=
  { v with terms := v.terms.map (projTerm cfg), layout := projVisLayout cfg v.layout }

theorem projStep_cls (cfg : ProjCfg) (s : Step) : (projStep cfg s).cls = s.cls := by
  cases s <;> rfl

theorem projStep_party? (cfg : ProjCfg) (s : Step) : (projStep cfg s).party? = s.party? := by
  cases s <;> rfl

theorem projStep_stateLoad? (cfg : ProjCfg) (s : Step) :
    (projStep cfg s).stateLoad? = s.stateLoad? := by
  cases s <;> rfl

theorem projStep_decryptMsgIdx? (cfg : ProjCfg) (s : Step) :
    (projStep cfg s).decryptMsgIdx? = s.decryptMsgIdx? := by
  cases s <;> rfl

/-! ### Hereditary Term-Depth Bounds over Traces and Visibility Lists -/

@[expose] def listMax (ns : List Nat) : Nat := ns.foldl max 0

theorem le_listMax {ns : List Nat} {n : Nat} (h : n ∈ ns) : n ≤ listMax ns := by
  have haux : ∀ (acc : Nat) (xs : List Nat),
      (n ≤ acc ∨ n ∈ xs) → n ≤ xs.foldl max acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      rintro (h1 | h2)
      · exact h1
      · cases h2
    | cons x xs ih =>
      rintro (h1 | h2)
      · exact ih (max acc x) (Or.inl (Nat.le_trans h1 (Nat.le_max_left _ _)))
      · simp only [List.mem_cons] at h2
        rcases h2 with rfl | hmem
        · exact ih (max acc n) (Or.inl (Nat.le_max_right _ _))
        · exact ih (max acc x) (Or.inr hmem)
  exact haux 0 ns (Or.inr h)

@[expose] def maxDepthRecvChain (c : RecvChain) : Nat :=
  max (termDepth c.ratchetKey) (termDepth c.chainKey)

@[expose] def maxDepthTRState (st : TRState) : Nat :=
  listMax ([termDepth st.myIk, termDepth st.peerIk, termDepth st.rk, termDepth st.dhs,
    termDepth st.cks, termDepth st.sid, termDepth st.spqr] ++ st.recv.map maxDepthRecvChain)

@[expose] def maxDepthTREvent : TREvent → Nat
  | .InitSession _ _ a b => max (termDepth a) (termDepth b)
  | .Sent _ _ a _ b => max (termDepth a) (termDepth b)
  | .Received _ _ a _ b => max (termDepth a) (termDepth b)
  | .DHRatchet _ _ a b => max (termDepth a) (termDepth b)
  | .ExposedRK s a _ => max (termDepth s.sid) (termDepth a)
  | .ExposedDHs s a _ => max (termDepth s.sid) (termDepth a)
  | .ExposedCKs s a _ _ => max (termDepth s.sid) (termDepth a)
  | .ExposedCKr s a _ _ => max (termDepth s.sid) (termDepth a)
  | .ExposedMK s a _ _ => max (termDepth s.sid) (termDepth a)
  | .ExposedSpqr s a _ => max (termDepth s.sid) (termDepth a)
  | .HonestDH s a _ => max (termDepth s.sid) (termDepth a)
  | .MessageKey s _ a b _ _ _ => max (termDepth s.sid) (max (termDepth a) (termDepth b))
  | .SkippedKeyStored s a _ b _ _ => max (termDepth s.sid) (max (termDepth a) (termDepth b))
  | .SkippedKeyUsed s _ => termDepth s.sid

@[expose] def maxDepthPQXDHEvent : PQXDHEvent → Nat
  | .IdentityRegistered _ a b _ => max (termDepth a) (termDepth b)
  | .SignedPrekeyPublished _ a => termDepth a
  | .PQPrekeyPublished _ a => termDepth a
  | .OneTimePrekeyPublished _ a => termDepth a
  | .AliceDone _ _ a b c d o e f k =>
    listMax ([termDepth a, termDepth b, termDepth c, termDepth d, termDepth e, termDepth f,
      termDepth k.rk, termDepth k.ck, termDepth k.pqr] ++ (o.map termDepth).toList)
  | .BobDone _ _ a b c d o e f k =>
    listMax ([termDepth a, termDepth b, termDepth c, termDepth d, termDepth e, termDepth f,
      termDepth k.rk, termDepth k.ck, termDepth k.pqr] ++ (o.map termDepth).toList)
  | .CompromisedIK _ a => termDepth a
  | .CompromisedSPK _ a => termDepth a
  | .CompromisedPQSPK _ a => termDepth a
  | .CompromisedOPK _ a => termDepth a
  | .BrokenDH => 0
  | .BrokenKEM => 0
  | .OPKUsed _ a => termDepth a

@[expose] def maxDepthComposedEvent : ComposedEvent → Nat
  | .HandshakeSession s _ => termDepth s.sid

@[expose] def maxDepthAt (tr : ExecTrace) (i : Nat) : Nat :=
  listMax
    [ ((tr.getMessageSentAt i).map termDepth).getD 0
    , ((tr.getLocalStateAt TRState i).map fun ls => maxDepthTRState ls.state).getD 0
    , ((tr.getEventAt TREvent i).map maxDepthTREvent).getD 0
    , ((tr.getEventAt PQXDHEvent i).map maxDepthPQXDHEvent).getD 0
    , ((tr.getEventAt ComposedEvent i).map maxDepthComposedEvent).getD 0 ]

@[expose] def maxDepthOfTrace (tr : ExecTrace) : Nat :=
  listMax ((List.range tr.length).map (maxDepthAt tr))

@[expose] def maxDepthVisEntry (v : VisEntry) : Nat :=
  listMax (v.terms.map termDepth ++
    match v.layout with
    | .preKeyInner eks => eks.map termDepth
    | _ => [])

@[expose] def maxDepthOfVis (vis : List VisEntry) : Nat :=
  listMax (vis.map maxDepthVisEntry)

/-- Hereditary term-depth bound on all entries stored in `tr`. -/
@[expose] def TraceDepthLe (M : Nat) (tr : ExecTrace) : Prop :=
  (∀ i m, tr.getMessageSentAt i = some m → termDepth m ≤ M) ∧
  (∀ i ls, tr.getLocalStateAt TRState i = some ls → maxDepthTRState ls.state ≤ M) ∧
  (∀ i ev, tr.getEventAt TREvent i = some ev → maxDepthTREvent ev ≤ M) ∧
  (∀ i ev, tr.getEventAt PQXDHEvent i = some ev → maxDepthPQXDHEvent ev ≤ M) ∧
  (∀ i ev, tr.getEventAt ComposedEvent i = some ev → maxDepthComposedEvent ev ≤ M)

theorem traceDepthLe_mono_M {M₁ M₂ : Nat} (h : M₁ ≤ M₂) {tr : ExecTrace}
    (ht : TraceDepthLe M₁ tr) : TraceDepthLe M₂ tr :=
  ⟨fun i m hm => Nat.le_trans (ht.1 i m hm) h,
   fun i ls hls => Nat.le_trans (ht.2.1 i ls hls) h,
   fun i ev hev => Nat.le_trans (ht.2.2.1 i ev hev) h,
   fun i ev hev => Nat.le_trans (ht.2.2.2.1 i ev hev) h,
   fun i ev hev => Nat.le_trans (ht.2.2.2.2 i ev hev) h⟩

private theorem at?_le_some {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} {x : E} (h : (tr₁.at? i : Option E) = some x) :
    (tr₂.at? i : Option E) = some x := by
  have hi : i < tr₁.length := by
    have := DY.Trace.at?_eq_some_implies_length_le (EntryT := E) tr₁ i
    rw [h] at this; exact this
  have hi' : i < tr₂.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ hle)
  rw [← h]
  simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]
  rw [← DY.Trace.at_le tr₁ tr₂ i hi hle]

theorem traceDepthLe_of_le {M : Nat} {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂)
    (ht : TraceDepthLe M tr₂) : TraceDepthLe M tr₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m hm
    have hm' : tr₂.getMessageSentAt i = some m := by
      rw [DY.Trace.getMessageSentAt_eq_1] at hm ⊢
      cases h : (tr₁.at? i : Option DY.Network.ExecEntryT) with
      | none => rw [h] at hm; cases hm
      | some e => rw [h] at hm; injection hm with hm; rw [at?_le_some hle h]; dsimp only; rw [hm]
    exact ht.1 i m hm'
  · intro i ls hls
    have hls' : tr₂.getLocalStateAt TRState i = some ls := by
      unfold DY.ExecTrace.getLocalStateAt at hls ⊢
      cases h : (tr₁.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
      | none => rw [h] at hls; cases hls
      | some e =>
        rw [h] at hls; injection hls with hls
        rw [at?_le_some hle h, Option.map_some]
        exact congrArg some hls
    exact ht.2.1 i ls hls'
  · intro i ev hev
    have hev' : tr₂.getEventAt TREvent i = some ev := by
      rw [DY.Trace.getEventAt_eq_1] at hev ⊢
      cases h : (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
      | none => rw [h] at hev; cases hev
      | some e => rw [h] at hev; injection hev with hev; rw [at?_le_some hle h]; dsimp only; rw [hev]
    exact ht.2.2.1 i ev hev'
  · intro i ev hev
    have hev' : tr₂.getEventAt PQXDHEvent i = some ev := by
      rw [DY.Trace.getEventAt_eq_1] at hev ⊢
      cases h : (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rw [h] at hev; cases hev
      | some e => rw [h] at hev; injection hev with hev; rw [at?_le_some hle h]; dsimp only; rw [hev]
    exact ht.2.2.2.1 i ev hev'
  · intro i ev hev
    have hev' : tr₂.getEventAt ComposedEvent i = some ev := by
      rw [DY.Trace.getEventAt_eq_1] at hev ⊢
      cases h : (tr₁.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) with
      | none => rw [h] at hev; cases hev
      | some e => rw [h] at hev; injection hev with hev; rw [at?_le_some hle h]; dsimp only; rw [hev]
    exact ht.2.2.2.2 i ev hev'

theorem traceDepthLe_maxDepthOfTrace (tr : ExecTrace) :
    TraceDepthLe (maxDepthOfTrace tr) tr := by
  have hi_mem : ∀ i, i < tr.length → maxDepthAt tr i ≤ maxDepthOfTrace tr := fun i hi =>
    le_listMax (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m hm
    have hi : i < tr.length := by
      rw [DY.Trace.getMessageSentAt_eq_1] at hm
      cases h : (tr.at? i : Option DY.Network.ExecEntryT) with
      | none => rw [h] at hm; cases hm
      | some _ =>
        have := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.Network.ExecEntryT) tr i
        rw [h] at this; exact this
    refine Nat.le_trans ?_ (hi_mem i hi)
    exact le_listMax (by simp [hm])
  · intro i ls hls
    have hi : i < tr.length := by
      unfold DY.ExecTrace.getLocalStateAt at hls
      cases h : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
      | none => rw [h] at hls; cases hls
      | some _ =>
        have := DY.Trace.at?_eq_some_implies_length_le
          (EntryT := DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState)) tr i
        rw [h] at this; exact this
    refine Nat.le_trans ?_ (hi_mem i hi)
    exact le_listMax (by simp [hls])
  · intro i ev hev
    have hi : i < tr.length := by
      rw [DY.Trace.getEventAt_eq_1] at hev
      cases h : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
      | none => rw [h] at hev; cases hev
      | some _ =>
        have := DY.Trace.at?_eq_some_implies_length_le
          (EntryT := DY.ProtocolEvent.ExecEntryT TREvent) tr i
        rw [h] at this; exact this
    refine Nat.le_trans ?_ (hi_mem i hi)
    exact le_listMax (by simp [hev])
  · intro i ev hev
    have hi : i < tr.length := by
      rw [DY.Trace.getEventAt_eq_1] at hev
      cases h : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rw [h] at hev; cases hev
      | some _ =>
        have := DY.Trace.at?_eq_some_implies_length_le
          (EntryT := DY.ProtocolEvent.ExecEntryT PQXDHEvent) tr i
        rw [h] at this; exact this
    refine Nat.le_trans ?_ (hi_mem i hi)
    exact le_listMax (by simp [hev])
  · intro i ev hev
    have hi : i < tr.length := by
      rw [DY.Trace.getEventAt_eq_1] at hev
      cases h : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) with
      | none => rw [h] at hev; cases hev
      | some _ =>
        have := DY.Trace.at?_eq_some_implies_length_le
          (EntryT := DY.ProtocolEvent.ExecEntryT ComposedEvent) tr i
        rw [h] at this; exact this
    refine Nat.le_trans ?_ (hi_mem i hi)
    exact le_listMax (by simp [hev])

theorem trState_field_depths {M : Nat} {st : TRState} (h : maxDepthTRState st ≤ M) :
    termDepth st.myIk ≤ M ∧ termDepth st.peerIk ≤ M ∧ termDepth st.rk ≤ M ∧
    termDepth st.dhs ≤ M ∧ termDepth st.cks ≤ M ∧ termDepth st.sid ≤ M ∧
    termDepth st.spqr ≤ M ∧
    ∀ c ∈ st.recv, termDepth c.ratchetKey ≤ M ∧ termDepth c.chainKey ≤ M := by
  have hmem : ∀ n ∈ [termDepth st.myIk, termDepth st.peerIk, termDepth st.rk, termDepth st.dhs,
      termDepth st.cks, termDepth st.sid, termDepth st.spqr] ++ st.recv.map maxDepthRecvChain,
      n ≤ M := fun n hn => Nat.le_trans (le_listMax hn) h
  refine ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp),
    hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), fun c hc => ?_⟩
  have hcm : maxDepthRecvChain c ≤ M :=
    hmem _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  unfold maxDepthRecvChain at hcm
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hcm, Nat.le_trans (Nat.le_max_right _ _) hcm⟩

theorem visEntry_term_depth {vis : List VisEntry} {v : VisEntry} (hv : v ∈ vis) {t : DY.Bytes}
    (ht : t ∈ v.terms) : termDepth t ≤ maxDepthOfVis vis := by
  refine Nat.le_trans ?_ (le_listMax (List.mem_map.mpr ⟨v, hv, rfl⟩))
  exact le_listMax (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem visEntry_preKeyInner_depth {vis : List VisEntry} {v : VisEntry} {eks : List DY.Bytes}
    (hv : v ∈ vis) (hl : v.layout = .preKeyInner eks) {ek : DY.Bytes} (hek : ek ∈ eks) :
    termDepth ek ≤ maxDepthOfVis vis := by
  refine Nat.le_trans ?_ (le_listMax (List.mem_map.mpr ⟨v, hv, rfl⟩))
  unfold maxDepthVisEntry
  rw [hl]
  exact le_listMax (List.mem_append_right _ (List.mem_map.mpr ⟨ek, hek, rfl⟩))

/-! ## 3. Term / State / Event Safety Predicates and `TraceRel` -/

/-- Structural safety invariant maintained on every term stored inside `trN` states and events. -/
@[expose] def TermSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (t : DY.Bytes) : Prop :=
  SafeTerm cfg t ∧
  NoIkBInUnwrap t ∧
  FillAllowed cfg (·.AttackerKnows trN) t ∧
  EncapKnown cfg tr0 t

theorem termSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {t : DY.Bytes} (h : TermSafe cfg trN tr0 t) :
    TermSafe cfg trN' tr0' t :=
  ⟨h.1, h.2.1,
   fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ trN trN' hN hk) t h.2.2.1,
   encapKnown_mono cfg h0 t h.2.2.2⟩

theorem termSafe_of_projKnowsInv (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    (h : ProjKnowsInv cfg trN tr0 t) : TermSafe cfg trN tr0 t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem projKnowsInv_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {t : DY.Bytes} (h : ProjKnowsInv cfg trN tr0 t) :
    ProjKnowsInv cfg trN' tr0' t :=
  ⟨h.1, h.2.1,
   fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ trN trN' hN hk) t h.2.2.1,
   encapKnown_mono cfg h0 t h.2.2.2.1,
   DY.Bytes.AttackerKnows_le _ tr0 tr0' h0 h.2.2.2.2⟩

theorem extraSetupKnown_mono (cfg : ProjCfg) {trN trN' : ExecTrace} (hN : trN ≤ trN')
    (h : ExtraSetupKnown cfg trN) : ExtraSetupKnown cfg trN' :=
  ⟨DY.Bytes.AttackerKnows_le _ _ _ hN h.1,
   DY.Bytes.AttackerKnows_le _ _ _ hN h.2.1,
   DY.Bytes.AttackerKnows_le _ _ _ hN h.2.2.1,
   DY.Bytes.AttackerKnows_le _ _ _ hN h.2.2.2.1,
   fun hw => ⟨DY.Bytes.AttackerKnows_le _ _ _ hN (h.2.2.2.2 hw).1,
              DY.Bytes.AttackerKnows_le _ _ _ hN (h.2.2.2.2 hw).2⟩⟩

private theorem randTerm_ne_of_ts_ne {i j n m : Nat} (h : i ≠ j) : randTerm i n ≠ randTerm j m :=
  fun he => h (congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he))

theorem safeTerm_randTerm_ge (cfg : ProjCfg) {ts n : Nat} (hts : baseTotal cfg.w.withOpk ≤ ts) :
    SafeTerm cfg (randTerm ts n) := by
  have hba : cfg.baseA + 7 < baseTotal cfg.w.withOpk := by
    unfold ProjCfg.baseA baseTotal baseLen extraDelta
    cases cfg.w.withOpk <;> decide
  have h27 : 27 < baseTotal cfg.w.withOpk := by
    unfold baseTotal baseLen extraDelta; cases cfg.w.withOpk <;> decide
  rw [safeTerm_randTerm]
  refine ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega),
    fun _ => ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega)⟩⟩

theorem termSafe_randTerm_ge (cfg : ProjCfg) (trN tr0 : ExecTrace) {ts n : Nat}
    (hts : baseTotal cfg.w.withOpk ≤ ts) :
    TermSafe cfg trN tr0 (randTerm ts n) := by
  have h5 : 5 < baseTotal cfg.w.withOpk := by
    unfold baseTotal baseLen extraDelta; cases cfg.w.withOpk <;> decide
  exact ⟨safeTerm_randTerm_ge cfg hts,
    (noIkB_rand ⟨ts, n⟩).mpr (randTerm_ne_of_ts_ne (by omega)),
    (fillAllowed_rand cfg _ ⟨ts, n⟩).mpr trivial,
    (encapKnown_rand cfg tr0 ⟨ts, n⟩).mpr trivial⟩

theorem termSafe_randTerm_0 (cfg : ProjCfg) (trN tr0 : ExecTrace) :
    TermSafe cfg trN tr0 (randTerm 0 32) := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  refine ⟨?_, (noIkB_rand ⟨0, 32⟩).mpr (randTerm_ne_of_ts_ne (by omega)),
    (fillAllowed_rand cfg _ ⟨0, 32⟩).mpr trivial, (encapKnown_rand cfg tr0 ⟨0, 32⟩).mpr trivial⟩
  rw [safeTerm_randTerm]
  exact ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega),
    fun _ => ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega)⟩⟩

theorem termSafe_randTerm_10 (cfg : ProjCfg) (trN tr0 : ExecTrace) :
    TermSafe cfg trN tr0 (randTerm 10 32) := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  refine ⟨?_, (noIkB_rand ⟨10, 32⟩).mpr (randTerm_ne_of_ts_ne (by omega)),
    (fillAllowed_rand cfg _ ⟨10, 32⟩).mpr trivial, (encapKnown_rand cfg tr0 ⟨10, 32⟩).mpr trivial⟩
  rw [safeTerm_randTerm]
  exact ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega),
    fun _ => ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega)⟩⟩

theorem safeTerm_randTerm_5 (cfg : ProjCfg) : SafeTerm cfg (randTerm 5 32) := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  rw [safeTerm_randTerm]
  exact ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega),
    fun _ => ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega)⟩⟩

theorem termSafe_randTerm_22 (cfg : ProjCfg) (trN tr0 : ExecTrace) (hw : cfg.w.withOpk = true) :
    TermSafe cfg trN tr0 (randTerm 22 32) := by
  have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
  refine ⟨?_, (noIkB_rand ⟨22, 32⟩).mpr (randTerm_ne_of_ts_ne (by omega)),
    (fillAllowed_rand cfg _ ⟨22, 32⟩).mpr trivial, (encapKnown_rand cfg tr0 ⟨22, 32⟩).mpr trivial⟩
  rw [safeTerm_randTerm]
  exact ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega),
    randTerm_ne_of_ts_ne (by omega),
    fun _ => ⟨randTerm_ne_of_ts_ne (by omega), randTerm_ne_of_ts_ne (by omega)⟩⟩

theorem termSafe_literalToBytes (cfg : ProjCfg) (trN tr0 : ExecTrace) (b : ByteArray) :
    TermSafe cfg trN tr0 (DY.Literal.literalToBytes b) :=
  ⟨safeTerm_literalToBytes cfg b,
   by change NoIkBInUnwrap ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [noIkB_lit]; trivial,
   fillAllowed_literalToBytes cfg _ b,
   by change EncapKnown cfg tr0 ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [encapKnown_lit]; trivial⟩

theorem termSafe_concat (cfg : ProjCfg) {trN tr0 : ExecTrace} {l r : DY.Bytes}
    (hl : TermSafe cfg trN tr0 l) (hr : TermSafe cfg trN tr0 r) :
    TermSafe cfg trN tr0 (DY.Concat.concat l r) :=
  ⟨(safeTerm_concat cfg l r).mpr ⟨hl.1, hr.1⟩,
   (noIkB_concat l r).mpr ⟨hl.2.1, hr.2.1⟩,
   (fillAllowed_concat cfg _ l r).mpr ⟨hl.2.2.1, hr.2.2.1⟩,
   (encapKnown_concat cfg tr0 l r).mpr ⟨hl.2.2.2, hr.2.2.2⟩⟩

theorem termSafe_dhPk (cfg : ProjCfg) {trN tr0 : ExecTrace} {s : DY.Bytes}
    (hs : SafeTerm cfg s) (hf : FillAllowed cfg (·.AttackerKnows trN) s) :
    TermSafe cfg trN tr0 (DY.DiffieHellman.dhPk s) :=
  ⟨(safeTerm_dhPk cfg s).mpr (Or.inr hs),
   (noIkB_dhPk s).mpr trivial,
   (fillAllowed_dhPk cfg _ s).mpr hf,
   (encapKnown_dhPk cfg tr0 s).mpr trivial⟩

theorem termSafe_agree (cfg : ProjCfg) {trN tr0 : ExecTrace} {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b)
    (hfa : FillAllowed cfg (·.AttackerKnows trN) a)
    (hfb : FillAllowed cfg (·.AttackerKnows trN) b) :
    TermSafe cfg trN tr0 (DY.X25519.agree a b) :=
  ⟨safeTerm_agree cfg ha hb,
   noIkB_dh _ _,
   fillAllowed_agree cfg _ hfa hfb,
   encapKnown_dh cfg tr0 _ _⟩

theorem termSafe_kdf (cfg : ProjCfg) {trN tr0 : ExecTrace} {s i : DY.Bytes}
    (hs : SafeTerm cfg s) (hi : SafeTerm cfg i)
    (hfs : FillAllowed cfg (·.AttackerKnows trN) s)
    (hfi : FillAllowed cfg (·.AttackerKnows trN) i) :
    TermSafe cfg trN tr0 (DY.KdfExtract.kdfExtract s i) :=
  ⟨(safeTerm_kdf cfg s i).mpr ⟨hs, hi⟩,
   (noIkB_kdf s i).mpr trivial,
   (fillAllowed_kdf cfg _ s i).mpr ⟨hfs, hfi⟩,
   (encapKnown_kdf cfg tr0 s i).mpr trivial⟩

theorem termSafe_pqxdhIkm (cfg : ProjCfg) {trN tr0 : ExecTrace}
    {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : TermSafe cfg trN tr0 dh1) (h2 : TermSafe cfg trN tr0 dh2) (h3 : TermSafe cfg trN tr0 dh3)
    (h4 : ∀ d, dh4 = some d → TermSafe cfg trN tr0 d) (hss : TermSafe cfg trN tr0 ss) :
    TermSafe cfg trN tr0 (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
  cases dh4 with
  | none =>
    exact termSafe_concat cfg (termSafe_literalToBytes cfg trN tr0 _)
      (termSafe_concat cfg h1 (termSafe_concat cfg h2 (termSafe_concat cfg h3 hss)))
  | some d =>
    exact termSafe_concat cfg (termSafe_literalToBytes cfg trN tr0 _)
      (termSafe_concat cfg h1 (termSafe_concat cfg h2
        (termSafe_concat cfg h3 (termSafe_concat cfg (h4 d rfl) hss))))

theorem termSafe_pqxdhKdf (cfg : ProjCfg) {trN tr0 : ExecTrace} {ikm : DY.Bytes}
    (hikm : TermSafe cfg trN tr0 ikm) :
    TermSafe cfg trN tr0 (pqxdhKdf ikm).rk ∧
    TermSafe cfg trN tr0 (pqxdhKdf ikm).ck ∧
    TermSafe cfg trN tr0 (pqxdhKdf ikm).pqr := by
  have hs := safeTerm_pqxdhKdf cfg hikm.1
  have hf := fillAllowed_pqxdhKdf cfg _ hikm.2.2.1
  exact ⟨⟨hs.1, (noIkB_kdf _ _).mpr trivial, hf.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hs.2.1, (noIkB_kdf _ _).mpr trivial, hf.2.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hs.2.2, (noIkB_kdf _ _).mpr trivial, hf.2.2, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩⟩

theorem termSafe_createChain (cfg : ProjCfg) {trN tr0 : ExecTrace} {rk theirPk ourSk : DY.Bytes}
    (h1 : TermSafe cfg trN tr0 rk) (h2 : TermSafe cfg trN tr0 theirPk)
    (h3 : TermSafe cfg trN tr0 ourSk) :
    TermSafe cfg trN tr0 (createChain rk theirPk ourSk).1 ∧
    TermSafe cfg trN tr0 (createChain rk theirPk ourSk).2 := by
  have hs := safeTerm_createChain cfg h1.1 h2.1 h3.1
  have hf := fillAllowed_createChain cfg _ h1.2.2.1 h2.2.2.1 h3.2.2.1
  exact ⟨⟨hs.1, (noIkB_kdf _ _).mpr trivial, hf.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hs.2, (noIkB_kdf _ _).mpr trivial, hf.2, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩⟩

theorem termSafe_kdfCk (cfg : ProjCfg) {trN tr0 : ExecTrace} {ck : DY.Bytes}
    (h : TermSafe cfg trN tr0 ck) :
    TermSafe cfg trN tr0 (kdfCk ck).1 ∧ TermSafe cfg trN tr0 (kdfCk ck).2 := by
  have hs := safeTerm_kdfCk cfg h.1
  have hf := fillAllowed_kdfCk cfg _ h.2.2.1
  exact ⟨⟨hs.1, (noIkB_kdf _ _).mpr trivial, hf.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hs.2, (noIkB_kdf _ _).mpr trivial, hf.2, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩⟩

theorem termSafe_chainKeyAt (cfg : ProjCfg) {trN tr0 : ExecTrace} {ck : DY.Bytes}
    (h : TermSafe cfg trN tr0 ck) : ∀ n, TermSafe cfg trN tr0 (chainKeyAt ck n)
  | 0 => h
  | n + 1 => termSafe_chainKeyAt cfg (termSafe_kdfCk cfg h).1 n

theorem termSafe_trMsgKeys (cfg : ProjCfg) {trN tr0 : ExecTrace} {pqSalt seed : DY.Bytes}
    (hp : TermSafe cfg trN tr0 pqSalt) (hs : TermSafe cfg trN tr0 seed) :
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).cipherKey ∧
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).macKey ∧
    TermSafe cfg trN tr0 (trMsgKeys pqSalt seed).iv := by
  have hsf := safeTerm_trMsgKeys cfg hp.1 hs.1
  have hfl := fillAllowed_trMsgKeys cfg _ hp.2.2.1 hs.2.2.1
  exact ⟨⟨hsf.1, (noIkB_kdf _ _).mpr trivial, hfl.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hsf.2.1, (noIkB_kdf _ _).mpr trivial, hfl.2.1, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩,
         ⟨hsf.2.2, (noIkB_kdf _ _).mpr trivial, hfl.2.2, (encapKnown_kdf cfg tr0 _ _).mpr trivial⟩⟩

theorem termSafe_computeMac (cfg : ProjCfg) {trN tr0 : ExecTrace} {mk sIk rIk w : DY.Bytes}
    (h1 : TermSafe cfg trN tr0 mk) (h2 : TermSafe cfg trN tr0 sIk)
    (h3 : TermSafe cfg trN tr0 rIk) (h4 : TermSafe cfg trN tr0 w) :
    TermSafe cfg trN tr0 (computeMac mk sIk rIk w) :=
  ⟨safeTerm_computeMac cfg h1.1 h2.1 h3.1 h4.1,
   (noIkB_trunc _).mpr trivial,
   fillAllowed_computeMac cfg _ h1.2.2.1 h2.2.2.1 h3.2.2.1 h4.2.2.1,
   (encapKnown_trunc cfg tr0 _).mpr trivial⟩

theorem termSafe_spqrInit (cfg : ProjCfg) {trN tr0 : ExecTrace} {a p : DY.Bytes}
    (ha : TermSafe cfg trN tr0 a) (hp : TermSafe cfg trN tr0 p) :
    TermSafe cfg trN tr0 (DY.Spqr.spqrInit a p) :=
  ⟨by unfold DY.Spqr.spqrInit; rw [safeTerm_spqrInit]; exact ⟨ha.1, hp.1⟩,
   by unfold DY.Spqr.spqrInit; rw [noIkB_spqrInit]; exact ⟨ha.2.1, hp.2.1⟩,
   by unfold DY.Spqr.spqrInit; rw [fillAllowed_spqrInit]; exact ⟨ha.2.2.1, hp.2.2.1⟩,
   by unfold DY.Spqr.spqrInit; rw [encapKnown_spqrInit]; exact ⟨ha.2.2.2, hp.2.2.2⟩⟩

theorem termSafe_spqrSend (cfg : ProjCfg) {trN tr0 : ExecTrace} {st coins : DY.Bytes}
    (hst : TermSafe cfg trN tr0 st) (hc : TermSafe cfg trN tr0 coins) :
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).1 ∧
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).2.1 ∧
    TermSafe cfg trN tr0 (DY.Spqr.spqrSend st coins).2.2 := by
  have hs := safeTerm_spqrSend cfg hst.1 hc.1
  have hf := fillAllowed_spqrSend cfg _ hst.2.2.1 hc.2.2.1
  refine ⟨⟨hs.1, by unfold DY.Spqr.spqrSend; dsimp only; rw [noIkB_spqrSendSt]; exact ⟨hst.2.1, hc.2.1⟩,
           hf.1, by unfold DY.Spqr.spqrSend; dsimp only; rw [encapKnown_spqrSendSt]; exact ⟨hst.2.2.2, hc.2.2.2⟩⟩,
          ⟨hs.2.1, ?_, hf.2.1, ?_⟩,
          ⟨hs.2.2, by unfold DY.Spqr.spqrSend; dsimp only; rw [noIkB_spqrSendMsg]; trivial,
           hf.2.2, by unfold DY.Spqr.spqrSend; dsimp only; rw [encapKnown_spqrSendMsg]; trivial⟩⟩
  · unfold DY.Spqr.spqrSend; dsimp only
    cases st.view? DY.Spqr.InitState.SubF
    · rw [noIkB_spqrSendKey]; trivial
    · unfold DY.Spqr.spqrChainKey; rw [noIkB_spqrChainKey]; trivial
  · unfold DY.Spqr.spqrSend; dsimp only
    cases st.view? DY.Spqr.InitState.SubF
    · rw [encapKnown_spqrSendKey]; trivial
    · unfold DY.Spqr.spqrChainKey; rw [encapKnown_spqrChainKey]; trivial

theorem termSafe_spqrRecv (cfg : ProjCfg) {trN tr0 : ExecTrace} {st msg : DY.Bytes}
    {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hst : TermSafe cfg trN tr0 st) (hm : TermSafe cfg trN tr0 msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    TermSafe cfg trN tr0 r.1 ∧ TermSafe cfg trN tr0 r.2 := by
  have hs := safeTerm_spqrRecv cfg hst.1 hm.1 h
  have hf := fillAllowed_spqrRecv cfg _ hst.2.2.1 hm.2.2.1 h
  unfold DY.Spqr.spqrRecv at h
  split at h; cases h
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at h; injection h with hr; subst hr
    exact ⟨⟨hs.1, (noIkB_spqrRecvSt _).mpr ⟨hst.2.1, hm.2.1⟩, hf.1, (encapKnown_spqrRecvSt _ _ _).mpr ⟨hst.2.2.2, hm.2.2.2⟩⟩,
           ⟨hs.2, (noIkB_spqrRecvKey _).mpr trivial, hf.2, (encapKnown_spqrRecvKey _ _ _).mpr trivial⟩⟩
  | some x =>
    rw [hv] at h; dsimp only at h
    cases hd : DY.Spqr.spqrParamsDir? x.params with
    | none => rw [hd] at h; cases h
    | some _ =>
      rw [hd] at h; injection h with hr; subst hr
      refine ⟨⟨hs.1, (noIkB_spqrRecvSt _).mpr ⟨hst.2.1, hm.2.1⟩, hf.1,
               (encapKnown_spqrRecvSt _ _ _).mpr ⟨hst.2.2.2, hm.2.2.2⟩⟩,
              ⟨hs.2, ?_, hf.2, ?_⟩⟩
      · dsimp only; split
        · unfold DY.Spqr.zeroKey; exact (termSafe_literalToBytes cfg trN tr0 _).2.1
        · unfold DY.Spqr.spqrChainKey; rw [noIkB_spqrChainKey]; trivial
      · dsimp only; split
        · unfold DY.Spqr.zeroKey; exact (termSafe_literalToBytes cfg trN tr0 _).2.2.2
        · unfold DY.Spqr.spqrChainKey; rw [encapKnown_spqrChainKey]; trivial

theorem termSafe_normalizeX25519Key (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    (ht : TermSafe cfg trN tr0 t) : TermSafe cfg trN tr0 (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp] at ht
    exact ⟨(safeTerm_var cfg x).mp ht.1, (noIkB_var x).mp ht.2.1,
           (fillAllowed_var cfg _ x).mp ht.2.2.1, (encapKnown_var cfg tr0 x).mp ht.2.2.2⟩

theorem termSafe_parseTrSignalMsg (cfg : ProjCfg) {trN tr0 : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} (hp : parseTrSignalMsg t = some msg) (ht : TermSafe cfg trN tr0 t) :
    TermSafe cfg trN tr0 msg.wire ∧
    TermSafe cfg trN tr0 msg.mac ∧
    TermSafe cfg trN tr0 msg.ratchetKey ∧
    TermSafe cfg trN tr0 msg.ciphertext ∧
    TermSafe cfg trN tr0 msg.pqRatchet := by
  obtain ⟨hteq, x, hwire, hrk, hct, hpq⟩ := parseTrSignalMsg_subterms hp
  rw [hteq] at ht
  have hw : TermSafe cfg trN tr0 msg.wire :=
    ⟨((safeTerm_concat cfg _ _).mp ht.1).1, ((noIkB_concat _ _).mp ht.2.1).1,
     ((fillAllowed_concat cfg _ _ _).mp ht.2.2.1).1, ((encapKnown_concat cfg tr0 _ _).mp ht.2.2.2).1⟩
  have hm : TermSafe cfg trN tr0 msg.mac :=
    ⟨((safeTerm_concat cfg _ _).mp ht.1).2, ((noIkB_concat _ _).mp ht.2.1).2,
     ((fillAllowed_concat cfg _ _ _).mp ht.2.2.1).2, ((encapKnown_concat cfg tr0 _ _).mp ht.2.2.2).2⟩
  have hw' := hw
  rw [hwire] at hw'
  have hs := (safeTerm_trWire cfg x).mp hw'.1
  have hn := (noIkB_trWire x).mp hw'.2.1
  have hf := (fillAllowed_trWire cfg _ x).mp hw'.2.2.1
  have he := (encapKnown_trWire cfg tr0 x).mp hw'.2.2.2
  rw [hrk, hct, hpq] at hs hn hf he
  exact ⟨hw, hm, ⟨hs.1, hn.1, hf.1, he.1⟩, ⟨hs.2.1, hn.2.1, hf.2.1, he.2.1⟩,
    ⟨hs.2.2, hn.2.2, hf.2.2, he.2.2⟩⟩

theorem termSafe_symDec (cfg : ProjCfg) {trN tr0 : ExecTrace} {k iv ct pt : DY.Bytes}
    (hct : TermSafe cfg trN tr0 ct) (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt) :
    TermSafe cfg trN tr0 pt := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec] at hdec
  have hpk := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec hpk
    dsimp only at hdec hpk
    split at hdec
    · next hki =>
      injection hdec with hpt; subst hpt
      have hct_eq : ct = DY.SymEnc.symEnc x.key x.iv x.msg := hpk.symm
      rw [hct_eq] at hct
      exact ⟨((safeTerm_sym cfg x.key x.iv x.msg).mp hct.1).2.2,
             (noIkB_sym x.key x.iv x.msg).mp hct.2.1,
             ((fillAllowed_sym cfg _ x.key x.iv x.msg).mp hct.2.2.1).2.2,
             (encapKnown_sym cfg tr0 x.key x.iv x.msg).mp hct.2.2.2⟩
    · cases hdec

theorem termSafe_bobKemSS (cfg : ProjCfg) {trN tr0 : ExecTrace} {ct : DY.Bytes}
    (hct : TermSafe cfg trN tr0 ct) :
    TermSafe cfg trN tr0
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) ct)).getD
        (DY.PQKem.kemRejKey (randTerm 16 64) ct)) := by
  cases hd : (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes) with
  | none =>
    simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_none]
    have hnf : ¬ isFillKemRej cfg (randTerm 16 64) := fun h => h.1 rfl
    change TermSafe cfg trN tr0 ({ sk := randTerm 16 64, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack
    exact ⟨(safeTerm_kemRej cfg _).mpr ⟨Or.inl rfl, hct.1⟩,
           (noIkB_kemRej _).mpr trivial,
           (fillAllowed_kemRej cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial, hct.2.2.1⟩,
           (encapKnown_kemRej cfg tr0 _).mpr trivial⟩
  | some out =>
    simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_some]
    obtain ⟨e, hct_eq, hout⟩ := kemDecap_eq_some_iff.mp hd
    rw [hct_eq] at hct
    rw [hout]
    change TermSafe cfg trN tr0 ({ pk := DY.PQKem.kemPk (randTerm 16 64), entropy := e } :
      DY.PQKem.Encap.SubF DY.Bytes).pack at hct
    change TermSafe cfg trN tr0 ({ pk := DY.PQKem.kemPk (randTerm 16 64), entropy := e } :
      DY.PQKem.SharedSecret.SubF DY.Bytes).pack
    exact ⟨(safeTerm_kemSS cfg _).mpr ((safeTerm_kemEncap cfg _).mp hct.1),
           (noIkB_kemSS _).mpr trivial,
           (fillAllowed_kemSS cfg _ _).mpr ((fillAllowed_kemEncap cfg _ _).mp hct.2.2.1),
           (encapKnown_kemSS cfg tr0 _).mpr trivial⟩

@[expose] def RecvChainSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (c : RecvChain) : Prop :=
  TermSafe cfg trN tr0 c.ratchetKey ∧ TermSafe cfg trN tr0 c.chainKey

@[expose] def TRStateSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (st : TRState) : Prop :=
  TermSafe cfg trN tr0 st.myIk ∧
  TermSafe cfg trN tr0 st.peerIk ∧
  TermSafe cfg trN tr0 st.rk ∧
  TermSafe cfg trN tr0 st.dhs ∧
  TermSafe cfg trN tr0 st.cks ∧
  TermSafe cfg trN tr0 st.sid ∧
  TermSafe cfg trN tr0 st.spqr ∧
  ∀ c ∈ st.recv, RecvChainSafe cfg trN tr0 c

theorem trStateSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {st : TRState} (h : TRStateSafe cfg trN tr0 st) :
    TRStateSafe cfg trN' tr0' st :=
  ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1, termSafe_mono cfg hN h0 h.2.2.1,
   termSafe_mono cfg hN h0 h.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.1,
   termSafe_mono cfg hN h0 h.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.1,
   fun c hc => ⟨termSafe_mono cfg hN h0 (h.2.2.2.2.2.2.2 c hc).1,
                termSafe_mono cfg hN h0 (h.2.2.2.2.2.2.2 c hc).2⟩⟩

@[expose] def TREventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : TREvent → Prop
  | .InitSession _ _ a b => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .Sent _ _ a _ b => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .Received _ _ a _ b => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .DHRatchet _ _ a b => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .ExposedRK s a _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .ExposedDHs s a _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .ExposedCKs s a _ _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .ExposedCKr s a _ _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .ExposedMK s a _ _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .ExposedSpqr s a _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .HonestDH s a _ => TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a
  | .MessageKey s _ a b _ _ _ =>
    TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .SkippedKeyStored s a _ b _ _ =>
    TermSafe cfg trN tr0 s.sid ∧ TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .SkippedKeyUsed s _ => TermSafe cfg trN tr0 s.sid

theorem trEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : TREvent} (h : TREventSafe cfg trN tr0 ev) :
    TREventSafe cfg trN' tr0' ev := by
  cases ev <;> simp only [TREventSafe] at h ⊢
  all_goals
    first
    | exact termSafe_mono cfg hN h0 h
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2⟩
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1, termSafe_mono cfg hN h0 h.2.2⟩

@[expose] def PQXDHEventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : PQXDHEvent → Prop
  | .IdentityRegistered _ a b _ => TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b
  | .SignedPrekeyPublished _ a => TermSafe cfg trN tr0 a
  | .PQPrekeyPublished _ a => TermSafe cfg trN tr0 a
  | .OneTimePrekeyPublished _ a => TermSafe cfg trN tr0 a
  | .AliceDone _ _ a b c d o e f k =>
    TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b ∧ TermSafe cfg trN tr0 c ∧
    TermSafe cfg trN tr0 d ∧ (∀ x, o = some x → TermSafe cfg trN tr0 x) ∧
    TermSafe cfg trN tr0 e ∧ TermSafe cfg trN tr0 f ∧
    TermSafe cfg trN tr0 k.rk ∧ TermSafe cfg trN tr0 k.ck ∧ TermSafe cfg trN tr0 k.pqr
  | .BobDone _ _ a b c d o e f k =>
    TermSafe cfg trN tr0 a ∧ TermSafe cfg trN tr0 b ∧ TermSafe cfg trN tr0 c ∧
    TermSafe cfg trN tr0 d ∧ (∀ x, o = some x → TermSafe cfg trN tr0 x) ∧
    TermSafe cfg trN tr0 e ∧ TermSafe cfg trN tr0 f ∧
    TermSafe cfg trN tr0 k.rk ∧ TermSafe cfg trN tr0 k.ck ∧ TermSafe cfg trN tr0 k.pqr
  | .CompromisedIK _ a => TermSafe cfg trN tr0 a
  | .CompromisedSPK _ a => TermSafe cfg trN tr0 a
  | .CompromisedPQSPK _ a => TermSafe cfg trN tr0 a
  | .CompromisedOPK _ a => TermSafe cfg trN tr0 a
  | .BrokenDH => True
  | .BrokenKEM => True
  | .OPKUsed _ a => TermSafe cfg trN tr0 a

theorem pqxdhEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : PQXDHEvent} (h : PQXDHEventSafe cfg trN tr0 ev) :
    PQXDHEventSafe cfg trN' tr0' ev := by
  cases ev <;> simp only [PQXDHEventSafe] at h ⊢
  all_goals
    first
    | exact trivial
    | exact termSafe_mono cfg hN h0 h
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2⟩
    | exact ⟨termSafe_mono cfg hN h0 h.1, termSafe_mono cfg hN h0 h.2.1,
        termSafe_mono cfg hN h0 h.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.1,
        fun x hx => termSafe_mono cfg hN h0 (h.2.2.2.2.1 x hx),
        termSafe_mono cfg hN h0 h.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.1,
        termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.1, termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hN h0 h.2.2.2.2.2.2.2.2.2⟩

@[expose] def ComposedEventSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) : ComposedEvent → Prop
  | .HandshakeSession s _ => TermSafe cfg trN tr0 s.sid

theorem composedEventSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {ev : ComposedEvent}
    (h : ComposedEventSafe cfg trN tr0 ev) :
    ComposedEventSafe cfg trN' tr0' ev := by
  cases ev; exact termSafe_mono cfg hN h0 h

/-- Lockstep trace simulation relation between keygen trace `trN` and padded legacy trace `tr0`. -/
structure TraceRel (cfg : ProjCfg) (trN tr0 : ExecTrace) : Prop where
  len_eq : tr0.length = trN.length
  base_le : baseTotal cfg.w.withOpk ≤ trN.length
  net_proj : ∀ i m, trN.getMessageSentAt i = some m →
    tr0.getMessageSentAt i = some (projTerm cfg m)
  net_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    tr0.getMessageSentAt i = (trN.getMessageSentAt i).map (projTerm cfg)
  base_knows_fwd : ∀ b, trN.BaseAttackerKnows b → ProjKnowsInv cfg trN tr0 b
  net_bwd : ∀ b, tr0.BaseAttackerKnows b →
    PureLitConcat b ∨
    ∃ m, b = projTerm cfg m ∧ m.AttackerKnows trN ∧
      SafeTerm cfg m ∧ termDepth m ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows trN) m
  extra_known : ExtraSetupKnown cfg trN
  rnd_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    (tr0.at? i : Option DY.Random.ExecEntryT) = (trN.at? i : Option DY.Random.ExecEntryT)
  pqSt_lt : ∀ i, i < baseLen cfg.w.withOpk →
    tr0.getLocalStateAt PQXDHState i = trN.getLocalStateAt PQXDHState i
  pqSt_ge : ∀ i, baseLen cfg.w.withOpk ≤ i →
    tr0.getLocalStateAt PQXDHState i = none
  pqSt_trN : ∀ i ls, trN.getLocalStateAt PQXDHState i = some ls →
    (i = 4 ∧ ls = ⟨cfg.ks.alice, { kind := .identity, sk := randTerm 0 32 }⟩) ∨
    (i = 9 ∧ ls = ⟨cfg.ks.bob, { kind := .identity, sk := randTerm 5 32 }⟩) ∨
    (i = 13 ∧ ls = ⟨cfg.ks.bob, { kind := .signedPrekey, sk := randTerm 10 32 }⟩) ∨
    (i = 19 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 16 64 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 24 ∧ ls = ⟨cfg.ks.bob, { kind := .oneTimePrekey, sk := randTerm 22 32 }⟩) ∨
    (cfg.w.withOpk = true ∧ i = 29 ∧ ls = ⟨cfg.ks.bob, { kind := .pqPrekey, sk := randTerm 26 64 }⟩) ∨
    (i = cfg.baseA + 3 ∧ ls = ⟨cfg.ks.alice, { kind := .signedPrekey, sk := randTerm cfg.baseA 32 }⟩) ∨
    (i = cfg.baseA + 9 ∧ ls = ⟨cfg.ks.alice, { kind := .pqPrekey, sk := randTerm (cfg.baseA + 6) 64 }⟩)
  trSt_eq : ∀ i, tr0.getLocalStateAt TRState i =
    (trN.getLocalStateAt TRState i).map (fun ls => { ls with state := projTRState cfg ls.state })
  trSt_safe : ∀ i ls, trN.getLocalStateAt TRState i = some ls →
    TRStateSafe cfg trN tr0 ls.state
  trEv_eq : ∀ i, tr0.getEventAt TREvent i = (trN.getEventAt TREvent i).map (projTREvent cfg)
  trEv_safe : ∀ i ev, trN.getEventAt TREvent i = some ev → TREventSafe cfg trN tr0 ev
  cEv_eq : ∀ i, tr0.getEventAt ComposedEvent i =
    (trN.getEventAt ComposedEvent i).map (projComposedEvent cfg)
  cEv_safe : ∀ i ev, trN.getEventAt ComposedEvent i = some ev → ComposedEventSafe cfg trN tr0 ev
  pqEv_lt : ∀ i, i < baseLen cfg.w.withOpk →
    tr0.getEventAt PQXDHEvent i = (trN.getEventAt PQXDHEvent i).map (projPQXDHEvent cfg)
  pqEv_mid : ∀ i, baseLen cfg.w.withOpk ≤ i → i < baseTotal cfg.w.withOpk →
    tr0.getEventAt PQXDHEvent i = none ∧
    ∀ ev, trN.getEventAt PQXDHEvent i = some ev →
      (∃ b s, ev = .SignedPrekeyPublished b s) ∨ (∃ b s, ev = .PQPrekeyPublished b s)
  pqEv_ge : ∀ i, baseTotal cfg.w.withOpk ≤ i →
    tr0.getEventAt PQXDHEvent i = (trN.getEventAt PQXDHEvent i).map (projPQXDHEvent cfg)
  pqEv_safe : ∀ i ev, trN.getEventAt PQXDHEvent i = some ev →
    (i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i) →
    PQXDHEventSafe cfg trN tr0 ev
  idReg_eq : ∀ i p ik vk hon,
    trN.getEventAt PQXDHEvent i = some (.IdentityRegistered p ik vk hon) →
    (i = 1 ∧ p = cfg.ks.alice ∧ ik = DY.DiffieHellman.dhPk (randTerm 0 32) ∧
      vk = DY.Signature.vk (randTerm 0 32) ∧ hon = true) ∨
    (i = 6 ∧ p = cfg.ks.bob ∧ ik = DY.DiffieHellman.dhPk (randTerm 5 32) ∧
      vk = DY.Signature.vk (randTerm 5 32) ∧ hon = true)
  bobDone_lr : ∀ i b a ikB ikA spk pqpk opk ek ct keys,
    trN.getEventAt PQXDHEvent i = some (.BobDone b a ikB ikA spk pqpk opk ek ct keys) →
    pqpk = DY.PQKem.kemPk (randTerm 16 64)

theorem traceRel_attackerKnows_fwd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {b : DY.Bytes} (hk : b.AttackerKnows trN) :
    ProjKnowsInv cfg trN tr0 b :=
  projTerm_attackerKnows_inv cfg hr.base_knows_fwd hk

theorem traceRel_attackerKnows_bwd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) {b : DY.Bytes} (hk : b.AttackerKnows tr0) :
    (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN := by
  refine unprojTerm_attackerKnows cfg hr.extra_known (fun x hx => ?_) hk
  rcases hr.net_bwd x hx with hpure | ⟨m, rfl, hkm, hs, hd, hf⟩
  · exact unprojTerm_pureLitConcat_attackerKnows cfg hr.extra_known hpure
  · rw [unprojTerm_projTerm cfg _ hM m hs hd hf]
    exact hkm

theorem traceRel_getMessageSentAt_inv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {i : Nat} {m : DY.Bytes} (hm : trN.getMessageSentAt i = some m) :
    ProjKnowsInv cfg trN tr0 m := by
  have hk : m.AttackerKnows trN :=
    DY.Trace.MessageSentAt_implies_AttackerKnows trN m i
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt m i trN).mpr hm)
  exact traceRel_attackerKnows_fwd hr hk

/-! ### 6 Single-Entry Lockstep Append Lemmas -/

private theorem append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem setupTr4_length (a b : Participant) : (setupTr4 a b).length = 22 := by
  simp [setupTr4, Symbolic.Swarm.CREF.TR.setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length,
    DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem setupTr5_length (a b : Participant) : (setupTr5 a b).length = 26 := by
  simp [setupTr5, setupTr4_length, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

abbrev netE (m : DY.Bytes) : DY.Network.ExecEntryT := ⟨m⟩
abbrev rndE (n : Nat) : DY.Random.ExecEntryT := ⟨n⟩
abbrev pqEvE (ev : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent := ⟨ev⟩
abbrev trEvE (ev : TREvent) : DY.ProtocolEvent.ExecEntryT TREvent := ⟨ev⟩
abbrev cEvE (ev : ComposedEvent) : DY.ProtocolEvent.ExecEntryT ComposedEvent := ⟨ev⟩
abbrev trStE (me : Participant) (st : TRState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) :=
  ⟨⟨me, st⟩⟩

private theorem getMessageSentAt_append_self (tr : ExecTrace) (m : DY.Bytes) :
    (tr.append (netE m)).getMessageSentAt tr.length = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1, at?_append_eq tr (netE m)]

private theorem getMessageSentAt_append_of_lt {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    (tr.append e).getMessageSentAt i = tr.getMessageSentAt i := by
  rw [DY.Trace.getMessageSentAt_eq_1, DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt tr e hi]

private theorem getMessageSentAt_append_other {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Network.ExecEntryT) = none) (i : Nat) :
    (tr.append e).getMessageSentAt i = tr.getMessageSentAt i := by
  rw [DY.Trace.getMessageSentAt_eq_1, DY.Trace.getMessageSentAt_eq_1]
  by_cases hi : i < tr.length
  · rw [at?_append_of_lt tr e hi]
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_proj tr e heq none hnone]
      simp only [DY.Trace.at?, hi, ↓reduceDIte]
    · have hgt : ¬ i < (tr.append e).length := by rw [append_length]; omega
      simp only [DY.Trace.at?, hi, hgt, ↓reduceDIte]

private theorem getEventAt_append_self {Ev : Type}
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)).getEventAt Ev tr.length = some ev := by
  rw [DY.Trace.getEventAt_eq_1, at?_append_eq tr (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)]

private theorem getEventAt_append_of_lt {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    (tr.append e).getEventAt Ev i = tr.getEventAt Ev i := by
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1, at?_append_of_lt tr e hi]

private theorem getEventAt_append_other {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none) (i : Nat) :
    (tr.append e).getEventAt Ev i = tr.getEventAt Ev i := by
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1]
  by_cases hi : i < tr.length
  · rw [at?_append_of_lt tr e hi]
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_proj tr e heq none hnone]
      simp only [DY.Trace.at?, hi, ↓reduceDIte]
    · have hgt : ¬ i < (tr.append e).length := by rw [append_length]; omega
      simp only [DY.Trace.at?, hi, hgt, ↓reduceDIte]

private theorem getLocalStateAt_append_self {S : Type}
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))] (tr : ExecTrace) (me : Participant) (st : S) :
    DY.ExecTrace.getLocalStateAt S
      (tr.append (⟨⟨me, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))) tr.length = some ⟨me, st⟩ := by
  unfold DY.ExecTrace.getLocalStateAt
  rw [at?_append_eq tr (⟨⟨me, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState S))]
  rfl

private theorem getLocalStateAt_append_of_lt {E S : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    DY.ExecTrace.getLocalStateAt S (tr.append e) i = tr.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt
  rw [at?_append_of_lt tr e hi]

private theorem getLocalStateAt_append_other {E S : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))) = none) (i : Nat) :
    DY.ExecTrace.getLocalStateAt S (tr.append e) i = tr.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt
  by_cases hi : i < tr.length
  · rw [at?_append_of_lt tr e hi]
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_proj tr e heq none hnone]
      simp only [DY.Trace.at?, hi, ↓reduceDIte]
    · have hgt : ¬ i < (tr.append e).length := by rw [append_length]; omega
      simp only [DY.Trace.at?, hi, hgt, ↓reduceDIte]

private theorem at?_append_other_same {E E2 : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option E2) = none) (i : Nat) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  by_cases hi : i < tr.length
  · exact at?_append_of_lt tr e hi
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_proj tr e heq none hnone]
      simp only [DY.Trace.at?, hi, ↓reduceDIte]
    · have hgt : ¬ i < (tr.append e).length := by rw [append_length]; omega
      simp only [DY.Trace.at?, hi, hgt, ↓reduceDIte]

/-- 1. Append `NetE m` to `trN` and `NetE (projTerm cfg m)` to `tr0`. -/
theorem traceRel_append_net {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {m : DY.Bytes}
    (hm : TermSafe cfg trN tr0 m) (hd : termDepth m ≤ cfg.M) :
    TraceRel cfg (trN.append (netE m)) (tr0.append (netE (projTerm cfg m))) := by
  have hleN : trN ≤ trN.append (NetE m) := DY.Trace.append_le trN (NetE m)
  have hle0 : tr0 ≤ tr0.append (NetE (projTerm cfg m)) := DY.Trace.append_le tr0 _
  have hm' : TermSafe cfg (trN.append (NetE m)) (tr0.append (NetE (projTerm cfg m))) m :=
    termSafe_mono cfg hleN hle0 hm
  have hkmN : m.AttackerKnows (trN.append (NetE m)) :=
    DY.Trace.MessageSentAt_implies_AttackerKnows _ m trN.length
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ _).mpr (getMessageSentAt_append_self trN m))
  have hkm0 : (projTerm cfg m).AttackerKnows (tr0.append (NetE (projTerm cfg m))) :=
    DY.Trace.MessageSentAt_implies_AttackerKnows _ (projTerm cfg m) tr0.length
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt _ _ _).mpr (getMessageSentAt_append_self tr0 _))
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; have := hr.base_le; omega
      net_proj := fun i x hx => by
        by_cases hi : i < trN.length
        · rw [getMessageSentAt_append_of_lt trN _ hi] at hx
          rw [getMessageSentAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hi)]
          exact hr.net_proj i x hx
        · by_cases heq : i = trN.length
          · subst heq
            rw [getMessageSentAt_append_self] at hx
            injection hx with hxm; subst hxm
            rw [← hr.len_eq, getMessageSentAt_append_self]
          · exfalso
            rw [DY.Trace.getMessageSentAt_eq_1] at hx
            have hgt : ¬ i < (trN.append (NetE m)).length := by rw [append_length]; omega
            simp only [DY.Trace.at?, hgt, ↓reduceDIte] at hx; cases hx
      net_ge := fun i hi => by
        by_cases hlt : i < trN.length
        · rw [getMessageSentAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hlt),
              getMessageSentAt_append_of_lt trN _ hlt]
          exact hr.net_ge i hi
        · by_cases heq : i = trN.length
          · subst heq; rw [getMessageSentAt_append_self trN m, ← hr.len_eq, getMessageSentAt_append_self tr0 _]; rfl
          · have hgtN : ¬ i < (trN.append (NetE m)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (NetE (projTerm cfg m))).length := by
              rw [append_length, hr.len_eq]; omega
            simp only [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?, hgtN, hgt0, ↓reduceDIte, Option.map_none]
      base_knows_fwd := fun b hb => by
        rcases (baseAttackerKnows_append_net trN m b).mp hb with rfl | hb'
        · exact ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2, hkm0⟩
        · exact projKnowsInv_mono cfg hleN hle0 (hr.base_knows_fwd b hb')
      net_bwd := fun b hb => by
        rcases (baseAttackerKnows_append_net tr0 (projTerm cfg m) b).mp hb with rfl | hb'
        · exact Or.inr ⟨m, rfl, hkmN, hm'.1, hd, hm'.2.2.1⟩
        · rcases hr.net_bwd b hb' with hp | ⟨u, rfl, hku, hs, hdu, hf⟩
          · exact Or.inl hp
          · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
              fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]
        exact hr.rnd_ge i hi
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.trSt_eq i
      trSt_safe := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
      trEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.trEv_eq i
      trEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i ev hev)
      cEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.cEv_eq i
      cEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i ev hev)
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_other tr0 _ rfl]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev hev => ?_⟩
        rw [getEventAt_append_other trN _ rfl] at hev
        exact (hr.pqEv_mid i h1 h2).2 ev hev
      pqEv_ge := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_ge i hi
      pqEv_safe := fun i ev hev hrange => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev hev hrange)
      idReg_eq := fun i p ik vk hon h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.idReg_eq i p ik vk hon h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h }

/-- 2. Append `RndE n` to both `trN` and `tr0`. -/
theorem traceRel_append_rnd {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (n : Nat) :
    TraceRel cfg (trN.append (rndE n)) (tr0.append (rndE n)) := by
  have hleN : trN ≤ trN.append (RndE n) := DY.Trace.append_le trN (RndE n)
  have hle0 : tr0 ≤ tr0.append (RndE n) := DY.Trace.append_le tr0 (RndE n)
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; have := hr.base_le; omega
      net_proj := fun i m hm => by
        rw [getMessageSentAt_append_other trN _ rfl] at hm
        rw [getMessageSentAt_append_other tr0 _ rfl]
        exact hr.net_proj i m hm
      net_ge := fun i hi => by
        rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]
        exact hr.net_ge i hi
      base_knows_fwd := fun b hb =>
        projKnowsInv_mono cfg hleN hle0
          (hr.base_knows_fwd b ((baseAttackerKnows_append_rnd trN n b).mp hb))
      net_bwd := fun b hb => by
        rcases hr.net_bwd b ((baseAttackerKnows_append_rnd tr0 n b).mp hb) with
          hp | ⟨u, rfl, hku, hs, hdu, hf⟩
        · exact Or.inl hp
        · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
            fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        by_cases hlt : i < trN.length
        · rw [at?_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hlt), at?_append_of_lt trN _ hlt]
          exact hr.rnd_ge i hi
        · by_cases heq : i = trN.length
          · subst heq; rw [at?_append_eq trN _, ← hr.len_eq, at?_append_eq tr0 _]
          · have hgtN : ¬ i < (trN.append (RndE n)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (RndE n)).length := by rw [append_length, hr.len_eq]; omega
            simp only [DY.Trace.at?, hgtN, hgt0, ↓reduceDIte]
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.trSt_eq i
      trSt_safe := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
      trEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.trEv_eq i
      trEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i ev hev)
      cEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.cEv_eq i
      cEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i ev hev)
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_other tr0 _ rfl]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev hev => ?_⟩
        rw [getEventAt_append_other trN _ rfl] at hev
        exact (hr.pqEv_mid i h1 h2).2 ev hev
      pqEv_ge := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_ge i hi
      pqEv_safe := fun i ev hev hrange => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev hev hrange)
      idReg_eq := fun i p ik vk hon h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.idReg_eq i p ik vk hon h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h }

/-- 3. Append `trEvE ev` to `trN` and `trEvE (projTREvent cfg ev)` to `tr0`. -/
theorem traceRel_append_trEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : TREvent} (hev : TREventSafe cfg trN tr0 ev) :
    TraceRel cfg (trN.append (trEvE ev)) (tr0.append (trEvE (projTREvent cfg ev))) := by
  have hleN : trN ≤ trN.append (trEvE ev) := DY.Trace.append_le trN _
  have hle0 : tr0 ≤ tr0.append (trEvE (projTREvent cfg ev)) := DY.Trace.append_le tr0 _
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; have := hr.base_le; omega
      net_proj := fun i m hm => by
        rw [getMessageSentAt_append_other trN _ rfl] at hm
        rw [getMessageSentAt_append_other tr0 _ rfl]
        exact hr.net_proj i m hm
      net_ge := fun i hi => by
        rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]
        exact hr.net_ge i hi
      base_knows_fwd := fun b hb =>
        projKnowsInv_mono cfg hleN hle0
          (hr.base_knows_fwd b ((baseAttackerKnows_append_trEv trN ev b).mp hb))
      net_bwd := fun b hb => by
        rcases hr.net_bwd b ((baseAttackerKnows_append_trEv tr0 (projTREvent cfg ev) b).mp hb) with
          hp | ⟨u, rfl, hku, hs, hdu, hf⟩
        · exact Or.inl hp
        · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
            fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]
        exact hr.rnd_ge i hi
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.trSt_eq i
      trSt_safe := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
      trEv_eq := fun i => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hlt),
              getEventAt_append_of_lt trN _ hlt]
          exact hr.trEv_eq i
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self trN ev, ← hr.len_eq, getEventAt_append_self tr0 _]; rfl
          · have hgtN : ¬ i < (trN.append (trEvE ev)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (trEvE (projTREvent cfg ev))).length := by
              rw [append_length, hr.len_eq]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, hgt0, ↓reduceDIte, Option.map_none]
      trEv_safe := fun i e he => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt trN _ hlt] at he
          exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i e he)
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self] at he; injection he with h; subst h
            exact trEventSafe_mono cfg hleN hle0 hev
          · exfalso
            have hgtN : ¬ i < (trN.append (trEvE ev)).length := by rw [append_length]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, ↓reduceDIte] at he; cases he
      cEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.cEv_eq i
      cEv_safe := fun i ev' hev' => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i ev' hev')
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_other tr0 _ rfl]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev' hev' => ?_⟩
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact (hr.pqEv_mid i h1 h2).2 ev' hev'
      pqEv_ge := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_ge i hi
      pqEv_safe := fun i ev' hev' hrange => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev' hev' hrange)
      idReg_eq := fun i p ik vk hon h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.idReg_eq i p ik vk hon h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h }

/-- 4. Append `EvE ev` to `trN` and `EvE (projPQXDHEvent cfg ev)` to `tr0`. -/
theorem traceRel_append_pqEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : PQXDHEvent}
    (hev : PQXDHEventSafe cfg trN tr0 ev)
    (hNoId : ∀ p ik vk hon, ev ≠ .IdentityRegistered p ik vk hon)
    (hBobLr : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev = .BobDone b a ikB ikA spk pqpk opk ek ct keys → pqpk = DY.PQKem.kemPk (randTerm 16 64)) :
    TraceRel cfg (trN.append (pqEvE ev)) (tr0.append (pqEvE (projPQXDHEvent cfg ev))) := by
  have hleN : trN ≤ trN.append (EvE ev) := DY.Trace.append_le trN _
  have hle0 : tr0 ≤ tr0.append (EvE (projPQXDHEvent cfg ev)) := DY.Trace.append_le tr0 _
  have hbt : baseTotal cfg.w.withOpk ≤ trN.length := hr.base_le
  have hbl_lt : baseLen cfg.w.withOpk < baseTotal cfg.w.withOpk := by
    unfold baseTotal extraDelta; cases cfg.w.withOpk <;> decide
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; omega
      net_proj := fun i m hm => by
        rw [getMessageSentAt_append_other trN _ rfl] at hm
        rw [getMessageSentAt_append_other tr0 _ rfl]
        exact hr.net_proj i m hm
      net_ge := fun i hi => by
        rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]
        exact hr.net_ge i hi
      base_knows_fwd := fun b hb =>
        projKnowsInv_mono cfg hleN hle0
          (hr.base_knows_fwd b ((baseAttackerKnows_append_ev trN ev b).mp hb))
      net_bwd := fun b hb => by
        rcases hr.net_bwd b ((baseAttackerKnows_append_ev tr0 (projPQXDHEvent cfg ev) b).mp hb) with
          hp | ⟨u, rfl, hku, hs, hdu, hf⟩
        · exact Or.inl hp
        · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
            fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]
        exact hr.rnd_ge i hi
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.trSt_eq i
      trSt_safe := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
      trEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.trEv_eq i
      trEv_safe := fun i ev' hev' => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i ev' hev')
      cEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.cEv_eq i
      cEv_safe := fun i ev' hev' => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i ev' hev')
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; omega),
            getEventAt_append_of_lt trN _ (by omega)]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; omega)]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev' hev' => ?_⟩
        rw [getEventAt_append_of_lt trN _ (by omega)] at hev'
        exact (hr.pqEv_mid i h1 h2).2 ev' hev'
      pqEv_ge := fun i hi => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hlt),
              getEventAt_append_of_lt trN _ hlt]
          exact hr.pqEv_ge i hi
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self trN ev, ← hr.len_eq, getEventAt_append_self tr0 _]; rfl
          · have hgtN : ¬ i < (trN.append (EvE ev)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (EvE (projPQXDHEvent cfg ev))).length := by
              rw [append_length, hr.len_eq]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, hgt0, ↓reduceDIte, Option.map_none]
      pqEv_safe := fun i ev' hev' hrange => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt trN _ hlt] at hev'
          exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev' hev' hrange)
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self] at hev'; injection hev' with h; subst h
            exact pqxdhEventSafe_mono cfg hleN hle0 hev
          · exfalso
            have hgtN : ¬ i < (trN.append (EvE ev)).length := by rw [append_length]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, ↓reduceDIte] at hev'; cases hev'
      idReg_eq := fun i p ik vk hon h => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt trN _ hlt] at h
          exact hr.idReg_eq i p ik vk hon h
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self] at h; injection h with h
            exact absurd h (hNoId p ik vk hon)
          · exfalso
            have hgtN : ¬ i < (trN.append (EvE ev)).length := by rw [append_length]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, ↓reduceDIte] at h; cases h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt trN _ hlt] at h
          exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self] at h; injection h with h
            exact hBobLr b a ikB ikA spk pqpk opk ek ct keys h
          · exfalso
            have hgtN : ¬ i < (trN.append (EvE ev)).length := by rw [append_length]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, ↓reduceDIte] at h; cases h }

/-- 5. Append `cEvE ev` to `trN` and `cEvE (projComposedEvent cfg ev)` to `tr0`. -/
theorem traceRel_append_cEv {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {ev : ComposedEvent} (hev : ComposedEventSafe cfg trN tr0 ev) :
    TraceRel cfg (trN.append (cEvE ev)) (tr0.append (cEvE (projComposedEvent cfg ev))) := by
  have hleN : trN ≤ trN.append (cEvE ev) := DY.Trace.append_le trN _
  have hle0 : tr0 ≤ tr0.append (cEvE (projComposedEvent cfg ev)) := DY.Trace.append_le tr0 _
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; have := hr.base_le; omega
      net_proj := fun i m hm => by
        rw [getMessageSentAt_append_other trN _ rfl] at hm
        rw [getMessageSentAt_append_other tr0 _ rfl]
        exact hr.net_proj i m hm
      net_ge := fun i hi => by
        rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]
        exact hr.net_ge i hi
      base_knows_fwd := fun b hb =>
        projKnowsInv_mono cfg hleN hle0
          (hr.base_knows_fwd b ((baseAttackerKnows_append_cEv trN ev b).mp hb))
      net_bwd := fun b hb => by
        rcases hr.net_bwd b ((baseAttackerKnows_append_cEv tr0 (projComposedEvent cfg ev) b).mp hb) with
          hp | ⟨u, rfl, hku, hs, hdu, hf⟩
        · exact Or.inl hp
        · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
            fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]
        exact hr.rnd_ge i hi
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.trSt_eq i
      trSt_safe := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
      trEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.trEv_eq i
      trEv_safe := fun i ev' hev' => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i ev' hev')
      cEv_eq := fun i => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt tr0 _ (by rw [hr.len_eq]; exact hlt),
              getEventAt_append_of_lt trN _ hlt]
          exact hr.cEv_eq i
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self trN ev, ← hr.len_eq, getEventAt_append_self tr0 _]; rfl
          · have hgtN : ¬ i < (trN.append (cEvE ev)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (cEvE (projComposedEvent cfg ev))).length := by
              rw [append_length, hr.len_eq]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, hgt0, ↓reduceDIte, Option.map_none]
      cEv_safe := fun i e he => by
        by_cases hlt : i < trN.length
        · rw [getEventAt_append_of_lt trN _ hlt] at he
          exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i e he)
        · by_cases heq : i = trN.length
          · subst heq; rw [getEventAt_append_self] at he; injection he with h; subst h
            exact composedEventSafe_mono cfg hleN hle0 hev
          · exfalso
            have hgtN : ¬ i < (trN.append (cEvE ev)).length := by rw [append_length]; omega
            simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hgtN, ↓reduceDIte] at he; cases he
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_other tr0 _ rfl]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev' hev' => ?_⟩
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact (hr.pqEv_mid i h1 h2).2 ev' hev'
      pqEv_ge := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_ge i hi
      pqEv_safe := fun i ev' hev' hrange => by
        rw [getEventAt_append_other trN _ rfl] at hev'
        exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev' hev' hrange)
      idReg_eq := fun i p ik vk hon h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.idReg_eq i p ik vk hon h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h }

/-- 6. Append `trStE me st` to `trN` and `trStE me (projTRState cfg st)` to `tr0`. -/
theorem traceRel_append_trSt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (me : Participant) {st : TRState}
    (hst : TRStateSafe cfg trN tr0 st) :
    TraceRel cfg (trN.append (trStE me st)) (tr0.append (trStE me (projTRState cfg st))) := by
  have hleN : trN ≤ trN.append (trStE me st) := DY.Trace.append_le trN _
  have hle0 : tr0 ≤ tr0.append (trStE me (projTRState cfg st)) := DY.Trace.append_le tr0 _
  refine
    { len_eq := by rw [append_length, append_length, hr.len_eq]
      base_le := by rw [append_length]; have := hr.base_le; omega
      net_proj := fun i m hm => by
        rw [getMessageSentAt_append_other trN _ rfl] at hm
        rw [getMessageSentAt_append_other tr0 _ rfl]
        exact hr.net_proj i m hm
      net_ge := fun i hi => by
        rw [getMessageSentAt_append_other tr0 _ rfl, getMessageSentAt_append_other trN _ rfl]
        exact hr.net_ge i hi
      base_knows_fwd := fun b hb =>
        projKnowsInv_mono cfg hleN hle0
          (hr.base_knows_fwd b ((baseAttackerKnows_append_trSt trN me st b).mp hb))
      net_bwd := fun b hb => by
        rcases hr.net_bwd b ((baseAttackerKnows_append_trSt tr0 me (projTRState cfg st) b).mp hb) with
          hp | ⟨u, rfl, hku, hs, hdu, hf⟩
        · exact Or.inl hp
        · exact Or.inr ⟨u, rfl, DY.Bytes.AttackerKnows_le _ _ _ hleN hku, hs, hdu,
            fillAllowed_mono cfg (fun _ h => DY.Bytes.AttackerKnows_le _ _ _ hleN h) u hf⟩
      extra_known := extraSetupKnown_mono cfg hleN hr.extra_known
      rnd_ge := fun i hi => by
        rw [at?_append_other_same tr0 _ rfl, at?_append_other_same trN _ rfl]
        exact hr.rnd_ge i hi
      pqSt_lt := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl, getLocalStateAt_append_other trN _ rfl]
        exact hr.pqSt_lt i hi
      pqSt_ge := fun i hi => by
        rw [getLocalStateAt_append_other tr0 _ rfl]
        exact hr.pqSt_ge i hi
      pqSt_trN := fun i ls hls => by
        rw [getLocalStateAt_append_other trN _ rfl] at hls
        exact hr.pqSt_trN i ls hls
      trSt_eq := fun i => by
        by_cases hlt : i < trN.length
        · rw [getLocalStateAt_append_of_lt (S := TRState) tr0 _ (by rw [hr.len_eq]; exact hlt),
              getLocalStateAt_append_of_lt (S := TRState) trN _ hlt]
          exact hr.trSt_eq i
        · by_cases heq : i = trN.length
          · subst heq
            rw [getLocalStateAt_append_self trN me st, ← hr.len_eq,
                getLocalStateAt_append_self tr0 me (projTRState cfg st)]
            rfl
          · have hgtN : ¬ i < (trN.append (trStE me st)).length := by rw [append_length]; omega
            have hgt0 : ¬ i < (tr0.append (trStE me (projTRState cfg st))).length := by
              rw [append_length, hr.len_eq]; omega
            simp only [DY.ExecTrace.getLocalStateAt, DY.Trace.at?, hgtN, hgt0, ↓reduceDIte, Option.map_none]
      trSt_safe := fun i ls hls => by
        by_cases hlt : i < trN.length
        · rw [getLocalStateAt_append_of_lt (S := TRState) trN _ hlt] at hls
          exact trStateSafe_mono cfg hleN hle0 (hr.trSt_safe i ls hls)
        · by_cases heq : i = trN.length
          · subst heq; rw [getLocalStateAt_append_self] at hls; injection hls with h; subst h
            exact trStateSafe_mono cfg hleN hle0 hst
          · exfalso
            have hgtN : ¬ i < (trN.append (trStE me st)).length := by rw [append_length]; omega
            simp only [DY.ExecTrace.getLocalStateAt, DY.Trace.at?, hgtN, ↓reduceDIte, Option.map_none] at hls; cases hls
      trEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.trEv_eq i
      trEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact trEventSafe_mono cfg hleN hle0 (hr.trEv_safe i ev hev)
      cEv_eq := fun i => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.cEv_eq i
      cEv_safe := fun i ev hev => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact composedEventSafe_mono cfg hleN hle0 (hr.cEv_safe i ev hev)
      pqEv_lt := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_lt i hi
      pqEv_mid := fun i h1 h2 => by
        rw [getEventAt_append_other tr0 _ rfl]
        refine ⟨(hr.pqEv_mid i h1 h2).1, fun ev hev => ?_⟩
        rw [getEventAt_append_other trN _ rfl] at hev
        exact (hr.pqEv_mid i h1 h2).2 ev hev
      pqEv_ge := fun i hi => by
        rw [getEventAt_append_other tr0 _ rfl, getEventAt_append_other trN _ rfl]
        exact hr.pqEv_ge i hi
      pqEv_safe := fun i ev hev hrange => by
        rw [getEventAt_append_other trN _ rfl] at hev
        exact pqxdhEventSafe_mono cfg hleN hle0 (hr.pqEv_safe i ev hev hrange)
      idReg_eq := fun i p ik vk hon h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.idReg_eq i p ik vk hon h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        rw [getEventAt_append_other trN _ rfl] at h
        exact hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys h }

/-! ## 4. Padding Network Prefix (`padNetSteps`) and Initial `traceRel_setup` -/

/-- `12` (when `withOpk = false`) or `18` (when `withOpk = true`) invisible `.network` steps
appended to `setupTrace r0` so its length matches `setupTraceN ks` with projected extra setup
public messages aligned at identical indices. -/
@[expose] noncomputable def padNetSteps (cfg : ProjCfg) : List Step :=
  (if cfg.w.withOpk then
    [.network (litOf []), .network (litOf []), .network (litOf []), .network (litOf []),
     .network cfg.tOtB, .network cfg.tSigOtB]
   else []) ++
  [.network (litOf []), .network (litOf []), .network (litOf []), .network (litOf []),
   .network cfg.tSpkA, .network cfg.tSigSpkA,
   .network (litOf []), .network (litOf []), .network (litOf []), .network (litOf []),
   .network cfg.tPqA, .network cfg.tSigPqA]

theorem padNetSteps_invisible (cfg : ProjCfg) :
    ∀ s ∈ padNetSteps cfg, s.cls = .invisible := by
  intro s hs
  unfold padNetSteps at hs
  cases hw : cfg.w.withOpk <;> simp [hw] at hs <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem padNetSteps_stateLoad?_none (cfg : ProjCfg) :
    ∀ s ∈ padNetSteps cfg, s.stateLoad? = none := by
  intro s hs
  unfold padNetSteps at hs
  cases hw : cfg.w.withOpk <;> simp [hw] at hs <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem stepIn_preCond_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    DY.Libsignal.Composed.reachability.PreCond (stepIn c x) tr = c.PreCond x tr :=
  (inst.pf_pre x tr).symm

private theorem stepIn_next_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

theorem step_network_preCond (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).PreCond tr = msg.AttackerKnows tr :=
  stepIn_preCond_eq DY.Network.reachability msg tr

theorem step_network_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (netE msg) := by
  unfold Step.next Step.toInput
  rw [stepIn_next_eq DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem step_network_ok (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).ok tr = true := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok_eq DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  rfl

private theorem pureLitConcat_attackerKnows (tr : ExecTrace) {t : DY.Bytes} (h : PureLitConcat t) :
    t.AttackerKnows tr := by
  induction h with
  | lit b =>
    refine DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr ?_
    rw [DY.Literal.literalToBytes.attackerKnowledge_pred]; exact ⟨b, rfl⟩
  | concat _ _ ihl ihr => exact DY.Concat.attacker_knows_concat _ _ tr ihl ihr

private theorem pureLitConcat_tagSetup (M k : Nat) (v : HwBytes) :
    PureLitConcat (tagTerm M (ProjCfg.setupPayload k) v) :=
  .concat (pureLitConcat_litOf v) (.concat (pureLitConcat_zeroPad M) (pureLitConcat_setupPayload k))

theorem stepsWF_padNetSteps (cfg : ProjCfg) (tr : ExecTrace) :
    DY.Libsignal.Composed.Refinement.StepsWF (padNetSteps cfg) tr := by
  have hnet : ∀ (m : DY.Bytes) (hm : PureLitConcat m) (rest : List Step) (t : ExecTrace),
      DY.Libsignal.Composed.Refinement.StepsWF rest (t.append (NetE m)) →
      DY.Libsignal.Composed.Refinement.StepsWF (.network m :: rest) t := by
    intro m hm rest t hrest
    refine ⟨?_, trivial, ?_⟩
    · rw [step_network_preCond]; exact pureLitConcat_attackerKnows t hm
    · rw [step_network_next]; exact hrest
  unfold padNetSteps
  cases cfg.w.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    repeat' apply hnet _ (by first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _)
    trivial
  · simp only [↓reduceIte, List.cons_append, List.nil_append]
    repeat' apply hnet _ (by first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _)
    trivial

open scoped Classical in
private theorem projTerm_sign' (cfg : ProjCfg) (sk nonce msg : DY.Bytes) :
    projTerm cfg (DY.Signature.sign sk nonce msg) =
      if DY.Signature.sign sk nonce msg = cfg.extraSigSpkA then cfg.tSigSpkA
      else if DY.Signature.sign sk nonce msg = cfg.extraSigPqA then cfg.tSigPqA
      else if cfg.w.withOpk = true ∧ DY.Signature.sign sk nonce msg = ProjCfg.extraSigOtB then cfg.tSigOtB
      else if isFillSign cfg nonce then
        tagTerm cfg.M (ProjCfg.fillPayload (DY.Signature.sign sk nonce msg))
          (cfg.SN.sign (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN sk)
            (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN nonce)
            (DY.Libsignal.Composed.Refinement.gamma cfg.interp cfg.SN cfg.gN msg))
      else DY.Signature.sign (projTerm cfg sk) (projTerm cfg nonce) (projTerm cfg msg) :=
  projTerm_sign cfg ⟨sk, nonce, msg⟩

private theorem termDepth_randTerm (ts n : Nat) : termDepth (randTerm ts n) = 1 :=
  termDepth_rand ⟨ts, n⟩

private theorem termDepth_literalToBytes (b : ByteArray) : termDepth (DY.Literal.literalToBytes b) = 1 :=
  termDepth_lit ⟨b⟩

private theorem termDepth_sign' (sk nonce msg : DY.Bytes) :
    termDepth (DY.Signature.sign sk nonce msg) =
      1 + max (termDepth sk) (max (termDepth nonce) (termDepth msg)) :=
  termDepth_sign ⟨sk, nonce, msg⟩

private theorem projTerm_id_base_dhPk (cfg : ProjCfg) {ts : Nat} (hne : ts ≠ cfg.baseA) :
    projTerm cfg (DY.DiffieHellman.dhPk (randTerm ts 32)) = DY.DiffieHellman.dhPk (randTerm ts 32) := by
  rw [projTerm_dhPk]
  have h : randTerm ts 32 ≠ randTerm cfg.baseA 32 := randTerm_ne_of_ts_ne hne
  simp only [h, ↓reduceIte, projTerm_randTerm]

private theorem projTerm_id_vk (cfg : ProjCfg) (ts : Nat) :
    projTerm cfg (DY.Signature.vk (randTerm ts 32)) = DY.Signature.vk (randTerm ts 32) := by
  rw [projTerm_vk, projTerm_randTerm]

private theorem projTerm_id_bobSpkSig (cfg : ProjCfg) :
    projTerm cfg ProjCfg.bobSpkSigTerm = ProjCfg.bobSpkSigTerm := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  have h1 : ProjCfg.bobSpkSigTerm ≠ cfg.extraSigSpkA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 11 ≠ cfg.baseA + 1)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h2 : ProjCfg.bobSpkSigTerm ≠ cfg.extraSigPqA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 11 ≠ cfg.baseA + 7)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h3 : ¬ (cfg.w.withOpk = true ∧ ProjCfg.bobSpkSigTerm = ProjCfg.extraSigOtB) := fun ⟨_, h⟩ =>
    randTerm_ne_of_ts_ne (by omega : 11 ≠ 27)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h4 : ¬ isFillSign cfg (randTerm 11 64) := fun h => h.1 rfl
  unfold ProjCfg.bobSpkSigTerm at h1 h2 h3 ⊢
  rw [projTerm_sign']
  simp only [h1, h2, h3, h4, ↓reduceIte]
  unfold encodeEC DY.Libsignal.TripleRatchet.litByte
  rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes,
      projTerm_id_base_dhPk cfg (by omega)]

private theorem projTerm_id_bobLrPqSig (cfg : ProjCfg) :
    projTerm cfg ProjCfg.bobLrPqSigTerm = ProjCfg.bobLrPqSigTerm := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  have h1 : ProjCfg.bobLrPqSigTerm ≠ cfg.extraSigSpkA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 17 ≠ cfg.baseA + 1)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h2 : ProjCfg.bobLrPqSigTerm ≠ cfg.extraSigPqA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 17 ≠ cfg.baseA + 7)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h3 : ¬ (cfg.w.withOpk = true ∧ ProjCfg.bobLrPqSigTerm = ProjCfg.extraSigOtB) := fun ⟨_, h⟩ =>
    randTerm_ne_of_ts_ne (by omega : 17 ≠ 27)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h4 : ¬ isFillSign cfg (randTerm 17 64) := fun h => h.2.1 rfl
  unfold ProjCfg.bobLrPqSigTerm at h1 h2 h3 ⊢
  rw [projTerm_sign']
  simp only [h1, h2, h3, h4, ↓reduceIte]
  unfold encodeKEM DY.Libsignal.TripleRatchet.litByte
  rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes,
      (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]

private theorem projTerm_extraPubSpkA (cfg : ProjCfg) :
    projTerm cfg cfg.extraPubSpkA = cfg.tSpkA := by
  unfold ProjCfg.extraPubSpkA; rw [projTerm_dhPk]; simp

private theorem projTerm_extraSigSpkA (cfg : ProjCfg) :
    projTerm cfg cfg.extraSigSpkA = cfg.tSigSpkA := by
  change projTerm cfg (DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 1) 64)
    (encodeEC cfg.extraPubSpkA)) = cfg.tSigSpkA
  rw [projTerm_sign']
  simp [ProjCfg.extraSigSpkA]

private theorem projTerm_extraPubPqA (cfg : ProjCfg) :
    projTerm cfg cfg.extraPubPqA = cfg.tPqA := by
  unfold ProjCfg.extraPubPqA; rw [projTerm_kemPk]; simp

private theorem projTerm_extraSigPqA (cfg : ProjCfg) :
    projTerm cfg cfg.extraSigPqA = cfg.tSigPqA := by
  have hne : cfg.extraSigPqA ≠ cfg.extraSigSpkA := fun h =>
    randTerm_ne_of_ts_ne (by omega : cfg.baseA + 7 ≠ cfg.baseA + 1)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  change projTerm cfg (DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 7) 64)
    (encodeKEM cfg.extraPubPqA)) = cfg.tSigPqA
  rw [projTerm_sign']
  change (if cfg.extraSigPqA = cfg.extraSigSpkA then _ else if cfg.extraSigPqA = cfg.extraSigPqA then _ else _) = _
  simp [hne]

private theorem projTerm_extraPubOtB (cfg : ProjCfg) (hw : cfg.w.withOpk = true) :
    projTerm cfg ProjCfg.extraPubOtB = cfg.tOtB := by
  have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
  have hne : randTerm 26 64 ≠ randTerm (cfg.baseA + 6) 64 :=
    randTerm_ne_of_ts_ne (by omega)
  unfold ProjCfg.extraPubOtB
  rw [projTerm_kemPk]; simp [hne, hw]

private theorem projTerm_extraSigOtB (cfg : ProjCfg) (hw : cfg.w.withOpk = true) :
    projTerm cfg ProjCfg.extraSigOtB = cfg.tSigOtB := by
  have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
  have h1 : ProjCfg.extraSigOtB ≠ cfg.extraSigSpkA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 27 ≠ cfg.baseA + 1)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  have h2 : ProjCfg.extraSigOtB ≠ cfg.extraSigPqA := fun h =>
    randTerm_ne_of_ts_ne (by omega : 27 ≠ cfg.baseA + 7)
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
  change projTerm cfg (DY.Signature.sign (randTerm 5 32) (randTerm 27 64)
    (encodeKEM ProjCfg.extraPubOtB)) = cfg.tSigOtB
  rw [projTerm_sign']
  change (if ProjCfg.extraSigOtB = cfg.extraSigSpkA then _
    else if ProjCfg.extraSigOtB = cfg.extraSigPqA then _
    else if cfg.w.withOpk = true ∧ ProjCfg.extraSigOtB = ProjCfg.extraSigOtB then _ else _) = _
  simp [h1, h2, hw]

private theorem baseAttackerKnows_nil (x : DY.Bytes) : ¬ (Trace.nil : ExecTrace).BaseAttackerKnows x := by
  simp [DY.Trace.BaseAttackerKnows_eq_1]

private theorem setupBase_term_inv (cfg : ProjCfg) {trN tr0 : ExecTrace} (hM : 4 ≤ cfg.M)
    {m : DY.Bytes}
    (hcases :
      m = DY.DiffieHellman.dhPk (randTerm 0 32) ∨
      m = DY.Signature.vk (randTerm 0 32) ∨
      m = DY.DiffieHellman.dhPk (randTerm 5 32) ∨
      m = DY.Signature.vk (randTerm 5 32) ∨
      m = DY.DiffieHellman.dhPk (randTerm 10 32) ∨
      m = ProjCfg.bobSpkSigTerm ∨
      m = DY.PQKem.kemPk (randTerm 16 64) ∨
      m = ProjCfg.bobLrPqSigTerm ∨
      (cfg.w.withOpk = true ∧ m = DY.DiffieHellman.dhPk (randTerm 22 32))) :
    projTerm cfg m = m ∧ TermSafe cfg trN tr0 m ∧ termDepth m ≤ cfg.M := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hw, rfl⟩
  · refine ⟨projTerm_id_base_dhPk cfg (by omega),
      termSafe_dhPk cfg (termSafe_randTerm_0 cfg trN tr0).1 (termSafe_randTerm_0 cfg trN tr0).2.2.1, ?_⟩
    rw [termDepth_dhPk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_vk cfg 0,
      ⟨(safeTerm_vk cfg _).mpr (termSafe_randTerm_0 cfg trN tr0).1, (noIkB_vk _).mpr trivial,
       (fillAllowed_vk cfg _ _).mpr (termSafe_randTerm_0 cfg trN tr0).2.2.1, (encapKnown_vk cfg tr0 _).mpr trivial⟩, ?_⟩
    rw [termDepth_vk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_base_dhPk cfg (by omega),
      termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial), ?_⟩
    rw [termDepth_dhPk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_vk cfg 5,
      ⟨(safeTerm_vk cfg _).mpr (safeTerm_randTerm_5 cfg), (noIkB_vk _).mpr trivial,
       (fillAllowed_vk cfg _ _).mpr ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial), (encapKnown_vk cfg tr0 _).mpr trivial⟩, ?_⟩
    rw [termDepth_vk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_base_dhPk cfg (by omega),
      termSafe_dhPk cfg (termSafe_randTerm_10 cfg trN tr0).1 (termSafe_randTerm_10 cfg trN tr0).2.2.1, ?_⟩
    rw [termDepth_dhPk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_bobSpkSig cfg, ?_, ?_⟩
    · have hnf : ¬ isFillSign cfg (randTerm 11 64) := fun h => h.1 rfl
      refine ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        (noIkB_sign _).mpr trivial,
        (fillAllowed_sign cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial,
          (fillAllowed_rand cfg _ ⟨11, 64⟩).mpr trivial,
          (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
            (fillAllowed_dhPk cfg _ _).mpr ((fillAllowed_rand cfg _ ⟨10, 32⟩).mpr trivial)⟩⟩,
        (encapKnown_sign cfg tr0 _).mpr trivial⟩
    · unfold ProjCfg.bobSpkSigTerm encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [termDepth_sign', termDepth_randTerm, termDepth_randTerm, termDepth_concat,
          termDepth_literalToBytes, termDepth_dhPk, termDepth_randTerm]
      omega
  · refine ⟨(projTerm_kemPk_eq_bob_iff cfg _).mpr rfl, ?_, ?_⟩
    · have hnf : ¬ isFillKemPk cfg (randTerm 16 64) := fun h => h.1 rfl
      exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inl rfl), (noIkB_kemPk _).mpr trivial,
        (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial⟩,
        (encapKnown_kemPk cfg tr0 _).mpr trivial⟩
    · rw [termDepth_kemPk, termDepth_randTerm]; omega
  · refine ⟨projTerm_id_bobLrPqSig cfg, ?_, ?_⟩
    · have hnf : ¬ isFillSign cfg (randTerm 17 64) := fun h => h.2.1 rfl
      have hnf16 : ¬ isFillKemPk cfg (randTerm 16 64) := fun h => h.1 rfl
      refine ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        (noIkB_sign _).mpr trivial,
        (fillAllowed_sign cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial,
          (fillAllowed_rand cfg _ ⟨17, 64⟩).mpr trivial,
          (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
            (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => absurd hf hnf16, (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial⟩⟩⟩,
        (encapKnown_sign cfg tr0 _).mpr trivial⟩
    · unfold ProjCfg.bobLrPqSigTerm encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [termDepth_sign', termDepth_randTerm, termDepth_randTerm, termDepth_concat,
          termDepth_literalToBytes, termDepth_kemPk, termDepth_randTerm]
      omega
  · have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
    refine ⟨projTerm_id_base_dhPk cfg (by omega),
      termSafe_dhPk cfg (termSafe_randTerm_22 cfg trN tr0 hw).1 (termSafe_randTerm_22 cfg trN tr0 hw).2.2.1, ?_⟩
    rw [termDepth_dhPk, termDepth_randTerm]; omega

private theorem setupExtra_term_inv (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {m : DY.Bytes}
    (hcases :
      m = cfg.extraPubSpkA ∨
      m = cfg.extraSigSpkA ∨
      m = cfg.extraPubPqA ∨
      m = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ m = ProjCfg.extraPubOtB) ∨
      (cfg.w.withOpk = true ∧ m = ProjCfg.extraSigOtB)) :
    SafeTerm cfg m ∧ NoIkBInUnwrap m ∧ FillAllowed cfg (·.AttackerKnows trN) m ∧
    EncapKnown cfg tr0 m ∧ PureLitConcat (projTerm cfg m) := by
  rcases hcases with rfl | rfl | rfl | rfl | ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · exact ⟨(safeTerm_dhPk cfg _).mpr (Or.inl rfl), (noIkB_dhPk _).mpr trivial,
      (fillAllowed_dhPk cfg _ _).mpr ((fillAllowed_rand cfg _ ⟨cfg.baseA, 32⟩).mpr trivial),
      (encapKnown_dhPk cfg tr0 _).mpr trivial,
      by rw [projTerm_extraPubSpkA]; exact pureLitConcat_tagSetup cfg.M 0 _⟩
  · refine ⟨(safeTerm_sign cfg _).mpr (Or.inl rfl), (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => hExtra.2.1,
        (fillAllowed_rand cfg _ ⟨0, 32⟩).mpr trivial,
        (fillAllowed_rand cfg _ ⟨cfg.baseA + 1, 64⟩).mpr trivial,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
          (fillAllowed_dhPk cfg _ _).mpr ((fillAllowed_rand cfg _ ⟨cfg.baseA, 32⟩).mpr trivial)⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial,
      by rw [projTerm_extraSigSpkA]; exact pureLitConcat_tagSetup cfg.M 1 _⟩
  · exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inr (Or.inl rfl)), (noIkB_kemPk _).mpr trivial,
      (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => hExtra.2.2.1,
        (fillAllowed_rand cfg _ ⟨cfg.baseA + 6, 64⟩).mpr trivial⟩,
      (encapKnown_kemPk cfg tr0 _).mpr trivial,
      by rw [projTerm_extraPubPqA]; exact pureLitConcat_tagSetup cfg.M 2 _⟩
  · refine ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inl rfl)), (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => hExtra.2.2.2.1,
        (fillAllowed_rand cfg _ ⟨0, 32⟩).mpr trivial,
        (fillAllowed_rand cfg _ ⟨cfg.baseA + 7, 64⟩).mpr trivial,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
          (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => hExtra.2.2.1,
            (fillAllowed_rand cfg _ ⟨cfg.baseA + 6, 64⟩).mpr trivial⟩⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial,
      by rw [projTerm_extraSigPqA]; exact pureLitConcat_tagSetup cfg.M 3 _⟩
  · exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))),
      (noIkB_kemPk _).mpr trivial,
      (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).1,
        (fillAllowed_rand cfg _ ⟨26, 64⟩).mpr trivial⟩,
      (encapKnown_kemPk cfg tr0 _).mpr trivial,
      by rw [projTerm_extraPubOtB cfg hw]; exact pureLitConcat_tagSetup cfg.M 4 _⟩
  · refine ⟨(safeTerm_sign cfg _).mpr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))),
      (noIkB_sign _).mpr trivial,
      (fillAllowed_sign cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).2,
        (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial,
        (fillAllowed_rand cfg _ ⟨27, 64⟩).mpr trivial,
        (fillAllowed_concat cfg _ _ _).mpr ⟨fillAllowed_litByte cfg _ _,
          (fillAllowed_kemPk cfg _ _).mpr ⟨fun _ => (hExtra.2.2.2.2 hw).1,
            (fillAllowed_rand cfg _ ⟨26, 64⟩).mpr trivial⟩⟩⟩,
      (encapKnown_sign cfg tr0 _).mpr trivial,
      by rw [projTerm_extraSigOtB cfg hw]; exact pureLitConcat_tagSetup cfg.M 5 _⟩

private theorem runSteps_network_list (ms : List DY.Bytes) (tr : ExecTrace) :
    runSteps (ms.map .network) tr = ms.foldl (fun t m => t.append (NetE m)) tr := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, runSteps, step_network_next, List.foldl_cons]
    exact ih (tr.append (NetE m))

private theorem padNetSteps_eq_map (cfg : ProjCfg) :
    padNetSteps cfg =
      ((if cfg.w.withOpk then
          [litOf [], litOf [], litOf [], litOf [], cfg.tOtB, cfg.tSigOtB]
        else []) ++
       [litOf [], litOf [], litOf [], litOf [], cfg.tSpkA, cfg.tSigSpkA,
        litOf [], litOf [], litOf [], litOf [], cfg.tPqA, cfg.tSigPqA]).map .network := by
  unfold padNetSteps; cases cfg.w.withOpk <;> rfl

private theorem foldl_net_length (ms : List DY.Bytes) (tr : ExecTrace) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).length = tr.length + ms.length := by
  induction ms generalizing tr with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, append_length]; omega

private theorem foldl_net_le (ms : List DY.Bytes) (tr : ExecTrace) :
    tr ≤ ms.foldl (fun t m => t.append (NetE m)) tr := by
  induction ms generalizing tr with
  | nil => exact DY.Trace.le_refl tr
  | cons m ms ih =>
    exact DY.Trace.le_trans tr (tr.append (NetE m)) _ (DY.Trace.append_le tr _) (ih _)

private theorem foldl_net_at?_lt {E : Type} [ExecTraceTypes.Has E]
    (ms : List DY.Bytes) (tr : ExecTrace) {i : Nat} (hi : i < tr.length) :
    ((ms.foldl (fun t m => t.append (NetE m)) tr).at? i : Option E) = (tr.at? i : Option E) := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [ih (tr.append (NetE m)) (by rw [append_length]; omega), at?_append_of_lt tr _ hi]

private theorem foldl_net_getMessageSentAt_ge (ms : List DY.Bytes) (tr : ExecTrace) (k : Nat) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).getMessageSentAt (tr.length + k) = ms[k]? := by
  induction ms generalizing tr k with
  | nil =>
    simp only [List.foldl_nil, List.getElem?_nil]
    rw [DY.Trace.getMessageSentAt_eq_1]
    have hge : ¬ (tr.length + k < tr.length) := by omega
    simp [DY.Trace.at?, hge]
  | cons m ms ih =>
    simp only [List.foldl_cons]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem?_cons_zero]
      have hlt : tr.length < (tr.append (NetE m)).length := by rw [append_length]; omega
      rw [DY.Trace.getMessageSentAt_eq_1]
      rw [foldl_net_at?_lt ms (tr.append (NetE m)) hlt, at?_append_eq tr (NetE m)]
    | succ k' =>
      have heq : tr.length + (k' + 1) = (tr.append (NetE m)).length + k' := by rw [append_length]; omega
      rw [heq, ih (tr.append (NetE m)) k']
      rfl

private theorem foldl_net_at?_nonNet {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
    (ms : List DY.Bytes) (tr : ExecTrace) (i : Nat) :
    ((ms.foldl (fun t m => t.append (NetE m)) tr).at? i : Option E) = (tr.at? i : Option E) := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [ih (tr.append (NetE m)), at?_append_other_same tr (NetE m) (hnone m)]

private theorem foldl_net_baseAttackerKnows (ms : List DY.Bytes) (tr : ExecTrace) (b : DY.Bytes) :
    (ms.foldl (fun t m => t.append (NetE m)) tr).BaseAttackerKnows b ↔
      b ∈ ms ∨ tr.BaseAttackerKnows b := by
  induction ms generalizing tr with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (tr.append (NetE m)), baseAttackerKnows_append_net]
    tauto

private theorem appendGenSpk_len (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenSpk tr p ik).length = tr.length + 6 := by
  unfold appendGenSpk; simp only [append_length]

private theorem appendGenPq_len (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenPq tr p ik).length = tr.length + 6 := by
  unfold appendGenPq; simp only [append_length]

private theorem appendGenSpk_le (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    tr ≤ appendGenSpk tr p ik := by
  unfold appendGenSpk
  exact DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
    (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _))
    (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)

private theorem appendGenPq_le (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    tr ≤ appendGenPq tr p ik := by
  unfold appendGenPq
  exact DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
    (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _))
    (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)

private theorem getLocalStateAt_tr_append_net (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    DY.ExecTrace.getLocalStateAt TRState (tr.append (NetE m)) i = tr.getLocalStateAt TRState i :=
  getLocalStateAt_append_other (S := TRState) tr (NetE m) rfl i
private theorem getLocalStateAt_tr_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    DY.ExecTrace.getLocalStateAt TRState (tr.append (RndE n)) i = tr.getLocalStateAt TRState i :=
  getLocalStateAt_append_other (S := TRState) tr (RndE n) rfl i
private theorem getLocalStateAt_tr_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (i : Nat) :
    DY.ExecTrace.getLocalStateAt TRState (tr.append (EvE ev)) i = tr.getLocalStateAt TRState i :=
  getLocalStateAt_append_other (S := TRState) tr (EvE ev) rfl i
private theorem getLocalStateAt_tr_append_st (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) :
    DY.ExecTrace.getLocalStateAt TRState (tr.append (StE p st)) i = tr.getLocalStateAt TRState i :=
  getLocalStateAt_append_other (S := TRState) tr (StE p st) rfl i

private theorem getEventAt_tr_append_net (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    (tr.append (NetE m)).getEventAt TREvent i = tr.getEventAt TREvent i :=
  getEventAt_append_other tr (NetE m) rfl i
private theorem getEventAt_tr_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    (tr.append (RndE n)).getEventAt TREvent i = tr.getEventAt TREvent i :=
  getEventAt_append_other tr (RndE n) rfl i
private theorem getEventAt_tr_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (i : Nat) :
    (tr.append (EvE ev)).getEventAt TREvent i = tr.getEventAt TREvent i :=
  getEventAt_append_other tr (EvE ev) rfl i
private theorem getEventAt_tr_append_st (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) :
    (tr.append (StE p st)).getEventAt TREvent i = tr.getEventAt TREvent i :=
  getEventAt_append_other tr (StE p st) rfl i

private theorem getEventAt_c_append_net (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    (tr.append (NetE m)).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i :=
  getEventAt_append_other tr (NetE m) rfl i
private theorem getEventAt_c_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    (tr.append (RndE n)).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i :=
  getEventAt_append_other tr (RndE n) rfl i
private theorem getEventAt_c_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (i : Nat) :
    (tr.append (EvE ev)).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i :=
  getEventAt_append_other tr (EvE ev) rfl i
private theorem getEventAt_c_append_st (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) :
    (tr.append (StE p st)).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i :=
  getEventAt_append_other tr (StE p st) rfl i

private theorem getLocalStateAt_pq_append_net (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (NetE m)) i = tr.getLocalStateAt PQXDHState i :=
  getLocalStateAt_append_other (S := PQXDHState) tr (NetE m) rfl i
private theorem getLocalStateAt_pq_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (RndE n)) i = tr.getLocalStateAt PQXDHState i :=
  getLocalStateAt_append_other (S := PQXDHState) tr (RndE n) rfl i
private theorem getLocalStateAt_pq_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (i : Nat) :
    DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (EvE ev)) i = tr.getLocalStateAt PQXDHState i :=
  getLocalStateAt_append_other (S := PQXDHState) tr (EvE ev) rfl i

private theorem getEventAt_pq_append_net (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    (tr.append (NetE m)).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i :=
  getEventAt_append_other tr (NetE m) rfl i
private theorem getEventAt_pq_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    (tr.append (RndE n)).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i :=
  getEventAt_append_other tr (RndE n) rfl i
private theorem getEventAt_pq_append_st (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) :
    (tr.append (StE p st)).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i :=
  getEventAt_append_other tr (StE p st) rfl i

private theorem getMessageSentAt_append_rnd (tr : ExecTrace) (n : Nat) (i : Nat) :
    (tr.append (RndE n)).getMessageSentAt i = tr.getMessageSentAt i :=
  getMessageSentAt_append_other tr (RndE n) rfl i
private theorem getMessageSentAt_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (i : Nat) :
    (tr.append (EvE ev)).getMessageSentAt i = tr.getMessageSentAt i :=
  getMessageSentAt_append_other tr (EvE ev) rfl i
private theorem getMessageSentAt_append_st (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) :
    (tr.append (StE p st)).getMessageSentAt i = tr.getMessageSentAt i :=
  getMessageSentAt_append_other tr (StE p st) rfl i

private theorem baseAttackerKnows_setupTr4 (a b : Participant) (x : DY.Bytes) :
    (setupTr4 a b).BaseAttackerKnows x ↔
      x = DY.DiffieHellman.dhPk (randTerm 0 32) ∨
      x = DY.Signature.vk (randTerm 0 32) ∨
      x = DY.DiffieHellman.dhPk (randTerm 5 32) ∨
      x = DY.Signature.vk (randTerm 5 32) ∨
      x = DY.DiffieHellman.dhPk (randTerm 10 32) ∨
      x = ProjCfg.bobSpkSigTerm ∨
      x = DY.PQKem.kemPk (randTerm 16 64) ∨
      x = ProjCfg.bobLrPqSigTerm := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1 ProjCfg.bobSpkSigTerm ProjCfg.bobLrPqSigTerm
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st, DY.Trace.BaseAttackerKnows_eq_1]
  tauto

private theorem baseAttackerKnows_setupTr5 (a b : Participant) (x : DY.Bytes) :
    (setupTr5 a b).BaseAttackerKnows x ↔
      (setupTr4 a b).BaseAttackerKnows x ∨ x = DY.DiffieHellman.dhPk (randTerm 22 32) := by
  unfold setupTr5
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]
  tauto

private theorem baseAttackerKnows_appendGenSpk (tr : ExecTrace) (p : Participant) (ik x : DY.Bytes) :
    (appendGenSpk tr p ik).BaseAttackerKnows x ↔
      x = DY.DiffieHellman.dhPk (randTerm tr.length 32) ∨
      x = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (encodeEC (DY.DiffieHellman.dhPk (randTerm tr.length 32))) ∨
      tr.BaseAttackerKnows x := by
  unfold appendGenSpk
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]
  tauto

private theorem baseAttackerKnows_appendGenPq (tr : ExecTrace) (p : Participant) (ik x : DY.Bytes) :
    (appendGenPq tr p ik).BaseAttackerKnows x ↔
      x = DY.PQKem.kemPk (randTerm tr.length 64) ∨
      x = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (encodeKEM (DY.PQKem.kemPk (randTerm tr.length 64))) ∨
      tr.BaseAttackerKnows x := by
  unfold appendGenPq
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]
  tauto

private theorem setupTr4_no_trSt (a b : Participant) (i : Nat) :
    (setupTr4 a b).getLocalStateAt TRState i = none := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  repeat' (first | rw [getLocalStateAt_tr_append_net] | rw [getLocalStateAt_tr_append_rnd] | rw [getLocalStateAt_tr_append_ev] | rw [getLocalStateAt_tr_append_st])
  simp [DY.ExecTrace.getLocalStateAt, DY.Trace.at?, DY.Trace.length_eq_1]

private theorem setupTr4_no_trEv (a b : Participant) (i : Nat) :
    (setupTr4 a b).getEventAt TREvent i = none := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  repeat' (first | rw [getEventAt_tr_append_net] | rw [getEventAt_tr_append_rnd] | rw [getEventAt_tr_append_ev] | rw [getEventAt_tr_append_st] | rw [getEventAt_c_append_net] | rw [getEventAt_c_append_rnd] | rw [getEventAt_c_append_ev] | rw [getEventAt_c_append_st])
  simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, DY.Trace.length_eq_1]

private theorem setupTr4_no_cEv (a b : Participant) (i : Nat) :
    (setupTr4 a b).getEventAt ComposedEvent i = none := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  repeat' (first | rw [getEventAt_tr_append_net] | rw [getEventAt_tr_append_rnd] | rw [getEventAt_tr_append_ev] | rw [getEventAt_tr_append_st] | rw [getEventAt_c_append_net] | rw [getEventAt_c_append_rnd] | rw [getEventAt_c_append_ev] | rw [getEventAt_c_append_st])
  simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, DY.Trace.length_eq_1]

private theorem setupTr5_no_trSt (a b : Participant) (i : Nat) :
    (setupTr5 a b).getLocalStateAt TRState i = none := by
  unfold setupTr5
  rw [getLocalStateAt_tr_append_net, getLocalStateAt_tr_append_st,
      getLocalStateAt_tr_append_ev, getLocalStateAt_tr_append_rnd]
  exact setupTr4_no_trSt a b i

private theorem setupTr5_no_trEv (a b : Participant) (i : Nat) :
    (setupTr5 a b).getEventAt TREvent i = none := by
  unfold setupTr5
  rw [getEventAt_tr_append_net, getEventAt_tr_append_st,
      getEventAt_tr_append_ev, getEventAt_tr_append_rnd]
  exact setupTr4_no_trEv a b i

private theorem setupTr5_no_cEv (a b : Participant) (i : Nat) :
    (setupTr5 a b).getEventAt ComposedEvent i = none := by
  unfold setupTr5
  rw [getEventAt_c_append_net, getEventAt_c_append_st,
      getEventAt_c_append_ev, getEventAt_c_append_rnd]
  exact setupTr4_no_cEv a b i

private theorem appendGenSpk_no_trSt (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenSpk tr p ik).getLocalStateAt TRState i = tr.getLocalStateAt TRState i := by
  unfold appendGenSpk
  rw [getLocalStateAt_tr_append_net, getLocalStateAt_tr_append_net,
      getLocalStateAt_tr_append_st, getLocalStateAt_tr_append_ev,
      getLocalStateAt_tr_append_rnd, getLocalStateAt_tr_append_rnd]

private theorem appendGenPq_no_trSt (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenPq tr p ik).getLocalStateAt TRState i = tr.getLocalStateAt TRState i := by
  unfold appendGenPq
  rw [getLocalStateAt_tr_append_net, getLocalStateAt_tr_append_net,
      getLocalStateAt_tr_append_st, getLocalStateAt_tr_append_ev,
      getLocalStateAt_tr_append_rnd, getLocalStateAt_tr_append_rnd]

private theorem appendGenSpk_no_trEv (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenSpk tr p ik).getEventAt TREvent i = tr.getEventAt TREvent i := by
  unfold appendGenSpk
  rw [getEventAt_tr_append_net, getEventAt_tr_append_net,
      getEventAt_tr_append_st, getEventAt_tr_append_ev,
      getEventAt_tr_append_rnd, getEventAt_tr_append_rnd]

private theorem appendGenPq_no_trEv (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenPq tr p ik).getEventAt TREvent i = tr.getEventAt TREvent i := by
  unfold appendGenPq
  rw [getEventAt_tr_append_net, getEventAt_tr_append_net,
      getEventAt_tr_append_st, getEventAt_tr_append_ev,
      getEventAt_tr_append_rnd, getEventAt_tr_append_rnd]

private theorem appendGenSpk_no_cEv (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenSpk tr p ik).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i := by
  unfold appendGenSpk
  rw [getEventAt_c_append_net, getEventAt_c_append_net,
      getEventAt_c_append_st, getEventAt_c_append_ev,
      getEventAt_c_append_rnd, getEventAt_c_append_rnd]

private theorem appendGenPq_no_cEv (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    (appendGenPq tr p ik).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i := by
  unfold appendGenPq
  rw [getEventAt_c_append_net, getEventAt_c_append_net,
      getEventAt_c_append_st, getEventAt_c_append_ev,
      getEventAt_c_append_rnd, getEventAt_c_append_rnd]

private theorem getLocalStateAt_pq_append_st_cases {tr : ExecTrace} {p : Participant}
    {st : PQXDHState} {i : Nat} {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (h : DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (StE p st)) i = some ls) :
    (i < tr.length ∧ tr.getLocalStateAt PQXDHState i = some ls) ∨
    (i = tr.length ∧ ls = ⟨p, st⟩) := by
  unfold DY.ExecTrace.getLocalStateAt at h
  cases hat : ((tr.append (StE p st)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat, Option.map_some] at h; injection h with he; subst he
    rcases at?_append_cases hat with ⟨hi, hprev⟩ | ⟨rfl, hp⟩
    · left; refine ⟨hi, ?_⟩; unfold DY.ExecTrace.getLocalStateAt; rw [hprev]; rfl
    · right; rw [proj_inj] at hp; injection hp with hp; subst hp; exact ⟨rfl, rfl⟩

private theorem getEventAt_pq_append_ev_cases {tr : ExecTrace} {ev₀ ev : PQXDHEvent} {i : Nat}
    (h : (tr.append (EvE ev₀)).getEventAt PQXDHEvent i = some ev) :
    (i < tr.length ∧ tr.getEventAt PQXDHEvent i = some ev) ∨
    (i = tr.length ∧ ev = ev₀) := by
  rw [DY.Trace.getEventAt_eq_1] at h
  cases hat : ((tr.append (EvE ev₀)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; injection h with he; subst he
    rcases at?_append_cases hat with ⟨hi, hprev⟩ | ⟨rfl, hp⟩
    · left; refine ⟨hi, ?_⟩; rw [DY.Trace.getEventAt_eq_1]; rw [hprev]
    · right; rw [proj_inj] at hp; injection hp with hp; subst hp; exact ⟨rfl, rfl⟩

private theorem getMessageSentAt_append_net_cases {tr : ExecTrace} {m₀ m : DY.Bytes} {i : Nat}
    (h : (tr.append (NetE m₀)).getMessageSentAt i = some m) :
    (i < tr.length ∧ tr.getMessageSentAt i = some m) ∨
    (i = tr.length ∧ m = m₀) := by
  rw [DY.Trace.getMessageSentAt_eq_1] at h
  cases hat : ((tr.append (NetE m₀)).at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; injection h with he; subst he
    rcases at?_append_cases hat with ⟨hi, hprev⟩ | ⟨rfl, hp⟩
    · left; refine ⟨hi, ?_⟩; rw [DY.Trace.getMessageSentAt_eq_1]; rw [hprev]
    · right; rw [proj_inj] at hp; injection hp with hp; subst hp; exact ⟨rfl, rfl⟩

private theorem setupTr4_pqSt_cases {a b : Participant} {i : Nat}
    {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (h : (setupTr4 a b).getLocalStateAt PQXDHState i = some ls) :
    (i = 4 ∧ ls = ⟨a, { kind := .identity, sk := randTerm 0 32 }⟩) ∨
    (i = 9 ∧ ls = ⟨b, { kind := .identity, sk := randTerm 5 32 }⟩) ∨
    (i = 13 ∧ ls = ⟨b, { kind := .signedPrekey, sk := randTerm 10 32 }⟩) ∨
    (i = 19 ∧ ls = ⟨b, { kind := .pqPrekey, sk := randTerm 16 64 }⟩) := by
  unfold setupTr4 at h
  repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
  rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
  · repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
    unfold Symbolic.Swarm.CREF.TR.setupTr3 at h
    repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
    rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
    · repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
      unfold Symbolic.Swarm.CREF.TR.setupTr2 at h
      rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
      · repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
        unfold Symbolic.Swarm.CREF.TR.setupTr1 at h
        rcases getLocalStateAt_pq_append_st_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
        · repeat' (first | rw [getLocalStateAt_pq_append_net] at h | rw [getLocalStateAt_pq_append_rnd] at h | rw [getLocalStateAt_pq_append_ev] at h)
          simp [DY.ExecTrace.getLocalStateAt, DY.Trace.at?, DY.Trace.length_eq_1] at h
        · left; refine ⟨?_, rfl⟩
          simp only [append_length, DY.Trace.length_eq_1] at hi; omega
      · right; left; refine ⟨?_, rfl⟩
        simp only [Symbolic.Swarm.CREF.TR.setupTr1, append_length, DY.Trace.length_eq_1] at hi; omega
    · right; right; left; refine ⟨?_, rfl⟩
      simp only [Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega
  · right; right; right; refine ⟨?_, rfl⟩
    simp only [Symbolic.Swarm.CREF.TR.setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega

private theorem setupTr4_pqEv_cases {a b : Participant} {i : Nat} {ev : PQXDHEvent}
    (h : (setupTr4 a b).getEventAt PQXDHEvent i = some ev) :
    (i = 1 ∧ ev = .IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true) ∨
    (i = 6 ∧ ev = .IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true) ∨
    (i = 12 ∧ ev = .SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
    (i = 18 ∧ ev = .PQPrekeyPublished b (DY.PQKem.kemPk (randTerm 16 64))) := by
  unfold setupTr4 at h
  repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
  rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
  · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
    unfold Symbolic.Swarm.CREF.TR.setupTr3 at h
    repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
    rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
    · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
      unfold Symbolic.Swarm.CREF.TR.setupTr2 at h
      repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
      rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
      · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
        unfold Symbolic.Swarm.CREF.TR.setupTr1 at h
        repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
        rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨hi, rfl⟩
        · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
          simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, DY.Trace.length_eq_1] at h
        · left; refine ⟨?_, rfl⟩
          simp only [append_length, DY.Trace.length_eq_1] at hi; omega
      · right; left; refine ⟨?_, rfl⟩
        simp only [Symbolic.Swarm.CREF.TR.setupTr1, append_length, DY.Trace.length_eq_1] at hi; omega
    · right; right; left; refine ⟨?_, rfl⟩
      simp only [Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega
  · right; right; right; refine ⟨?_, rfl⟩
    simp only [Symbolic.Swarm.CREF.TR.setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length, append_length] at hi; omega

/-- Initial simulation relation connecting `setupTraceN cfg.ks` (`nA = 0`, `nB = if withOpk then 1 else 0`)
and `runSteps (padNetSteps cfg) (setupTrace r0)`. -/
theorem traceRel_setup (cfg : ProjCfg) (r0 : ProtocolSetup)
    (hA : cfg.ks.alice = r0.alice) (hB : cfg.ks.bob = r0.bob)
    (hNe : r0.alice ≠ r0.bob) (hOpk : r0.withOpk = cfg.w.withOpk)
    (hnA : cfg.ks.nA = 0) (hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0)
    (hM : 4 ≤ cfg.M) :
    TraceRel cfg (setupTraceN cfg.ks) (runSteps (padNetSteps cfg) (setupTrace r0)) := by
  have hNeKg : cfg.ks.alice ≠ cfg.ks.bob := by rwa [hA, hB]
  set trN := setupTraceN cfg.ks
  set tr0 := runSteps (padNetSteps cfg) (setupTrace r0)
  have htrN_eq : trN = setupTraceNExplicit cfg.ks.alice cfg.ks.bob cfg.w.withOpk :=
    setupTraceN_eq_explicit cfg.ks hNeKg hnA hnB
  have htrBase_eq : setupTrace r0 =
      if cfg.w.withOpk then setupTr5 cfg.ks.alice cfg.ks.bob else setupTr4 cfg.ks.alice cfg.ks.bob := by
    rw [setupTrace_eq_explicit r0 hNe, hA, hB, hOpk]
  set padMsgs : List DY.Bytes :=
    (if cfg.w.withOpk then
      [litOf [], litOf [], litOf [], litOf [], cfg.tOtB, cfg.tSigOtB]
     else []) ++
    [litOf [], litOf [], litOf [], litOf [], cfg.tSpkA, cfg.tSigSpkA,
     litOf [], litOf [], litOf [], litOf [], cfg.tPqA, cfg.tSigPqA]
  have htr0_eq : tr0 = padMsgs.foldl (fun t m => t.append (NetE m)) (setupTrace r0) := by
    change runSteps (padNetSteps cfg) (setupTrace r0) = _
    rw [padNetSteps_eq_map, runSteps_network_list]
  have hpadLen : padMsgs.length = extraDelta cfg.w.withOpk := by
    unfold padMsgs extraDelta; cases cfg.w.withOpk <;> rfl
  have hlenBase : (setupTrace r0).length = baseLen cfg.w.withOpk := by
    rw [setupTrace_length_eq r0 hNe, hOpk]
  have hlenN : trN.length = baseTotal cfg.w.withOpk :=
    setupTraceN_length_eq cfg.ks hNeKg hnA hnB
  have hlen0 : tr0.length = baseTotal cfg.w.withOpk := by
    rw [htr0_eq, foldl_net_length, hlenBase, hpadLen]; rfl
  have hle_base_tr0 : setupTrace r0 ≤ tr0 := by
    rw [htr0_eq]; exact foldl_net_le padMsgs (setupTrace r0)
  have hle_base_trN : setupTrace r0 ≤ trN := by
    rw [htrN_eq, htrBase_eq]
    cases cfg.w.withOpk
    · simp only [Bool.false_eq_true, ↓reduceIte, setupTraceNExplicit]
      exact DY.Trace.le_trans _ _ _ (appendGenSpk_le _ _ _) (appendGenPq_le _ _ _)
    · simp only [↓reduceIte, setupTraceNExplicit]
      exact DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (appendGenPq_le _ _ _) (appendGenSpk_le _ _ _))
        (appendGenPq_le _ _ _)
  have hExtra : ExtraSetupKnown cfg trN := by
    have hmem : ∀ x, trN.BaseAttackerKnows x → x.AttackerKnows trN :=
      fun x hx => DY.Bytes.AttackerKnows.prove_from_base x trN hx
    rw [htrN_eq] at hmem ⊢
    cases hw : cfg.w.withOpk
    · have hba : cfg.baseA = 22 := by unfold ProjCfg.baseA; simp [hw]
      simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
      refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_, fun h => by rw [hw] at h; cases h⟩
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk, setupTr4_length]
        right; right; left; unfold ProjCfg.extraPubSpkA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk, setupTr4_length]
        right; right; right; left; unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, appendGenSpk_len, setupTr4_length]
        left; unfold ProjCfg.extraPubPqA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, appendGenSpk_len, setupTr4_length]
        right; left; unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
    · have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
      simp only [hw, setupTraceNExplicit, ↓reduceIte] at hmem ⊢
      refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_, fun _ => ⟨hmem _ ?_, hmem _ ?_⟩⟩
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
            appendGenPq_len, setupTr5_length]
        right; right; left; unfold ProjCfg.extraPubSpkA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
            appendGenPq_len, setupTr5_length]
        right; right; right; left; unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, appendGenSpk_len, appendGenPq_len, setupTr5_length]
        left; unfold ProjCfg.extraPubPqA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, appendGenSpk_len, appendGenPq_len, setupTr5_length]
        right; left; unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
            baseAttackerKnows_appendGenPq, setupTr5_length]
        right; right; right; right; left; rfl
      · rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
            baseAttackerKnows_appendGenPq, setupTr5_length]
        right; right; right; right; right; left; rfl
  have htrN_base_at?_lt : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat),
      i < baseLen cfg.w.withOpk →
      (trN.at? i : Option E) = ((setupTrace r0).at? i : Option E) := fun i hi =>
    setupTraceN_at?_lt cfg.ks r0 hA hB hNe hnA (by rwa [hOpk]) (by rwa [hOpk])
  have htr0_base_at?_lt : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat),
      i < baseLen cfg.w.withOpk →
      (tr0.at? i : Option E) = ((setupTrace r0).at? i : Option E) := fun i hi => by
    rw [htr0_eq]; exact foldl_net_at?_lt padMsgs (setupTrace r0) (by rw [hlenBase]; exact hi)
  have htrN_base_knows_cases : ∀ b, trN.BaseAttackerKnows b →
      (setupTrace r0).BaseAttackerKnows b ∨
      b = cfg.extraPubSpkA ∨ b = cfg.extraSigSpkA ∨ b = cfg.extraPubPqA ∨ b = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ b = ProjCfg.extraPubOtB) ∨
      (cfg.w.withOpk = true ∧ b = ProjCfg.extraSigOtB) := by
    intro b hb
    rw [htrN_eq] at hb
    rw [htrBase_eq]
    cases hw : cfg.w.withOpk
    · have hba : cfg.baseA = 22 := by unfold ProjCfg.baseA; simp [hw]
      simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
          appendGenSpk_len, setupTr4_length] at hb
      rcases hb with rfl | rfl | rfl | rfl | hbase
      · right; right; right; left; unfold ProjCfg.extraPubPqA; rw [hba]
      · right; right; right; right; left; unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
      · right; left; unfold ProjCfg.extraPubSpkA; rw [hba]
      · right; right; left; unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
      · left; exact hbase
    · have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
      simp only [hw, setupTraceNExplicit, ↓reduceIte] at hb ⊢
      rw [baseAttackerKnows_appendGenPq, baseAttackerKnows_appendGenSpk,
          baseAttackerKnows_appendGenPq, appendGenSpk_len, appendGenPq_len, setupTr5_length] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | hbase
      · right; right; right; left; unfold ProjCfg.extraPubPqA; rw [hba]
      · right; right; right; right; left; unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
      · right; left; unfold ProjCfg.extraPubSpkA; rw [hba]
      · right; right; left; unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
      · right; right; right; right; right; left; exact ⟨trivial, rfl⟩
      · right; right; right; right; right; right; exact ⟨trivial, rfl⟩
      · left; exact hbase
  have hbase_net_cases : ∀ b, (setupTrace r0).BaseAttackerKnows b →
      b = DY.DiffieHellman.dhPk (randTerm 0 32) ∨
      b = DY.Signature.vk (randTerm 0 32) ∨
      b = DY.DiffieHellman.dhPk (randTerm 5 32) ∨
      b = DY.Signature.vk (randTerm 5 32) ∨
      b = DY.DiffieHellman.dhPk (randTerm 10 32) ∨
      b = ProjCfg.bobSpkSigTerm ∨
      b = DY.PQKem.kemPk (randTerm 16 64) ∨
      b = ProjCfg.bobLrPqSigTerm ∨
      (cfg.w.withOpk = true ∧ b = DY.DiffieHellman.dhPk (randTerm 22 32)) := by
    intro b hb
    rw [htrBase_eq] at hb
    cases hw : cfg.w.withOpk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb
      have := (baseAttackerKnows_setupTr4 cfg.ks.alice cfg.ks.bob b).mp hb
      tauto
    · simp only [hw, ↓reduceIte] at hb
      have := (baseAttackerKnows_setupTr5 cfg.ks.alice cfg.ks.bob b).mp hb
      rw [baseAttackerKnows_setupTr4] at this
      tauto
  refine
    { len_eq := by rw [hlen0, hlenN]
      base_le := by omega
      net_proj := fun i m hm => by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · have h0 : tr0.getMessageSentAt i = (setupTrace r0).getMessageSentAt i := by
            simp only [DY.Trace.getMessageSentAt_eq_1, htr0_base_at?_lt i hlt]
          have hN : trN.getMessageSentAt i = (setupTrace r0).getMessageSentAt i := by
            simp only [DY.Trace.getMessageSentAt_eq_1, htrN_base_at?_lt i hlt]
          rw [hN] at hm
          have hbm : (setupTrace r0).BaseAttackerKnows m :=
            DY.Trace.prove_BaseAttackerKnows DY.Network.baseAttackerKnowledge _ (NetE m) m i
              ((DY.Trace.MessageSentAt_eq_1 (setupTrace r0) m i).mp
                ((DY.Trace.MessageSentAt_eq_getMessageSentAt m i _).mpr hm))
              ((DY.Network.baseAttackerKnowledge_attackerKnows _ _ _).mpr rfl)
          have hpid := (setupBase_term_inv cfg hM (hbase_net_cases m hbm) (trN := trN) (tr0 := tr0)).1
          rw [h0, hm, hpid]
        · have hi_lt : i < trN.length := by
            rw [DY.Trace.getMessageSentAt_eq_1] at hm
            cases h : (trN.at? i : Option DY.Network.ExecEntryT) with
            | none => rw [h] at hm; cases hm
            | some _ =>
              have := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.Network.ExecEntryT) trN i
              rw [h] at this; exact this
          have hk_eq : i = (setupTrace r0).length + (i - baseLen cfg.w.withOpk) := by
            rw [hlenBase]; omega
          rw [htr0_eq, hk_eq, foldl_net_getMessageSentAt_ge]
          rw [htrN_eq] at hm
          cases hw : cfg.w.withOpk
          · have hba : cfg.baseA = 22 := by unfold ProjCfg.baseA; simp [hw]
            simp only [hw, baseLen, baseTotal, extraDelta, Bool.false_eq_true, ↓reduceIte] at hlt hlenN hi_lt ⊢
            simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte, appendGenPq, appendGenSpk] at hm
            rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
            · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
              · repeat' (first | rw [getMessageSentAt_append_rnd] at hm | rw [getMessageSentAt_append_ev] at hm | rw [getMessageSentAt_append_st] at hm)
                rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                  · repeat' (first | rw [getMessageSentAt_append_rnd] at hm | rw [getMessageSentAt_append_ev] at hm | rw [getMessageSentAt_append_st] at hm)
                    exfalso
                    have := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.Network.ExecEntryT)
                      (setupTr4 cfg.ks.alice cfg.ks.bob) i
                    rw [DY.Trace.getMessageSentAt_eq_1] at hm
                    cases hat : ((setupTr4 cfg.ks.alice cfg.ks.bob).at? i : Option DY.Network.ExecEntryT) with
                    | none => rw [hat] at hm; cases hm
                    | some _ => rw [hat, setupTr4_length] at this; omega
                  · simp only [append_length, setupTr4_length] at hi ⊢; subst hi
                    simp only [padMsgs, hw, Bool.false_eq_true, ↓reduceIte]; change some cfg.tSpkA = some (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))
                    have : DY.DiffieHellman.dhPk (randTerm 22 32) = cfg.extraPubSpkA := by
                      unfold ProjCfg.extraPubSpkA; rw [hba]
                    rw [this, projTerm_extraPubSpkA]
                · simp only [append_length, setupTr4_length] at hi ⊢; subst hi
                  simp only [padMsgs, hw, Bool.false_eq_true, ↓reduceIte]; change some cfg.tSigSpkA = some (projTerm cfg _)
                  have : DY.Signature.sign (randTerm 0 32) (randTerm 23 64)
                      (encodeEC (DY.DiffieHellman.dhPk (randTerm 22 32))) = cfg.extraSigSpkA := by
                    unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
                  rw [this, projTerm_extraSigSpkA]
              · simp only [append_length, setupTr4_length] at hi ⊢; subst hi
                simp only [padMsgs, hw, Bool.false_eq_true, ↓reduceIte]; change some cfg.tPqA = some (projTerm cfg _)
                have : DY.PQKem.kemPk (randTerm 28 64) = cfg.extraPubPqA := by
                  unfold ProjCfg.extraPubPqA; rw [hba]
                rw [this, projTerm_extraPubPqA]
            · simp only [append_length, setupTr4_length] at hi ⊢; subst hi
              simp only [padMsgs, hw, Bool.false_eq_true, ↓reduceIte]; change some cfg.tSigPqA = some (projTerm cfg _)
              have : DY.Signature.sign (randTerm 0 32) (randTerm 29 64)
                  (encodeKEM (DY.PQKem.kemPk (randTerm 28 64))) = cfg.extraSigPqA := by
                unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
              rw [this, projTerm_extraSigPqA]
          · have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
            simp only [hw, baseLen, baseTotal, extraDelta, ↓reduceIte] at hlt hlenN hi_lt ⊢
            simp only [hw, setupTraceNExplicit, ↓reduceIte, appendGenPq, appendGenSpk] at hm
            rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
            · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
              · repeat' (first | rw [getMessageSentAt_append_rnd] at hm | rw [getMessageSentAt_append_ev] at hm | rw [getMessageSentAt_append_st] at hm)
                rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                  · repeat' (first | rw [getMessageSentAt_append_rnd] at hm | rw [getMessageSentAt_append_ev] at hm | rw [getMessageSentAt_append_st] at hm)
                    rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                    · rcases getMessageSentAt_append_net_cases hm with ⟨_, hm⟩ | ⟨hi, rfl⟩
                      · repeat' (first | rw [getMessageSentAt_append_rnd] at hm | rw [getMessageSentAt_append_ev] at hm | rw [getMessageSentAt_append_st] at hm)
                        exfalso
                        have := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.Network.ExecEntryT)
                          (setupTr5 cfg.ks.alice cfg.ks.bob) i
                        rw [DY.Trace.getMessageSentAt_eq_1] at hm
                        cases hat : ((setupTr5 cfg.ks.alice cfg.ks.bob).at? i : Option DY.Network.ExecEntryT) with
                        | none => rw [hat] at hm; cases hm
                        | some _ => rw [hat, setupTr5_length] at this; omega
                      · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                        simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tOtB = some (projTerm cfg ProjCfg.extraPubOtB)
                        rw [projTerm_extraPubOtB cfg hw]
                    · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                      simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tSigOtB = some (projTerm cfg ProjCfg.extraSigOtB)
                      rw [projTerm_extraSigOtB cfg hw]
                  · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                    simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tSpkA = some (projTerm cfg _)
                    have : DY.DiffieHellman.dhPk (randTerm 32 32) = cfg.extraPubSpkA := by
                      unfold ProjCfg.extraPubSpkA; rw [hba]
                    rw [this, projTerm_extraPubSpkA]
                · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                  simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tSigSpkA = some (projTerm cfg _)
                  have : DY.Signature.sign (randTerm 0 32) (randTerm 33 64)
                      (encodeEC (DY.DiffieHellman.dhPk (randTerm 32 32))) = cfg.extraSigSpkA := by
                    unfold ProjCfg.extraSigSpkA ProjCfg.extraPubSpkA; rw [hba]
                  rw [this, projTerm_extraSigSpkA]
              · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
                simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tPqA = some (projTerm cfg _)
                have : DY.PQKem.kemPk (randTerm 38 64) = cfg.extraPubPqA := by
                  unfold ProjCfg.extraPubPqA; rw [hba]
                rw [this, projTerm_extraPubPqA]
            · simp only [append_length, setupTr5_length] at hi ⊢; subst hi
              simp only [padMsgs, hw, ↓reduceIte]; change some cfg.tSigPqA = some (projTerm cfg _)
              have : DY.Signature.sign (randTerm 0 32) (randTerm 39 64)
                  (encodeKEM (DY.PQKem.kemPk (randTerm 38 64))) = cfg.extraSigPqA := by
                unfold ProjCfg.extraSigPqA ProjCfg.extraPubPqA; rw [hba]
              rw [this, projTerm_extraSigPqA]
      net_ge := fun i hi => by
        have hN : ¬ i < trN.length := by omega
        have h0 : ¬ i < tr0.length := by omega
        simp [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?, hN, h0]
      base_knows_fwd := fun b hb => by
        rcases htrN_base_knows_cases b hb with hbase | hextra
        · obtain ⟨hpid, hts, _⟩ := setupBase_term_inv cfg hM (hbase_net_cases b hbase) (trN := trN) (tr0 := tr0)
          have hkb0 : b.AttackerKnows tr0 :=
            DY.Bytes.AttackerKnows_le b (setupTrace r0) tr0 hle_base_tr0
              (DY.Bytes.AttackerKnows.prove_from_base b (setupTrace r0) hbase)
          exact ⟨hts.1, hts.2.1, hts.2.2.1, hts.2.2.2, by rwa [hpid]⟩
        · obtain ⟨hs, hn, hf, he, hpure⟩ := setupExtra_term_inv cfg (tr0 := tr0) hExtra hextra
          exact ⟨hs, hn, hf, he, pureLitConcat_attackerKnows tr0 hpure⟩
      net_bwd := fun b hb => by
        rw [htr0_eq, foldl_net_baseAttackerKnows] at hb
        rcases hb with hmem | hbase
        · left
          unfold padMsgs at hmem
          cases hw : cfg.w.withOpk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _
          · simp only [hw, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact pureLitConcat_litOf _ | exact pureLitConcat_tagSetup _ _ _
        · right
          obtain ⟨hpid, hts, hd⟩ := setupBase_term_inv cfg hM (hbase_net_cases b hbase) (trN := trN) (tr0 := tr0)
          have hkbN : b.AttackerKnows trN :=
            DY.Bytes.AttackerKnows_le b (setupTrace r0) trN hle_base_trN
              (DY.Bytes.AttackerKnows.prove_from_base b (setupTrace r0) hbase)
          exact ⟨b, hpid.symm, hkbN, hts.1, hd, hts.2.2.1⟩
      extra_known := hExtra
      rnd_ge := fun i hi => by
        have hN : ¬ i < trN.length := by omega
        have h0 : ¬ i < tr0.length := by omega
        simp [DY.Trace.at?, hN, h0]
      pqSt_lt := fun i hi => by
        unfold DY.ExecTrace.getLocalStateAt
        rw [htr0_base_at?_lt i hi, htrN_base_at?_lt i hi]
      pqSt_ge := fun i hi => by
        unfold DY.ExecTrace.getLocalStateAt
        rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) padMsgs (setupTrace r0) i]
        have hge : ¬ i < (setupTrace r0).length := by omega
        simp [DY.Trace.at?, hge]
      pqSt_trN := fun i ls hls => by
        rw [htrN_eq] at hls
        cases hw : cfg.w.withOpk
        · have hba : cfg.baseA = 22 := by unfold ProjCfg.baseA; simp [hw]
          simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte, appendGenPq, appendGenSpk] at hls
          repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
          rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
          · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
            rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
            · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
              rcases setupTr4_pqSt_cases hls with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · right; right; right; right; right; right; left
              simp only [append_length, setupTr4_length] at hi ⊢; rw [hba]; exact ⟨by omega, rfl⟩
          · right; right; right; right; right; right; right
            simp only [append_length, setupTr4_length] at hi ⊢; rw [hba]; exact ⟨by omega, rfl⟩
        · have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
          simp only [hw, setupTraceNExplicit, ↓reduceIte, appendGenPq, appendGenSpk] at hls
          repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
          rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
          · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
            rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
            · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
              rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
              · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
                unfold setupTr5 at hls
                repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
                rcases getLocalStateAt_pq_append_st_cases hls with ⟨_, hls⟩ | ⟨hi, rfl⟩
                · repeat' (first | rw [getLocalStateAt_pq_append_net] at hls | rw [getLocalStateAt_pq_append_rnd] at hls | rw [getLocalStateAt_pq_append_ev] at hls)
                  rcases setupTr4_pqSt_cases hls with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · right; right; right; right; left
                  simp only [append_length, setupTr4_length] at hi ⊢; exact ⟨trivial, by omega, trivial⟩
              · right; right; right; right; right; left
                simp only [append_length, setupTr5_length] at hi ⊢; exact ⟨trivial, by omega, trivial⟩
            · right; right; right; right; right; right; left
              simp only [append_length, setupTr5_length] at hi ⊢; rw [hba]; exact ⟨by omega, rfl⟩
          · right; right; right; right; right; right; right
            simp only [append_length, setupTr5_length] at hi ⊢; rw [hba]; exact ⟨by omega, rfl⟩
      trSt_eq := fun i => by
        have h0 : tr0.getLocalStateAt TRState i = none := by
          unfold DY.ExecTrace.getLocalStateAt
          rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) padMsgs (setupTrace r0) i]
          change (setupTrace r0).getLocalStateAt TRState i = none
          rw [htrBase_eq]; cases cfg.w.withOpk <;>
            simp [setupTr4_no_trSt, setupTr5_no_trSt]
        have hN : trN.getLocalStateAt TRState i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_trSt, appendGenSpk_no_trSt,
              setupTr4_no_trSt, setupTr5_no_trSt]
        rw [h0, hN]; rfl
      trSt_safe := fun i ls hls => by
        exfalso
        have hN : trN.getLocalStateAt TRState i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_trSt, appendGenSpk_no_trSt,
              setupTr4_no_trSt, setupTr5_no_trSt]
        rw [hN] at hls; cases hls
      trEv_eq := fun i => by
        have h0 : tr0.getEventAt TREvent i = none := by
          rw [DY.Trace.getEventAt_eq_1]
          rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) padMsgs (setupTrace r0) i]
          rw [← DY.Trace.getEventAt_eq_1]
          rw [htrBase_eq]; cases cfg.w.withOpk <;>
            simp [setupTr4_no_trEv, setupTr5_no_trEv]
        have hN : trN.getEventAt TREvent i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_trEv, appendGenSpk_no_trEv,
              setupTr4_no_trEv, setupTr5_no_trEv]
        rw [h0, hN]; rfl
      trEv_safe := fun i ev hev => by
        exfalso
        have hN : trN.getEventAt TREvent i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_trEv, appendGenSpk_no_trEv,
              setupTr4_no_trEv, setupTr5_no_trEv]
        rw [hN] at hev; cases hev
      cEv_eq := fun i => by
        have h0 : tr0.getEventAt ComposedEvent i = none := by
          rw [DY.Trace.getEventAt_eq_1]
          rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) padMsgs (setupTrace r0) i]
          rw [← DY.Trace.getEventAt_eq_1]
          rw [htrBase_eq]; cases cfg.w.withOpk <;>
            simp [setupTr4_no_cEv, setupTr5_no_cEv]
        have hN : trN.getEventAt ComposedEvent i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_cEv, appendGenSpk_no_cEv,
              setupTr4_no_cEv, setupTr5_no_cEv]
        rw [h0, hN]; rfl
      cEv_safe := fun i ev hev => by
        exfalso
        have hN : trN.getEventAt ComposedEvent i = none := by
          rw [htrN_eq]; cases cfg.w.withOpk <;>
            simp [setupTraceNExplicit, appendGenPq_no_cEv, appendGenSpk_no_cEv,
              setupTr4_no_cEv, setupTr5_no_cEv]
        rw [hN] at hev; cases hev
      pqEv_lt := fun i hi => by
        have h0 : tr0.getEventAt PQXDHEvent i = (setupTrace r0).getEventAt PQXDHEvent i := by
          simp only [DY.Trace.getEventAt_eq_1, htr0_base_at?_lt i hi]
        have hN : trN.getEventAt PQXDHEvent i = (setupTrace r0).getEventAt PQXDHEvent i := by
          simp only [DY.Trace.getEventAt_eq_1, htrN_base_at?_lt i hi]
        rw [h0, hN]
        cases hev : (setupTrace r0).getEventAt PQXDHEvent i with
        | none => rfl
        | some ev =>
          simp only [Option.map_some, Option.some.injEq]
          rw [htrBase_eq] at hev
          have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
          cases hw : cfg.w.withOpk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hev
            rcases setupTr4_pqEv_cases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 0) (by omega), projTerm_id_vk]
            · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 5) (by omega), projTerm_id_vk]
            · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 10) (by omega)]
            · simp [projPQXDHEvent, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]
          · have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
            simp only [hw, ↓reduceIte] at hev
            unfold setupTr5 at hev
            repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
            rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
              rcases setupTr4_pqEv_cases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 0) (by omega), projTerm_id_vk]
              · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 5) (by omega), projTerm_id_vk]
              · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 10) (by omega)]
              · simp [projPQXDHEvent, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]
            · simp [projPQXDHEvent, projTerm_id_base_dhPk cfg (ts := 22) (by omega)]
      pqEv_mid := fun i h1 _ => by
        refine ⟨?_, ?_⟩
        · rw [DY.Trace.getEventAt_eq_1]
          rw [htr0_eq, foldl_net_at?_nonNet (fun _ => rfl) padMsgs (setupTrace r0) i]
          have hge : ¬ i < (setupTrace r0).length := by omega
          simp [DY.Trace.at?, hge]
        · intro ev hev
          rw [htrN_eq] at hev
          cases hw : cfg.w.withOpk
          · simp only [hw, baseLen, Bool.false_eq_true, ↓reduceIte] at h1
            simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte, appendGenPq, appendGenSpk] at hev
            repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
            rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
              rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
                exfalso
                rcases setupTr4_pqEv_cases hev with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              · left; exact ⟨_, _, rfl⟩
            · right; exact ⟨_, _, rfl⟩
          · simp only [hw, baseLen, ↓reduceIte] at h1
            simp only [hw, setupTraceNExplicit, ↓reduceIte, appendGenPq, appendGenSpk] at hev
            repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
            rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
              rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
                rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
                · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
                  exfalso
                  unfold setupTr5 at hev
                  repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
                  rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨hi, _⟩
                  · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
                    rcases setupTr4_pqEv_cases hev with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                  · simp only [append_length, setupTr4_length] at hi; omega
                · right; exact ⟨_, _, rfl⟩
              · left; exact ⟨_, _, rfl⟩
            · right; exact ⟨_, _, rfl⟩
      pqEv_ge := fun i hi => by
        have hN : ¬ i < trN.length := by omega
        have h0 : ¬ i < tr0.length := by omega
        simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hN, h0]
      pqEv_safe := fun i ev hev hrange => by
        rcases hrange with hlt | hge
        · have hN : trN.getEventAt PQXDHEvent i = (setupTrace r0).getEventAt PQXDHEvent i := by
            simp only [DY.Trace.getEventAt_eq_1, htrN_base_at?_lt i hlt]
          rw [hN, htrBase_eq] at hev
          cases hw : cfg.w.withOpk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hev
            rcases setupTr4_pqEv_cases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact ⟨(setupBase_term_inv cfg hM (Or.inl rfl)).2.1,
                (setupBase_term_inv cfg hM (Or.inr (Or.inl rfl))).2.1⟩
            · exact ⟨(setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inl rfl)))).2.1,
                (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1⟩
            · exact (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1
            · exact (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.1
          · simp only [hw, ↓reduceIte] at hev
            unfold setupTr5 at hev; repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
            rcases getEventAt_pq_append_ev_cases hev with ⟨_, hev⟩ | ⟨_, rfl⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at hev | rw [getEventAt_pq_append_rnd] at hev | rw [getEventAt_pq_append_st] at hev)
              rcases setupTr4_pqEv_cases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact ⟨(setupBase_term_inv cfg hM (Or.inl rfl)).2.1,
                  (setupBase_term_inv cfg hM (Or.inr (Or.inl rfl))).2.1⟩
              · exact ⟨(setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inl rfl)))).2.1,
                  (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1⟩
              · exact (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1
              · exact (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.1
            · exact (setupBase_term_inv cfg hM (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, rfl⟩))))))))).2.1
        · exfalso
          have hN : ¬ i < trN.length := by omega
          simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hN] at hev
      idReg_eq := fun i p ik vk hon h => by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · have hN : trN.getEventAt PQXDHEvent i = (setupTrace r0).getEventAt PQXDHEvent i := by
            simp only [DY.Trace.getEventAt_eq_1, htrN_base_at?_lt i hlt]
          rw [hN, htrBase_eq] at h
          cases hw : cfg.w.withOpk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            rcases setupTr4_pqEv_cases h with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
            · cases heq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases heq; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases heq
            · cases heq
          · simp only [hw, ↓reduceIte] at h
            unfold setupTr5 at h; repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
            rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases setupTr4_pqEv_cases h with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
              · cases heq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
              · cases heq; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩
              · cases heq
              · cases heq
            · cases h
        · exfalso
          by_cases hlt2 : i < baseTotal cfg.w.withOpk
          · rw [htrN_eq] at h
            cases hw : cfg.w.withOpk
            · simp only [hw, baseLen, Bool.false_eq_true, ↓reduceIte] at hlt
              simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte, appendGenPq, appendGenSpk] at h
              repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                  rcases setupTr4_pqEv_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                · cases h
              · cases h
            · simp only [hw, baseLen, ↓reduceIte] at hlt
              simp only [hw, setupTraceNExplicit, ↓reduceIte, appendGenPq, appendGenSpk] at h
              repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                  rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                  · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                    unfold setupTr5 at h; repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                    rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                    · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                      rcases setupTr4_pqEv_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                    · cases h
                  · cases h
                · cases h
              · cases h
          · have hge : ¬ i < trN.length := by omega
            simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hge] at h
      bobDone_lr := fun i b a ikB ikA spk pqpk opk ek ct keys h => by
        exfalso
        by_cases hlt : i < baseLen cfg.w.withOpk
        · have hN : trN.getEventAt PQXDHEvent i = (setupTrace r0).getEventAt PQXDHEvent i := by
            simp only [DY.Trace.getEventAt_eq_1, htrN_base_at?_lt i hlt]
          rw [hN, htrBase_eq] at h
          cases hw : cfg.w.withOpk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
            rcases setupTr4_pqEv_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · simp only [hw, ↓reduceIte] at h
            unfold setupTr5 at h; repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
            rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
            · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases setupTr4_pqEv_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · cases h
        · by_cases hlt2 : i < baseTotal cfg.w.withOpk
          · rw [htrN_eq] at h
            cases hw : cfg.w.withOpk
            · simp only [hw, baseLen, Bool.false_eq_true, ↓reduceIte] at hlt
              simp only [hw, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte, appendGenPq, appendGenSpk] at h
              repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                  rcases setupTr4_pqEv_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                · cases h
              · cases h
            · simp only [hw, baseLen, ↓reduceIte] at hlt
              simp only [hw, setupTraceNExplicit, ↓reduceIte, appendGenPq, appendGenSpk] at h
              repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
              rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
              · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                  rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                  · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                    unfold setupTr5 at h; repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                    rcases getEventAt_pq_append_ev_cases h with ⟨_, h⟩ | ⟨_, h⟩
                    · repeat' (first | rw [getEventAt_pq_append_net] at h | rw [getEventAt_pq_append_rnd] at h | rw [getEventAt_pq_append_st] at h)
                      rcases setupTr4_pqEv_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                    · cases h
                  · cases h
                · cases h
              · cases h
          · have hge : ¬ i < trN.length := by omega
            simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hge] at h }

/-! ## 5. Trace-Query Commutation and Unified `stepView_projStep` -/

theorem projSessionInfo_inj (cfg : ProjCfg) (hM : 1 ≤ cfg.M)
    {s₁ s₂ : SessionInfo}
    (hs1 : SafeTerm cfg s₁.sid) (hd1 : termDepth s₁.sid ≤ cfg.M)
    (hs2 : SafeTerm cfg s₂.sid) (hd2 : termDepth s₂.sid ≤ cfg.M)
    (h : projSessionInfo cfg s₁ = projSessionInfo cfg s₂) : s₁ = s₂ := by
  cases s₁; cases s₂
  unfold projSessionInfo at h
  injection h with hsid hinit hme hpeer
  have := projTerm_inj cfg hM hs1 hd1 hs2 hd2 hsid
  subst this; subst hinit; subst hme; subst hpeer; rfl

theorem traceRel_isCurrentSnapshot {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (stateIdx : Nat) :
    isCurrentSnapshot tr0 stateIdx = isCurrentSnapshot trN stateIdx := by
  unfold isCurrentSnapshot DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
  have hget : ∀ k, (tr0.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st) =
      ((trN.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st)).map
        (fun ls => { ls with state := projTRState cfg ls.state }) := fun k => hr.trSt_eq k
  rw [hr.len_eq, hget stateIdx]
  cases h : ((trN.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))).map (·.st)) with
  | none => rfl
  | some st =>
    simp only [Option.map_some]
    congr 1; funext j
    rw [hget j]
    cases ((trN.at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).map (·.st)) with
    | none => rfl
    | some st' => rfl

theorem traceRel_isSkippedChainCurrent {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (skIdx : Nat)
    (h : isSkippedChainCurrent trN skIdx = true) :
    isSkippedChainCurrent tr0 skIdx = true := by
  unfold isSkippedChainCurrent at h ⊢
  rw [hr.trEv_eq skIdx, hr.len_eq]
  cases hev : trN.getEventAt TREvent skIdx with
  | none => rw [hev] at h; cases h
  | some ev =>
    rw [hev] at h
    cases ev with
    | SkippedKeyStored s pk n seed rIdx src =>
      simp only [Option.map_some, projTREvent, List.any_eq_true, List.mem_range,
        Bool.and_eq_true] at h ⊢
      obtain ⟨stateIdx, hlt, hcur, hmatch⟩ := h
      refine ⟨stateIdx, hlt, ?_, ?_⟩
      · rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hcur
      · have hst := hr.trSt_eq stateIdx
        unfold DY.ExecTrace.getLocalStateAt at hst
        cases hatN : (trN.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) with
        | none => rw [hatN] at hmatch; cases hmatch
        | some e =>
          rw [hatN, Option.map_some] at hst
          cases hat0 : (tr0.at? stateIdx : Option (DY.PersistentGlobalState.State.ExecEntryT
              (DY.PersistentLocalState.LocalState TRState))) with
          | none => rw [hat0, Option.map_none] at hst; cases hst
          | some e0 =>
            rw [hat0, Option.map_some, Option.map_some, Option.some.injEq] at hst
            rw [hatN] at hmatch
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch ⊢
            obtain ⟨⟨hp, hsi⟩, hfind⟩ := hmatch
            rw [hst]
            refine ⟨⟨hp, ?_⟩, ?_⟩
            · dsimp only [DY.Libsignal.TripleRatchet.DRState.sessionInfo, projTRState, projDRState,
                projSessionInfo] at hsi ⊢
              rw [← hsi]
            · simp only [Option.isSome_iff_exists] at hfind ⊢
              obtain ⟨c, hc⟩ := hfind
              have hmem := List.mem_of_find?_eq_some hc
              have hpred := List.find?_some hc
              simp only [beq_iff_eq] at hpred
              dsimp only [projTRState, projDRState]
              have hex : ∃ c' ∈ e.st.state.toDRState.recv.map (projRecvChain cfg),
                  (c'.ratchetKey == projTerm cfg pk) = true :=
                ⟨projRecvChain cfg c, List.mem_map.mpr ⟨c, hmem, rfl⟩, by
                  simp [projRecvChain, hpred]⟩
              obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
              exact ⟨c0, hc0⟩
    | _ => simp at h

theorem traceRel_opkUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (b : Participant) {opk : DY.Bytes} (hs : SafeTerm cfg opk) (hdopk : termDepth opk ≤ cfg.M) :
    DY.Libsignal.PQXDH.opkUsedB tr0 b (projTerm cfg opk) = DY.Libsignal.PQXDH.opkUsedB trN b opk := by
  unfold DY.Libsignal.PQXDH.opkUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i
  have h0eq : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (tr0.getEventAt PQXDHEvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) <;> rfl
  have hNeq : (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (trN.getEventAt PQXDHEvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) <;> rfl
  rw [h0eq, hNeq]
  by_cases hlt : i < baseLen cfg.w.withOpk
  · rw [hr.pqEv_lt i hlt]
    cases hev : trN.getEventAt PQXDHEvent i with
    | none => rfl
    | some ev =>
      cases ev with
      | OPKUsed b' o =>
        simp only [Option.map_some, projPQXDHEvent]
        have hso : SafeTerm cfg o := (hr.pqEv_safe i _ hev (Or.inl hlt)).1
        have hdo : termDepth o ≤ cfg.M := hd.2.2.2.1 i _ hev
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨projTerm_inj cfg hM hso hdo hs hdopk, congrArg (projTerm cfg)⟩
      | _ => rfl
  · by_cases hmid : i < baseTotal cfg.w.withOpk
    · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid i (by omega) hmid
      rw [h0none]
      cases hev : trN.getEventAt PQXDHEvent i with
      | none => rfl
      | some ev =>
        rcases hNmid ev hev with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    · rw [hr.pqEv_ge i (by omega)]
      cases hev : trN.getEventAt PQXDHEvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | OPKUsed b' o =>
          simp only [Option.map_some, projPQXDHEvent]
          have hso : SafeTerm cfg o := (hr.pqEv_safe i _ hev (Or.inr (by omega))).1
          have hdo : termDepth o ≤ cfg.M := hd.2.2.2.1 i _ hev
          congr 1; apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          exact ⟨projTerm_inj cfg hM hso hdo hs hdopk, congrArg (projTerm cfg)⟩
        | _ => rfl

theorem traceRel_skippedKeyUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (skIdx : Nat) :
    skippedKeyUsedB tr0 skIdx = skippedKeyUsedB trN skIdx := by
  unfold skippedKeyUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i
  have h0eq : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (tr0.getEventAt TREvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) <;> rfl
  have hNeq : (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (trN.getEventAt TREvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) <;> rfl
  rw [h0eq, hNeq, hr.trEv_eq i]
  cases trN.getEventAt TREvent i with
  | none => rfl
  | some ev => cases ev <;> rfl

theorem traceRel_receiverKeyUsedB {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    {s : SessionInfo} {seed : DY.Bytes}
    (hss : SafeTerm cfg s.sid) (hds : termDepth s.sid ≤ cfg.M)
    (hsd : SafeTerm cfg seed) (hdd : termDepth seed ≤ cfg.M)
    (n : UInt32) (rIdx : Nat) :
    DY.Libsignal.TripleRatchet.receiverKeyUsedB tr0 (projSessionInfo cfg s) (projTerm cfg seed) n rIdx =
      DY.Libsignal.TripleRatchet.receiverKeyUsedB trN s seed n rIdx := by
  unfold DY.Libsignal.TripleRatchet.receiverKeyUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.len_eq]
  congr 1; funext i
  have h0eq : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (tr0.getEventAt TREvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) <;> rfl
  have hNeq : (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      (trN.getEventAt TREvent i).map (⟨·⟩) := by
    rw [DY.Trace.getEventAt_eq_1]; cases (trN.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) <;> rfl
  rw [h0eq, hNeq, hr.trEv_eq i]
  cases hev : trN.getEventAt TREvent i with
  | none => rfl
  | some ev =>
    cases ev with
    | MessageKey s' dir seed' pqSalt n' rIdx' pIdx =>
      cases dir
      · rfl
      · simp only [Option.map_some, projTREvent]
        have hs' := hr.trEv_safe i _ hev
        have hd' := hd.2.2.1 i _ hev
        simp only [TREventSafe, maxDepthTREvent] at hs' hd'
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨projSessionInfo_inj cfg hM hs'.1.1 (Nat.le_trans (Nat.le_max_left _ _) hd') hss hds h1,
                 projTerm_inj cfg hM hs'.2.1.1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hd')) hsd hdd h2,
                 h3, h4⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
    | _ => rfl

theorem traceRel_sessionHasDecrypted {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    {s : SessionInfo} (hss : SafeTerm cfg s.sid) (hds : termDepth s.sid ≤ cfg.M) (stateIdx : Nat) :
    sessionHasDecrypted tr0 (projSessionInfo cfg s) stateIdx = sessionHasDecrypted trN s stateIdx := by
  unfold sessionHasDecrypted
  congr 1; funext j
  rw [hr.trEv_eq j]
  cases hev : trN.getEventAt TREvent j with
  | none => rfl
  | some ev =>
    cases ev with
    | MessageKey s' dir seed' pqSalt n' rIdx' pIdx =>
      cases dir
      · rfl
      · simp only [Option.map_some, projTREvent]
        have hs' := hr.trEv_safe j _ hev
        have hd' := hd.2.2.1 j _ hev
        simp only [TREventSafe, maxDepthTREvent] at hs' hd'
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨projSessionInfo_inj cfg hM hs'.1.1 (Nat.le_trans (Nat.le_max_left _ _) hd') hss hds,
               congrArg (projSessionInfo cfg)⟩
    | _ => rfl

private theorem filterMap_map_congr {α β γ : Type} (xs : List α)
    (f : α → Option β) (g : α → Option γ) (h : β → γ)
    (heq : ∀ x ∈ xs, g x = (f x).map h) :
    xs.filterMap g = (xs.filterMap f).map h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [heq x (by simp)]
    cases f x with
    | none => exact ih (fun y hy => heq y (by simp [hy]))
    | some b =>
      simp only [Option.map_some, List.map_cons]
      congr 1; exact ih (fun y hy => heq y (by simp [hy]))

theorem traceRel_pendingPreKey {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (stateIdx : Nat) :
    pendingPreKey tr0 stateIdx =
      (pendingPreKey trN stateIdx).map (fun p => (projTerm cfg p.1, projTerm cfg p.2)) := by
  unfold pendingPreKey
  rw [hr.trSt_eq stateIdx]
  cases hls : trN.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    simp only [Option.map_some]
    have hss : SafeTerm cfg (ls.state.sessionInfo ls.participant).sid :=
      (hr.trSt_safe stateIdx ls hls).2.2.2.2.2.1.1
    have hds : termDepth (ls.state.sessionInfo ls.participant).sid ≤ cfg.M :=
      (trState_field_depths (hd.2.1 stateIdx ls hls)).2.2.2.2.2.1
    have hsi : (projTRState cfg ls.state).sessionInfo ls.participant =
        projSessionInfo cfg (ls.state.sessionInfo ls.participant) := rfl
    rw [hsi, traceRel_sessionHasDecrypted hM hr hd hss hds stateIdx]
    cases sessionHasDecrypted trN (ls.state.sessionInfo ls.participant) stateIdx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfind_eq : ∀ {α : Type} (tr : ExecTrace) (s0 : SessionInfo) (f : PQXDHEvent → Option α),
          (sessionHandshakeEvents tr s0).findSome? f =
          ((List.range tr.length).filterMap fun i =>
            match tr.getEventAt ComposedEvent i with
            | some (.HandshakeSession s d) =>
              if s = s0 then (tr.getEventAt PQXDHEvent d).bind f else none
            | none => none).head? := by
        intro α tr s0 f
        unfold sessionHandshakeEvents
        have haux : ∀ (is : List Nat),
            (is.filterMap fun i =>
              match tr.getEventAt ComposedEvent i with
              | some (.HandshakeSession s d) => if s = s0 then tr.getEventAt PQXDHEvent d else none
              | none => none).findSome? f =
            (is.filterMap fun i =>
              match tr.getEventAt ComposedEvent i with
              | some (.HandshakeSession s d) =>
                if s = s0 then (tr.getEventAt PQXDHEvent d).bind f else none
              | none => none).head? := by
          intro is; induction is with
          | nil => rfl
          | cons i is ih =>
            simp only [List.filterMap_cons]
            cases tr.getEventAt ComposedEvent i with
            | none => exact ih
            | some ev =>
              cases ev with
              | HandshakeSession s d =>
                by_cases hs : s = s0
                · simp only [hs, ↓reduceIte]
                  cases tr.getEventAt PQXDHEvent d with
                  | none => exact ih
                  | some e =>
                    cases hf : f e with
                    | none => simp [hf, ih]
                    | some v => simp [hf]
                · simp only [hs, ↓reduceIte]; exact ih
        exact haux (List.range tr.length)
      rw [hfind_eq tr0, hfind_eq trN, hr.len_eq, ← List.head?_map]
      congr 1
      apply filterMap_map_congr
      intro i _
      rw [hr.cEv_eq i]
      cases hev : trN.getEventAt ComposedEvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | HandshakeSession s d =>
          simp only [Option.map_some, projComposedEvent]
          have hsc : SafeTerm cfg s.sid := (hr.cEv_safe i _ hev).1
          have hdc : termDepth s.sid ≤ cfg.M := hd.2.2.2.2 i _ hev
          have hiff : projSessionInfo cfg s = projSessionInfo cfg (ls.state.sessionInfo ls.participant) ↔
              s = ls.state.sessionInfo ls.participant :=
            ⟨projSessionInfo_inj cfg hM hsc hdc hss hds, congrArg (projSessionInfo cfg)⟩
          by_cases heq : s = ls.state.sessionInfo ls.participant
          · simp only [heq, ↓reduceIte]
            by_cases hdlt : d < baseLen cfg.w.withOpk
            · rw [hr.pqEv_lt d hdlt]; cases trN.getEventAt PQXDHEvent d with
              | none => rfl | some e => cases e <;> rfl
            · by_cases hdmid : d < baseTotal cfg.w.withOpk
              · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid d (by omega) hdmid
                rw [h0none]
                cases he : trN.getEventAt PQXDHEvent d with
                | none => rfl
                | some e => rcases hNmid e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
              · rw [hr.pqEv_ge d (by omega)]; cases trN.getEventAt PQXDHEvent d with
                | none => rfl | some e => cases e <;> rfl
          · have hne : projSessionInfo cfg s ≠ projSessionInfo cfg (ls.state.sessionInfo ls.participant) :=
              fun h => heq (hiff.mp h)
            simp only [heq, hne, ↓reduceIte, Option.map_none]
    · simp only [↓reduceIte, Option.map_none]

theorem traceRel_sessionBaseKeys {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (stateIdx : Nat) :
    sessionBaseKeys tr0 stateIdx = (sessionBaseKeys trN stateIdx).map (projTerm cfg) := by
  unfold sessionBaseKeys
  rw [hr.trSt_eq stateIdx]
  cases hls : trN.getLocalStateAt TRState stateIdx with
  | none => rfl
  | some ls =>
    simp only [Option.map_some]
    have hss : SafeTerm cfg (ls.state.sessionInfo ls.participant).sid :=
      (hr.trSt_safe stateIdx ls hls).2.2.2.2.2.1.1
    have hds : termDepth (ls.state.sessionInfo ls.participant).sid ≤ cfg.M :=
      (trState_field_depths (hd.2.1 stateIdx ls hls)).2.2.2.2.2.1
    have hsi : (projTRState cfg ls.state).sessionInfo ls.participant =
        projSessionInfo cfg (ls.state.sessionInfo ls.participant) := rfl
    rw [hsi]
    have haux : ∀ {α : Type} (tr : ExecTrace) (s0 : SessionInfo) (f : PQXDHEvent → Option α),
        (sessionHandshakeEvents tr s0).filterMap f =
        (List.range tr.length).filterMap fun i =>
          match tr.getEventAt ComposedEvent i with
          | some (.HandshakeSession s d) =>
            if s = s0 then (tr.getEventAt PQXDHEvent d).bind f else none
          | none => none := by
      intro α tr s0 f; unfold sessionHandshakeEvents
      have hl : ∀ (is : List Nat),
          (is.filterMap fun i =>
            match tr.getEventAt ComposedEvent i with
            | some (.HandshakeSession s d) => if s = s0 then tr.getEventAt PQXDHEvent d else none
            | none => none).filterMap f =
          is.filterMap fun i =>
            match tr.getEventAt ComposedEvent i with
            | some (.HandshakeSession s d) =>
              if s = s0 then (tr.getEventAt PQXDHEvent d).bind f else none
            | none => none := by
        intro is; induction is with
        | nil => rfl
        | cons i is ih =>
          simp only [List.filterMap_cons]
          cases tr.getEventAt ComposedEvent i with
          | none => exact ih
          | some ev =>
            cases ev with
            | HandshakeSession s d =>
              by_cases hs : s = s0
              · simp only [hs, ↓reduceIte]
                cases tr.getEventAt PQXDHEvent d with
                | none => exact ih
                | some e =>
                  cases hf : f e with
                  | none => simp [hf, ih]
                  | some v => simp [hf, ih]
              · simp only [hs, ↓reduceIte]; exact ih
      exact hl (List.range tr.length)
    rw [haux tr0, haux trN, hr.len_eq]
    apply filterMap_map_congr
    intro i _
    rw [hr.cEv_eq i]
    cases hev : trN.getEventAt ComposedEvent i with
    | none => rfl
    | some ev =>
      cases ev with
      | HandshakeSession s d =>
        simp only [Option.map_some, projComposedEvent]
        have hsc : SafeTerm cfg s.sid := (hr.cEv_safe i _ hev).1
        have hdc : termDepth s.sid ≤ cfg.M := hd.2.2.2.2 i _ hev
        have hiff : projSessionInfo cfg s = projSessionInfo cfg (ls.state.sessionInfo ls.participant) ↔
            s = ls.state.sessionInfo ls.participant :=
          ⟨projSessionInfo_inj cfg hM hsc hdc hss hds, congrArg (projSessionInfo cfg)⟩
        by_cases heq : s = ls.state.sessionInfo ls.participant
        · simp only [heq, ↓reduceIte]
          by_cases hdlt : d < baseLen cfg.w.withOpk
          · rw [hr.pqEv_lt d hdlt]; cases trN.getEventAt PQXDHEvent d with
            | none => rfl | some e => cases e <;> rfl
          · by_cases hdmid : d < baseTotal cfg.w.withOpk
            · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid d (by omega) hdmid
              rw [h0none]
              cases he : trN.getEventAt PQXDHEvent d with
              | none => rfl
              | some e => rcases hNmid e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
            · rw [hr.pqEv_ge d (by omega)]; cases trN.getEventAt PQXDHEvent d with
              | none => rfl | some e => cases e <;> rfl
        · have hne : projSessionInfo cfg s ≠ projSessionInfo cfg (ls.state.sessionInfo ls.participant) :=
            fun h => heq (hiff.mp h)
          simp only [heq, hne, ↓reduceIte, Option.map_none]

theorem traceRel_bobDoneBaseKeys {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) :
    bobDoneBaseKeys tr0 = (bobDoneBaseKeysKg trN).map (projTerm cfg) ∧
    bobDoneLrBaseKeysKg trN = bobDoneBaseKeysKg trN := by
  constructor
  · unfold bobDoneBaseKeys bobDoneBaseKeysKg
    rw [hr.len_eq]
    apply filterMap_map_congr
    intro i _
    by_cases hlt : i < baseLen cfg.w.withOpk
    · rw [hr.pqEv_lt i hlt]; cases trN.getEventAt PQXDHEvent i with
      | none => rfl | some e => cases e <;> rfl
    · by_cases hmid : i < baseTotal cfg.w.withOpk
      · obtain ⟨h0none, hNmid⟩ := hr.pqEv_mid i (by omega) hmid
        rw [h0none]
        cases he : trN.getEventAt PQXDHEvent i with
        | none => rfl
        | some e => rcases hNmid e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      · rw [hr.pqEv_ge i (by omega)]; cases trN.getEventAt PQXDHEvent i with
        | none => rfl | some e => cases e <;> rfl
  · unfold bobDoneLrBaseKeysKg bobDoneBaseKeysKg
    apply List.filterMap_congr
    intro i _
    cases he : trN.getEventAt PQXDHEvent i with
    | none => rfl
    | some e =>
      cases e with
      | BobDone b a ikB ikA spk pqpk opk ek ct keys =>
        have hlr := hr.bobDone_lr i b a ikB ikA spk pqpk opk ek ct keys he
        simp [hlr]
      | _ => rfl

theorem traceRel_newIndices {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    newIndices tr0 tr0' = newIndices trN trN' := by
  simp [newIndices, hr.len_eq, hr'.len_eq]

theorem traceRel_newRandoms {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    newRandoms tr0 tr0' = newRandoms trN trN' := by
  unfold newRandoms
  rw [traceRel_newIndices hr hr']
  apply List.filterMap_congr
  intro i hi
  have hge : baseTotal cfg.w.withOpk ≤ i := by
    simp only [newIndices, List.mem_range'_1] at hi
    have := hr.base_le; omega
  rw [hr'.rnd_ge i hge]

theorem traceRel_received {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {hs : List Nat}
    (hall : ∀ i ∈ hs, (trN.getMessageSentAt i).isSome = true) :
    received tr0 hs = (received trN hs).map (projTerm cfg) := by
  unfold received
  apply filterMap_map_congr
  intro i hi
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hall i hi)
  rw [hm, hr.net_proj i m hm]; rfl

theorem traceRel_bobOpkPk {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (b : Participant) (kh : BobKeyHandles) :
    bobOpkPk b kh tr0 = (bobOpkPk b kh trN).map (projTerm cfg) := by
  unfold bobOpkPk
  cases h : kh.opk with
  | none => rfl
  | some i =>
    simp only [Option.bind_some]
    have hget : ∀ tr : ExecTrace,
        ((DY.Libsignal.PQXDH.getKey b i .oneTimePrekey).run tr).1 =
        match tr.getLocalStateAt PQXDHState i with
        | some ls => if ls.participant = b ∧ ls.state.kind = .oneTimePrekey then some ls.state.sk else none
        | none => none := by
      intro tr
      unfold DY.Libsignal.PQXDH.getKey DY.ExecTrace.getLocalStateAt
      have hge : ((DY.PersistentGlobalState.getGlobalState i :
          Traceful (DY.PersistentLocalState.LocalState PQXDHState)).run tr).1 =
            (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
              (DY.PersistentLocalState.LocalState PQXDHState))).map (·.st) ∧
          ((DY.PersistentGlobalState.getGlobalState i :
            Traceful (DY.PersistentLocalState.LocalState PQXDHState)).run tr).2.val = tr := by
        simp only [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind,
          DY.getEntry_eq_1, DY.Traceful.run_mk]
        cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState))) with
        | none => exact ⟨rfl, rfl⟩
        | some e => simp [DY.Traceful.run_pure, DY.Traceful.run_mk]
      have hloc : ((DY.PersistentLocalState.getLocalState b i : Traceful PQXDHState).run tr).1 =
          (match (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
              (DY.PersistentLocalState.LocalState PQXDHState))).map (·.st) with
          | some ls => if ls.participant = b then some ls.state else none
          | none => none) ∧
          ((DY.PersistentLocalState.getLocalState b i : Traceful PQXDHState).run tr).2.val = tr := by
        simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind, hge.1]
        cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState))) with
        | none => exact ⟨rfl, hge.2⟩
        | some e =>
          simp only [Option.map_some, _root_.guard]
          by_cases hp : e.st.participant = b
          · simp [hp, DY.Traceful.run_pure, hge.2]
          · simp [hp, DY.Traceful.run_failure, hge.2]
      rw [DY.Traceful.run_bind]
      rcases hres : (DY.PersistentLocalState.getLocalState b i : Traceful PQXDHState).run tr with ⟨opt, tr'⟩
      rw [hres] at hloc
      dsimp only at hloc ⊢
      rw [hloc.1]
      cases (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
      | none => rfl
      | some e =>
        simp only [Option.map_some]
        by_cases hp : e.st.participant = b
        · simp only [hp, true_and, ↓reduceIte, DY.Traceful.run_bind, _root_.guard]
          by_cases hk : e.st.state.kind = .oneTimePrekey
          · simp [hk, DY.Traceful.run_pure]
          · simp [hk, DY.Traceful.run_failure]
        · simp [hp]
    rw [hget tr0, hget trN]
    by_cases hlt : i < baseLen cfg.w.withOpk
    · rw [hr.pqSt_lt i hlt]
      cases hst : trN.getLocalStateAt PQXDHState i with
      | none => rfl
      | some ls =>
        by_cases hcond : ls.participant = b ∧ ls.state.kind = .oneTimePrekey
        · simp only [hcond, and_self, ↓reduceIte, Option.map_some]
          rcases hr.pqSt_trN i ls hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> try (cases hcond.2)
          have hba : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
          rw [projTerm_id_base_dhPk cfg (by omega)]
        · simp [hcond]
    · rw [hr.pqSt_ge i (by omega)]
      cases hst : trN.getLocalStateAt PQXDHState i with
      | none => rfl
      | some ls =>
        rcases hr.pqSt_trN i ls hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨hw, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        all_goals
          try (simp only [baseLen] at hlt; split at hlt <;> omega)
        all_goals (simp)

theorem traceRel_exposures {cfg : ProjCfg} {trN trN' tr0 tr0' : ExecTrace}
    (hr : TraceRel cfg trN tr0) (hr' : TraceRel cfg trN' tr0') :
    exposures tr0 tr0' = (exposures trN trN').map (projVisEntry cfg) := by
  unfold exposures
  rw [traceRel_newIndices hr hr', List.map_append]
  congr 1
  · apply filterMap_map_congr
    intro j hj
    have hge : baseTotal cfg.w.withOpk ≤ j := by
      simp only [newIndices, List.mem_range'_1] at hj
      have := hr.base_le; omega
    unfold pqExposureAt
    rw [hr'.pqEv_ge j hge, hr'.net_ge (j + 1) (by omega)]
    cases trN'.getEventAt PQXDHEvent j with
    | none => rfl
    | some ev =>
      cases ev <;> try rfl
      all_goals
        cases trN'.getMessageSentAt (j + 1) <;> rfl
  · apply filterMap_map_congr
    intro j hj
    have hge : baseTotal cfg.w.withOpk ≤ j := by
      simp only [newIndices, List.mem_range'_1] at hj
      have := hr.base_le; omega
    unfold trExposureAt
    rw [hr'.trEv_eq j, hr'.net_ge (j + 1) (by omega)]
    cases trN'.getEventAt TREvent j with
    | none => rfl
    | some ev =>
      cases ev <;> try rfl
      all_goals
        cases trN'.getMessageSentAt (j + 1) <;> rfl

/-- Unified `stepView` commutation across all 9 reachable steps (given `s.ok trN = true` and
`(projStep cfg s).ok tr0 = true`). -/
theorem stepView_projStep {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step} (wrapped : Bool)
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (hr' : TraceRel cfg (s.next trN) ((projStep cfg s).next tr0))
    (hokN : s.ok trN = true) (hok0 : (projStep cfg s).ok tr0 = true)
    (hAlice : ∀ a b idI regB h, s = .aliceStart a b idI regB h →
      ∀ i ∈ [h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList, (trN.getMessageSentAt i).isSome = true)
    (hBob : ∀ b a kh regA mh pqI sI, s = .bobStart b a kh regA mh pqI sI →
      ∀ i ∈ [mh.ek, mh.ct, mh.msg], (trN.getMessageSentAt i).isSome = true)
    (hDec : ∀ me sI mI pqI sI', s = .messageDecrypt me sI mI pqI sI' →
      (trN.getMessageSentAt mI).isSome = true)
    (hDecSk : ∀ me sI mI skI pqI sI', s = .messageDecryptSkipped me sI mI skI pqI sI' →
      (trN.getMessageSentAt mI).isSome = true) :
    stepView (projStep cfg s) tr0 wrapped = (stepView s trN wrapped).map (projVisEntry cfg) := by
  have hrnd := traceRel_newRandoms hr hr'
  have hind := traceRel_newIndices hr hr'
  have hexp := traceRel_exposures hr hr'
  have hevIdx : ∀ p : PQXDHEvent → Bool, (∀ e, p (projPQXDHEvent cfg e) = p e) →
      eventIdx p tr0 ((projStep cfg s).next tr0) = eventIdx p trN (s.next trN) := by
    intro p hp
    unfold eventIdx
    rw [hind]
    have hcongr : ∀ (xs : List Nat), (∀ i ∈ xs, baseTotal cfg.w.withOpk ≤ i) →
        xs.find? (fun i => (((projStep cfg s).next tr0).getEventAt PQXDHEvent i |>.map p).getD false) =
        xs.find? (fun i => ((s.next trN).getEventAt PQXDHEvent i |>.map p).getD false) := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons i xs ih =>
        have hi := hxs i (by simp)
        simp only [List.find?_cons, hr'.pqEv_ge i hi]
        cases (s.next trN).getEventAt PQXDHEvent i with
        | none => exact ih (fun j hj => hxs j (by simp [hj]))
        | some e =>
          simp only [Option.map_some, hp, Option.getD_some]
          cases p e <;> simp [ih (fun j hj => hxs j (by simp [hj]))]
    exact hcongr _ (fun i hi => by simp only [newIndices, List.mem_range'_1] at hi; have := hr.base_le; omega)
  have hrecPt : receivedPlaintext tr0 ((projStep cfg s).next tr0) =
      (receivedPlaintext trN (s.next trN)).map (projTerm cfg) := by
    unfold receivedPlaintext
    rw [hind]
    have haux : ∀ xs : List Nat,
        (xs.findSome? fun i =>
          match ((projStep cfg s).next tr0).getEventAt TREvent i with
          | some (.Received _ _ _ _ m) => some m | _ => none) =
        (xs.findSome? fun i =>
          match (s.next trN).getEventAt TREvent i with
          | some (.Received _ _ _ _ m) => some m | _ => none).map (projTerm cfg) := by
      intro xs; induction xs with
      | nil => rfl
      | cons i xs ih =>
        simp only [List.findSome?_cons, hr'.trEv_eq i]
        cases (s.next trN).getEventAt TREvent i with
        | none => exact ih
        | some e => cases e <;> simp [projTREvent, ih]
    exact haux _
  have hlastSent : lastSent tr0 ((projStep cfg s).next tr0) =
      (lastSent trN (s.next trN)).map (projTerm cfg) := by
    unfold lastSent
    rw [hr.len_eq, hr'.len_eq]
    by_cases hlt : trN.length < (s.next trN).length
    · simp only [hlt, ↓reduceIte]
      exact hr'.net_ge ((s.next trN).length - 1) (by have := hr.base_le; omega)
    · simp only [hlt, ↓reduceIte, Option.map_none]
  have hencDraws : ∀ rs : List (DY.Bytes × Nat),
      (∀ r ∈ rs, projTerm cfg r.1 = r.1) →
      encDraws rs = (encDraws rs).map (projVisEntry cfg) := by
    intro rs hrs
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [encDraws, List.map_cons, projVisEntry, projVisLayout, hrs r (by simp), List.map_map]
      congr 1
      symm
      apply List.map_congr_left
      intro x hx
      have hxm : x ∈ rs := (List.mem_filter.mp hx).1
      simp [rngEntry, projVisEntry, projVisLayout, hrs x (by simp [hxm])]
  have hrs_id : ∀ r ∈ newRandoms trN (s.next trN), projTerm cfg r.1 = r.1 := by
    intro r hr_mem
    unfold newRandoms at hr_mem
    simp only [List.mem_filterMap] at hr_mem
    obtain ⟨i, _, hi⟩ := hr_mem
    cases hat : ((s.next trN).at? i : Option DY.Random.ExecEntryT) with
    | none => rw [hat] at hi; cases hi
    | some e =>
      rw [hat, Option.map_some, Option.some.injEq] at hi
      subst hi; exact projTerm_randTerm cfg i e.length
  unfold stepView
  simp only [hokN, hok0, ↓reduceIte, List.map_append, hexp]
  congr 1
  cases s with
  | aliceStart a b idI regB h =>
    dsimp only [projStep] at hrnd hevIdx ⊢
    simp only [aliceVis, List.map_cons, projVisEntry, projVisLayout]
    congr 1
    · congr 1; exact traceRel_received hr (hAlice a b idI regB h rfl)
    · rw [hevIdx isAliceDone (fun e => by cases e <;> rfl), hrnd]
      have haliceDraws : ∀ (anc : Option Nat) (xs : List DY.Bytes),
          (∀ x ∈ xs, projTerm cfg x = x) →
          aliceDraws anc xs = (aliceDraws anc xs).map (projVisEntry cfg) := by
        intro anc xs hxs
        cases xs with
        | nil => rfl
        | cons ek rest =>
          cases rest with
          | nil =>
            simp [aliceDraws, rngEntry, projVisEntry, projVisLayout, hxs ek (by simp)]
          | cons ent rest' =>
            simp only [aliceDraws, List.map_cons, List.map_nil, List.map_append, List.map_map,
              rngEntry, projVisEntry, projVisLayout, hxs ek (by simp)]
            congr 1
            · congr 1
              unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries
              rw [List.map_map]
              symm; apply List.map_congr_left
              intro j _
              simp [projVisEntry, projVisLayout, hxs ent (by simp)]
            · symm; apply List.map_congr_left
              intro d hd'
              have hdm : d ∈ rest' := List.mem_of_mem_take hd'
              simp [projVisEntry, projVisLayout, hxs d (by simp [hdm])]
      exact haliceDraws _ _ (fun x hx => by
        obtain ⟨r, hr_m, rfl⟩ := List.mem_map.mp hx; exact hrs_id r hr_m)
  | bobStart b a kh regA mh pqI sI =>
    dsimp only [projStep] at hrnd hrecPt hevIdx ⊢
    simp only [bobVis, List.map_cons, List.map_append, projVisEntry, projVisLayout]
    rw [traceRel_received hr (hBob b a kh regA mh pqI sI rfl),
        traceRel_bobOpkPk hr b kh, hrnd, hrecPt,
        hevIdx isBobDone (fun e => by cases e <;> rfl)]
    congr 1
    · congr 1
      · congr 1
        cases bobOpkPk b kh trN <;> simp
      · symm; rw [List.map_map]; apply List.map_congr_left
        intro r hr_m; simp [rngEntry, projVisEntry, projVisLayout, hrs_id r hr_m]
    · cases receivedPlaintext trN ((Step.bobStart b a kh regA mh pqI sI).next trN) <;>
        simp [projVisEntry, projVisLayout]
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    dsimp only [projStep] at hrnd hlastSent ⊢
    simp only [List.map_append]
    rw [hrnd]
    congr 1
    · exact hencDraws _ hrs_id
    · unfold encSendEntry
      rw [hlastSent, traceRel_pendingPreKey hM hr hd stateIdx]
      cases lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) with
      | none => rfl
      | some w =>
        cases wrapped <;> cases pendingPreKey trN stateIdx <;>
          simp [projVisEntry, projVisLayout]
  | messageEncryptAbort me stateIdx =>
    dsimp only [projStep] at hrnd ⊢; rw [hrnd]; exact hencDraws _ hrs_id
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    dsimp only [projStep] at hrnd hrecPt ⊢
    simp only [decVis, List.map_append]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hDec me stateIdx msgIdx pqIdx spqrMsgIdx rfl)
    rw [hm, hr.net_proj msgIdx m hm, hrnd, hrecPt, traceRel_sessionBaseKeys hM hr hd stateIdx]
    congr 1
    · congr 1
      · cases wrapped <;> simp [projVisEntry, projVisLayout]
      · symm; rw [List.map_map]; apply List.map_congr_left
        intro r hr_m; simp [rngEntry, projVisEntry, projVisLayout, hrs_id r hr_m]
    · cases receivedPlaintext trN ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN) <;>
        simp [projVisEntry, projVisLayout]
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    dsimp only [projStep] at hrnd hrecPt ⊢
    simp only [decVis, List.map_append]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hDecSk me stateIdx msgIdx skIdx pqIdx spqrMsgIdx rfl)
    rw [hm, hr.net_proj msgIdx m hm, hrnd, hrecPt, traceRel_sessionBaseKeys hM hr hd stateIdx]
    congr 1
    · congr 1
      · cases wrapped <;> simp [projVisEntry, projVisLayout]
      · symm; rw [List.map_map]; apply List.map_congr_left
        intro r hr_m; simp [rngEntry, projVisEntry, projVisLayout, hrs_id r hr_m]
    · cases receivedPlaintext trN ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN) <;>
        simp [projVisEntry, projVisLayout]
  | network _ => rfl
  | exposeKey _ _ _ => rfl
  | exposeSpqr _ _ => rfl
  | exposeSkipped _ => rfl
  | registerIdentity _ => rfl
  | registerCorruptIdentity _ _ => rfl
  | genSignedPrekey _ _ => rfl
  | genPQPrekey _ _ => rfl
  | genOneTimePrekey _ => rfl
  | compromiseIK _ _ => rfl
  | compromiseSPK _ _ => rfl
  | compromisePQSPK _ _ => rfl
  | compromiseOPK _ _ => rfl
  | breakDH => rfl
  | breakKEM => rfl
  | invertDH _ => rfl
  | invertKEM _ => rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim

