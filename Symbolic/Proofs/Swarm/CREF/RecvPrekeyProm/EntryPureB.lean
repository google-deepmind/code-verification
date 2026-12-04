/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.VersionPure -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.EquationalTheory.KdfExtract
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.IkShapeSrcPure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.By2HypsPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.EntryPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HistOpkPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.NoRatchetPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.RatchetDHPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromXplAssemblyPure
import Symbolic.Proofs.Swarm.CREF.TR.G1.SkippedPkLineage
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.By2Pure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.Leaves.IC14_Stage1Trials
import Symbolic.Proofs.SpecLemmas.Model.PQXDH.StateMachine
import Symbolic.Proofs.Swarm.CREF.Stage1Trials
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTiePure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyBPureA

/-!
# `PromExplainOK`, `PromRcvDecTieAt`, and Skipped/Chain Seed Aliasing Exclusion

Assembles `prom_explainOK_of_noDraw_and_ver`, reduces `PromNewRecByOK₂` to pointwise
`PromRcvDecTieAt`, and proves `prom_a2b_hrkAlias` ruling out seed aliasing between a stored skipped
key and a receiver-chain message key without `RecvCollision`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain consumeMessageKey chainKeyAt
  kdfCk kdfRk computeMac createChain x25519LowOrder)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding kdfRk createChain x25519LowOrder
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR.G1
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3

/-- Discharges `PromExplainOK` from `PromNoDrawOK` and `PromVersionOK`. -/
theorem prom_explainOK_of_noDraw_and_ver
    (interpretation : ExternInterpretation) {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation)
    (hwf : ProtocolSetupWF r)
    (hSeq : S = compSemOf interpretation r)
    (hND : PromNoDrawOK interpretation r S who ok)
    (hVer : PromVersionOK interpretation r S who ok) :
    PromExplainOK interpretation r S who ok :=
  prom_explainOK_of_rawKnBranches hND
    (promRawCtxSupply_proved interpretation hext hwf)
    (prom_rawKnBranch_skipped interpretation hext hwf hSeq hVer)
    (prom_rawKnBranch_noRatchet interpretation hext hwf hSeq hVer)
    (prom_rawKnBranch_ratchetDH interpretation hext hwf (ikShape_of_extern hext r) hSeq hVer)

/-! ## `PromNewRecByOK₂` reduction and `A2bSeedRkAliasRes` -/

/-- Pointwise post-decrypt `PureTRRecordStateInv` and `TRNsBound` obligation on `blk` with `CleanBy`
hypotheses threaded in scope. -/
abbrev PromRcvDecTieAt
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool)
    (p : Participant) (rec newSt : HwBytes) (sent : List HwBytes)
    (acc blk : List MachineEvent) (body : HwBytes) : Prop :=
  ∀ g ms₀ pre m post,
    CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk) →
    CleanBy interpretation r S who ok g ms₀ acc →
    XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk →
    MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre →
    DecryptBy p m →
    MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post →
    CHistBy interpretation r S g ms₀ →
    (∀ t, rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t →
      ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t) →
    RcvCurrentRead interpretation r S g (ms₀ ++ pre) body m →
    PureCRecRel interpretation r S g (ms₀ ++ pre) p rec →
    TR.TRNsBound r (ms₀ ++ pre) sent →
    TR.PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre ++ [m])
        (fun q => if q = p then some newSt else none) ∧
      TR.TRNsBound r (ms₀ ++ pre ++ [m]) sent

theorem prom_newRecBy₂_of_tieAt
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
    {rec b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {sess sess' : Session (List (BitVec 8))}
    {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (htieAt : PromRcvDecTieAt interpretation r S who ok r.bob rec sm.state e'.sent acc
      (promAccBlk b mid pt) pf.message) :
    PromNewRecBy₂ interpretation r S who ok r.bob rec sm.state e'.sent acc
      (promAccBlk b mid pt) := by
  intro g ms₀ δ hc hB h1 hch₀ hrr₀ hns₀
  obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
  have hc₀ : CleanBy interpretation r S who ok g ms₀ acc :=
    clean_prefix (matchedPrefix_length_eq hB.pre) hc
  have hne_st := (prom_sm_recordBytes hC.out).2
  have hcur := prom_currentRead_of_not_dirtyAt₂ interpretation hC.out.hpf hc hB hpre hpost hC.hmid
  have hq := a2b_quietPre hpre
  obtain ⟨hrsi, hns'⟩ := htieAt g ms₀ pre m post hc hc₀ hB hpre
    (hstep.2.2 (prom_accBlk_has_accept b mid pt)) hpost hch₀
    (fun _t ht => prom_not_recvCollision_of_not_dirtyAt₂ interpretation hC.out.hpf hc hB hpre hC.hmid ht)
    hcur (Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet.quiet_pureCRecRel hq hrr₀) (Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet.quiet_trNsBound hq hns₀)
  have hq' := a2b_quietPost hpost
  exact ⟨hne_st, Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet.quiet_pureCRecRel hq' (Or.inl hrsi), Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet.quiet_trNsBound hq' hns'⟩

/-- Lifts per-call `PromRcvDecTieAt` to `PromNewRecByOK₂`. -/
theorem prom_newRecByOK₂_of_tieAt
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    (htieAt :
      ∀ (j : Nat) (e' : PromTurn) (mid acc : List MachineEvent)
        (rec b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
        (sess sess' : Session (List (BitVec 8)))
        (coins : BitVec 256) (expected : Option (List (BitVec 8))) (pt : List (BitVec 8)),
        PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
          sess sess' coins expected pt →
        ¬ CollisionAt interpretation r S who ok (acc ++ promAccBlk b mid pt) →
        ¬ CollisionAtBy interpretation r S who ok (acc ++ promAccBlk b mid pt) →
        PromRcvDecTieAt interpretation r S who ok r.bob rec sm.state e'.sent acc
          (promAccBlk b mid pt) pf.message) :
    PromNewRecByOK₂ interpretation r S who ok := by
  intro j e' mid acc rec b sm pf sess sess' coins expected pt hC hcol
  exact prom_newRecBy₂_of_tieAt hC
    (htieAt j e' mid acc rec b sm pf sess sess' coins expected pt hC hcol hcol)

section RkAliasSupply

open DY.Libsignal.TripleRatchet (KeyDir)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open Symbolic.Swarm.COMPOSED.CompTrace

local notation "Preserves" => Symbolic.Swarm.COMPOSED.CompTrace.Preserves

private theorem prom_a2b_trRecvFreshAll_of_quietExt {r₀ : ProtocolSetup} {ms ms' : List Move}
    (hq : Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet.QuietExt (runTraceMoves r₀ ms) (runTraceMoves r₀ ms'))
    (h : TR.TRRecvFreshAll r₀ ms) : TR.TRRecvFreshAll r₀ ms' :=
  _root_.Symbolic.Swarm.CREF.CliPure.prom_trRecvFreshAll_of_quietExt hq h

private theorem prom_a2b_roleSnapshots_of_quietPre {r₀ : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms₀)) :
    RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)) := by
  rw [TR.runTrace_append]
  exact roleSnapshots_of_movesFrom_invisibleNoEffect hpre hrole

private theorem prom_a2b_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) := by
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable Composed.reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have h := hB.run
  rw [← List.append_assoc] at h
  exact modelRun_prefix_of_reachable h hreach

private theorem prom_a2b_rkAlias_rIdx_ne
    {r : ProtocolSetup} {ms : List Move}
    {q : Participant} {skIdx rIdx_s srcIdx : Nat}
    {st : TRState} {c : RecvChain} {msg : TRSignalMsg} {seed_s : DY.Bytes}
    (hskRel : TR.TRSkippedRIdxChainRel (runTraceMoves r ms) q st)
    (hc : c ∈ st.recv)
    (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hsk : ((runTraceMoves r ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩) :
    rIdx_s ≠ c.rIdx :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_rkAlias_rIdx_ne hskRel hc hfind hsk

private theorem prom_a2b_rkAlias_false_of_shape_eq
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {q : Participant} {stateIdx skIdx rIdx_s srcIdx : Nat}
    {st : TRState} {c c' : RecvChain} {msg : TRSignalMsg} {seed_s seed_c : DY.Bytes}
    (hreach : ReachableTrace (runTraceMoves r ms))
    (hskRel : TR.TRSkippedRIdxChainRel (runTraceMoves r ms) q st)
    (hst : ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run (runTraceMoves r ms)).1 = some st)
    (hc : c ∈ st.recv)
    (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hsk : ((runTraceMoves r ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hshape : (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape) :
    False := by
  have hInv := Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach
  have hst_at : Symbolic.Swarm.COMPOSED.CompTrace.TRStateStoredAt q st stateIdx (runTraceMoves r ms) :=
    getLocalState_some_iff_trStateStoredAt.mp hst
  obtain ⟨_, _, _, ⟨doneIdx_c, ikm_c, dh₁_c, hs_c, _, _, hrecv_c⟩, _⟩ :=
    hInv.stateOK q st stateIdx hst_at
  have hc_sched := hrecv_c c hc
  have hc_pos : 1 ≤ c.rIdx := hc_sched.1
  obtain ⟨_, _, _, _, _, ck₀_c, hroot_c, _hck_c, hseed_c, _⟩ :=
    Symbolic.Swarm.COMPOSED.CompRatchet.consumeMessageKey_compSchedule hc_sched hcons
  obtain ⟨hs_pos, _, doneIdx_s, ikm_s, dh₁_s, ck₀_s, hs_s, hroot_s, hseed_s⟩ :=
    hInv.eventOK (TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx)
      ⟨skIdx, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr hsk⟩
  obtain ⟨rfl, rfl⟩ := compSessionAt_same_sinfo_eq hs_c hs_s
  have hsh_ck₀ :
      (gamma' interpretation S g ck₀_c).shape = (gamma' interpretation S g ck₀_s).shape :=
    shape_chainKeyAt_inj' interpretation S g msg.counter.toNat
      (shape_kdfCk_snd_inj' interpretation S g (by rwa [← hseed_c, ← hseed_s]))
  have hm_eq : c.rIdx - 1 = rIdx_s - 1 :=
    compChainRootFrom1_depth_eq_of_shape_eq interpretation S g hroot_c hroot_s hsh_ck₀
  have hrIdx_eq : rIdx_s = c.rIdx := by omega
  exact prom_a2b_rkAlias_rIdx_ne hskRel hc hfind hsk hrIdx_eq

private theorem prom_a2b_owner_alice_or_bob
    {r : ProtocolSetup} {ms : List Move} {q : Participant} {stateIdx : Nat} {st : TRState}
    (hrole : RoleSnapshots r (runTraceMoves r ms))
    (hrun : ModelRun r ms)
    (hst : ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run (runTraceMoves r ms)).1 = some st) :
    q = r.alice ∨ q = r.bob :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_owner_alice_or_bob hrole hrun hst

theorem prom_a2b_hrkAlias
    {interpretation : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre : List Move) (m : Move) (post : List Move)
    (acc blk : List MachineEvent)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hch₀ : CHistBy interpretation r S g ms₀)
    (hfresh₀ : TR.TRRecvFreshAll r ms₀) :
    TR.RecvDecStep.A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc := by
  intro q stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body_in
    hst hcur hc hfind hrep hparse hver hnc hsk hmac_eq hγrk hcons hγ
  have hq := a2b_quietPre hpre
  have hrole : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)) :=
    prom_a2b_roleSnapshots_of_quietPre hpre hch₀.2
  have hfresh : TR.TRRecvFreshAll r (ms₀ ++ pre) :=
    prom_a2b_trRecvFreshAll_of_quietExt hq hfresh₀
  have hrun : ModelRun r (ms₀ ++ pre) := prom_a2b_modelRun_pre hB
  have hreach : ReachableTrace (runTraceMoves r (ms₀ ++ pre)) := hrun.2.2.1.1
  have hq_ab : q = r.alice ∨ q = r.bob := prom_a2b_owner_alice_or_bob hrole hrun hst
  obtain ⟨_hcf, hskRel⟩ := hfresh q stateIdx st hq_ab hst hcur
  by_cases hshape :
      (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape
  · exact False.elim (prom_a2b_rkAlias_false_of_shape_eq hreach hskRel hst hc hfind hcons hsk hshape)
  · have hst_avail : st ∈ availableStates r (runTraceMoves r (ms₀ ++ pre)) :=
      Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r (ms₀ ++ pre)
        (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
    obtain ⟨ks, ms_, hs_form⟩ := TR.RecvDecStep.a2b_skippedSeed_hmac hreach hsk
    obtain ⟨kc, mc, hc_form⟩ := TR.RecvDecStep.a2b_consume_seed_hmac hcons
    refine False.elim (hnc ?_)
    unfold RecvCollision
    simp only [hparse]
    refine Or.inl ?_
    unfold MemoCollisionOn
    dsimp only
    have ht_cat : t = DY.Concat.concat msg.wire msg.mac :=
      TR.G1.parseTrSignalMsg_eq_concat hparse
    have hs_t : (seed_s, (gamma' interpretation S g seed_s).shape, gamma interpretation S g seed_s) ∈
        (gamma' interpretation S g t).memo := by
      rw [ht_cat]
      refine TR.G1.memo_rhs_subset_memo_concat interpretation S g _ _ ?_
      rw [hmac_eq]
      exact TR.RecvDecStep.a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
        (TR.RecvDecStep.a2b_self_memo_of_hmac interpretation S g hs_form)
    have hc_rt : computeMac (trMsgKeys DY.Spqr.zeroKey seed_c).macKey st.peerIk st.myIk msg.wire ∈
        (whisperTrials interpretation r S g (runTraceMoves r (ms₀ ++ pre)) msg).flatMap
          (trialTerms (honestSalts r (ms₀ ++ pre)) msg) :=
      Symbolic.Swarm.CREF.Stage1Trials.computeMac_mem_whisperTrialTerms_of_byteChain
        hver hst_avail hc hγrk hcons (List.mem_cons_self ..)
    have hc_new : (seed_c, (gamma' interpretation S g seed_c).shape, gamma interpretation S g seed_c) ∈
        (t :: (whisperTrials interpretation r S g (runTraceMoves r (ms₀ ++ pre)) msg).flatMap
          (trialTerms (honestSalts r (ms₀ ++ pre)) msg)).flatMap
          (fun u => (gamma' interpretation S g u).memo) :=
      List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _ hc_rt,
        TR.RecvDecStep.a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
          (TR.RecvDecStep.a2b_self_memo_of_hmac interpretation S g hc_form)⟩
    have hs_npt : seed_s ∉ plaintextTerms (runVis r (ms₀ ++ pre)) := by
      have h := TR.G1.not_mem_ptAtoms_of_view_random_isNone r (ms₀ ++ pre) [] (fun _ h => absurd h List.not_mem_nil)
        seed_s (by
          subst hs_form
          dsimp only [hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
          rw [DY.BytesView.view?_pack_eq_none _ _]
          rfl)
      rwa [List.append_nil] at h
    have hc_npt : seed_c ∉ plaintextTerms (runVis r (ms₀ ++ pre)) := by
      have h := TR.G1.not_mem_ptAtoms_of_view_random_isNone r (ms₀ ++ pre) [] (fun _ h => absurd h List.not_mem_nil)
        seed_c (by
          subst hc_form
          dsimp only [hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
          rw [DY.BytesView.view?_pack_eq_none _ _]
          rfl)
      rwa [List.append_nil] at h
    refine ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., hs_t⟩, _, List.mem_append_right _ hc_new,
      fun h => hshape h.symm, Or.inl (by
        subst hs_form
        dsimp only [assumedInjective, hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
        rw [DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF)]
        simp), ?_, ?_, hγ.symm⟩
    · intro h; rw [List.append_nil] at h; exact absurd h hs_npt
    · intro h; rw [List.append_nil] at h; exact absurd h hc_npt

end RkAliasSupply

end Symbolic.Swarm.CREF.CliPure
