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
    (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
    (hSeq : S = compSemOf interpretation r) (hND : PromNoDrawOK interpretation r S who ok)
    (hVer : PromVersionOK interpretation r S who ok) :
    PromExplainOK interpretation r S who ok :=
  prom_explainOK_of_rawKnBranches hND (promRawCtxSupply_proved interpretation hext hwf)
    (prom_rawKnBranch_skipped interpretation hext hwf hSeq hVer)
    (prom_rawKnBranch_noRatchet interpretation hext hwf hSeq hVer)
    (prom_rawKnBranch_ratchetDH interpretation hext hwf (ikShape_of_extern hext r) hSeq hVer)

/-! ## `PromNewRecByOK₂` reduction and `A2bSeedRkAliasRes` -/

/-- Pointwise post-decrypt `PureTRRecordStateInv` and `TRNsBound` obligation on `blk` with `CleanBy`
hypotheses threaded in scope. -/
abbrev PromRcvDecTieAt (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (p : Participant) (rec newSt : HwBytes) (sent : List HwBytes)
    (acc blk : List MachineEvent) (body : HwBytes) : Prop :=
  ∀ g ms₀ pre m post, CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk) →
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
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf sess sess' coins expected pt)
    (htieAt : PromRcvDecTieAt interpretation r S who ok r.bob rec sm.state e'.sent acc
      (promAccBlk b mid pt) pf.message) :
    PromNewRecBy₂ interpretation r S who ok r.bob rec sm.state e'.sent acc (promAccBlk b mid pt) := by
  intro g ms₀ δ hc hB h1 hch₀ hrr₀ hns₀
  obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
  have hc₀ : CleanBy interpretation r S who ok g ms₀ acc := clean_prefix (matchedPrefix_length_eq hB.pre) hc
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
    {who : List Participant} {ok : Nat → Bool} (htieAt : ∀ (j : Nat) (e' : PromTurn) (mid acc : List MachineEvent)
        (rec b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
        (sess sess' : Session (List (BitVec 8)))
        (coins : BitVec 256) (expected : Option (List (BitVec 8))) (pt : List (BitVec 8)),
        PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf sess sess' coins expected pt →
        ¬ CollisionAt interpretation r S who ok (acc ++ promAccBlk b mid pt) →
        ¬ CollisionAtBy interpretation r S who ok (acc ++ promAccBlk b mid pt) →
        PromRcvDecTieAt interpretation r S who ok r.bob rec sm.state e'.sent acc (promAccBlk b mid pt) pf.message) :
    PromNewRecByOK₂ interpretation r S who ok := by
  intro j e' mid acc rec b sm pf sess sess' coins expected pt hC hcol
  exact prom_newRecBy₂_of_tieAt hC (htieAt j e' mid acc rec b sm pf sess sess' coins expected pt hC hcol hcol)

section RkAliasSupply

theorem prom_a2b_hrkAlias
    {interpretation : ExternInterpretation} (r : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre : List Move) (m : Move) (post : List Move) (acc blk : List MachineEvent)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) (hch₀ : CHistBy interpretation r S g ms₀)
    (hfresh₀ : TR.TRRecvFreshAll r ms₀) :
    TR.RecvDecStep.A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc := by
  intro q stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body_in
    hst hcur hc hfind hrep hparse hver hnc hsk hmac_eq hγrk hcons hγ
  have hrole := _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_roleSnapshots_of_quietPre hpre hch₀.2
  have hfresh := _root_.Symbolic.Swarm.CREF.CliPure.prom_trRecvFreshAll_of_quietExt (a2b_quietPre hpre) hfresh₀
  have hrun := _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_modelRun_pre hB
  have hreach : ReachableTrace (runTraceMoves r (ms₀ ++ pre)) := hrun.2.2.1.1
  have hq_ab := _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_owner_alice_or_bob hrole hrun hst
  obtain ⟨_hcf, hskRel⟩ := hfresh q stateIdx st hq_ab hst hcur
  by_cases hshape : (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape
  · exact False.elim (_root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_rkAlias_false_of_shape_eq
      hreach hskRel hst hc hfind hcons hsk hshape)
  · have hst_avail : st ∈ availableStates r (runTraceMoves r (ms₀ ++ pre)) :=
      Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r (ms₀ ++ pre)
        (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
    have hsk_mem : seed_s ∈ skippedSeedsFor (runTraceMoves r (ms₀ ++ pre)) msg := by
      unfold skippedSeedsFor; simp only [List.mem_filterMap]
      refine ⟨skIdx, List.mem_range.mpr ?_, ?_⟩
      · have := Trace.at?_eq_some_implies_length_le (EntryT := DY.ProtocolEvent.ExecEntryT TREvent) (runTraceMoves r (ms₀ ++ pre)) skIdx
        rw [hsk] at this; exact this
      · rw [DY.Trace.getEventAt_eq_1, hsk]; simp
    exact False.elim (hnc (_root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.a2b_rkAliasShapeNeExcl
      r S g (ms₀ ++ pre) acc t
      ⟨msg, hparse, hver, seed_s, hsk_mem, TR.RecvDecStep.a2b_skippedSeed_hmac hreach hsk,
        pqSalt, st, hst_avail, hmac_eq, c, hc, seed_c, c', hfind, hγrk, hcons, hγ, hshape⟩))

end RkAliasSupply

end Symbolic.Swarm.CREF.CliPure
