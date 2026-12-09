/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkKDefs
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.Faithful -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkPairUniq
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.SkippedPkLineage
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.Leaves.IC14_Stage1Trials
import Symbolic.Proofs.Swarm.CREF.Stage1Trials -- shake: keep
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Residual Freshness, Cross-Seed Exclusion, and Same-Origin Helpers

Proves `prom_fresh_of_matchedPrefix`, `prom_crossSeedExcl`, `prom_seedShapeEqRes_of_modelRun`, and
the `pdtr_NoDoneEv` preservation lemmas used by `PromDecTieResidPure`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo kdfCk computeMac)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

theorem pdtr_prom_resid_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) := by
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have h := hB.run
  rw [← List.append_assoc] at h
  exact modelRun_prefix_of_reachable h hreach

theorem prom_fresh_of_matchedPrefix (interpretation : ExternInterpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ : List Move} {acc : List MachineEvent} (hmp₀ : MatchedPrefix interpretation r S who g ms₀ acc) :
    TR.TRRecvFreshAll r ms₀ :=
  trRecvFreshAll_of_matchedPrefix interpretation hmp₀

/-- Proves `A2bCrossSeedExcl` via `MacTagForgeryOrCollision`. -/
theorem prom_crossSeedExcl (interpretation : ExternInterpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {acc : List MachineEvent} :
    TR.RecvDecStep.A2bCrossSeedExcl interpretation r S g ms acc := by
  intro t ⟨msg, hparse, hver, seed, hseed_mem, salt, st₀, hst₀_av, hfind₀, hmac_eq,
    st, hst_av, c, hc, seed', c', hγrk, hcons, hγ, k, hk, hmacγ⟩
  unfold TR.RecvDecStep.skippedSeedsFor at hseed_mem
  obtain ⟨idx, _hidx_range, hidx_ev⟩ := List.mem_filterMap.mp hseed_mem
  cases hget : (runTraceMoves r ms).getEventAt DY.Libsignal.TripleRatchet.TREvent idx with
  | none => simp [hget] at hidx_ev
  | some ev =>
    rw [hget] at hidx_ev
    cases ev with
    | SkippedKeyStored s pk n seed₀ rIdx src =>
      dsimp only at hidx_ev
      split at hidx_ev
      · next hcond =>
        injection hidx_ev with hseed_eq; subst hseed_eq
        rcases hcond with ⟨rfl, rfl⟩
        have hev : (runTraceMoves r ms).EventLoggedAt
            (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s msg.ratchetKey msg.counter seed₀ rIdx src) idx := by
          rwa [DY.Trace.EventLoggedAt_eq_getEventAt]
        have hctx := Symbolic.Swarm.CREF.Stage1Trials.whisperTrials_mem_of_byteChain_some hver hst_av hc hγrk hcons
        have hctx₀ := Symbolic.Swarm.CREF.Stage1Trials.whisperTrials_mem_of_skippedKeyStored
          (interpretation := interpretation) (S := S) (g := g) hver hst₀_av hfind₀ hev rfl
        exact Symbolic.Swarm.CREF.Stage1Trials.RecvCollision.of_ownSaltMacCollision hparse
          (Symbolic.Swarm.CREF.Stage1Trials.MacTagForgeryOrCollision.of_crossSeedTerm_exact
            hctx rfl hk hmacγ hctx₀ rfl hγ hmac_eq)
      · cases hidx_ev
    | _ => cases hidx_ev

/-- Proves `A2bSeedShapeEqRes` on any `ModelRun` via `a2b_sameOrigin_seed_eq_core`. -/
theorem prom_seedShapeEqRes_of_modelRun (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (hrun : ModelRun r₀ ms) :
    TR.RecvDecStep.A2bSeedShapeEqRes interpretation r₀ S g ms acc := by
  intro p stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body
    hst _hcur _hc hfind _hrep _hparse _hver _hnc hsk _hmac_eq hcons _hγ hsh
  have hreach : TR.G1.ReachableTrace (runTraceMoves r₀ ms) := hrun.2.2.1.1
  obtain ⟨p₀, _, _, st₀, c₀, _, _, _, _, _, _, hc₀_rk, _hc₀_rIdx, hc₀_seed, _, _, hst₀, _hsinfo₀, hdisj⟩ :=
    TR.RecvDecStep.skippedPkLineage_of_reachable hreach skIdx (st.sessionInfo p) msg.ratchetKey
      msg.counter seed_s rIdx_s srcIdx hsk
  have hc₀_origin : c₀ ∈ st₀.recv ∨ c₀ = TR.G1.freshRecvChain st₀ msg.ratchetKey ∨ (rIdx_s = 2 ∧ c₀.index = 0) :=
    hdisj.imp id (Or.imp id fun ⟨_, _, hr, hi⟩ => ⟨hr, hi⟩)
  exact (TR.RecvDecStep.a2b_sameOrigin_seed_eq_core interpretation S g hreach
    (TR.G1.Spine.recvLinkStored_of_reachable hreach)
    (fun h₁ h₂ hd => (TR.G1.trStateStoredAt_rk_eq_of_dhs_eq hreach h₁ h₂ hd).1)
    hst hfind hcons hsk hsh hst₀ hc₀_rk hc₀_seed hc₀_origin).1

section DoneOpkEkAkProof

open DY.Libsignal.PQXDH (PQXDHEvent pqxdhIkm registerIdentity registerCorruptIdentity
  genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK
  compromiseOPK breakDH breakKEM invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TREvent KeyComponent KeyDir dhRatchetStep ensureReceiverChain
  logMessageKeyAndStore logSkippedKeys verifyMacAndDecrypt messageEncrypt messageEncryptAbort
  messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped guardTrace)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Swarm.COMPOSED.CompPresPQXDH

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

@[expose] def pdtr_DoneOpkEkAk (tr : ExecTrace) : Prop :=
  (∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ o, opk = some o → o.AttackerKnows tr) ∧
  (∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ek.AttackerKnows tr)

set_option quotPrecheck false in
local notation "isDoneEv_pdtrpa758" => (fun (ev : PQXDHEvent) => match ev with
  | .AliceDone .. => true
  | .BobDone .. => true
  | _ => false)

@[expose] def pdtr_NoDoneEv {α : Type} (f : Traceful α) : Prop :=
  ∀ tr ev idx, isDoneEv_pdtrpa758 ev = true → ((f.run tr).2.val).EventLoggedAt ev idx → tr.EventLoggedAt ev idx

theorem pdtr_NoDoneEv.pure {α : Type} (x : α) : pdtr_NoDoneEv (Pure.pure x) := by
  intro tr ev idx _ h; rw [DY.Traceful.run_pure] at h; exact h

theorem pdtr_NoDoneEv.failure {α : Type} : pdtr_NoDoneEv (Alternative.failure : Traceful α) := by
  intro tr ev idx _ h; rw [DY.Traceful.run_failure] at h; exact h

theorem pdtr_run_bind_snd_nde {α β : Type} (f : Traceful α) (g : α → Traceful β) (tr : ExecTrace) :
    ((f >>= g).run tr).2.val =
      match (f.run tr).1 with
      | none => (f.run tr).2.val
      | some a => ((g a).run (f.run tr).2.val).2.val := by
  rw [Traceful.run_bind]
  rcases f.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (g a).run tr1.val with ⟨_, _⟩; rfl

theorem pdtr_NoDoneEv.bind {α β : Type} {f : Traceful α} {g : α → Traceful β}
    (hf : pdtr_NoDoneEv f) (hg : ∀ x, pdtr_NoDoneEv (g x)) : pdtr_NoDoneEv (f >>= g) := by
  intro tr ev idx hd h
  rw [pdtr_run_bind_snd_nde] at h
  rcases hrun : (f.run tr).1 with _ | x
  · rw [hrun] at h
    exact hf tr ev idx hd h
  · rw [hrun] at h
    exact hf tr ev idx hd (hg x _ ev idx hd h)

theorem pdtr_NoDoneEv.guardP (p : Prop) [Decidable p] : pdtr_NoDoneEv (_root_.guard p) := by
  unfold _root_.guard; split
  · exact pdtr_NoDoneEv.pure _
  · exact pdtr_NoDoneEv.failure

end DoneOpkEkAkProof

end Symbolic.Swarm.CREF.CliPure
