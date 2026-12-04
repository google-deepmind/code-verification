/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Mathlib.Tactic.Push
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.StateFaithful
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Current-Snapshot Preservation of `StateFaithful` and `StepsStateFaithful`

Proves `not_isCurrentSnapshot_of_stateLoad_true_ok`, `stateFaithful_snoc_of_isCurrentSnapshot`,
and `stepsStateFaithful_snoc_of_isCurrentSnapshot_gen`: appending a move or step whose loaded
session snapshot (if any) satisfies `isCurrentSnapshot` preserves `StateFaithful` /
`StepsStateFaithful`, because every successful state-storing action appends a child snapshot for
the same participant and initiator flag and therefore invalidates `isCurrentSnapshot` at the
parent index.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open DY
open TripleRatchet (TREvent TRState)
open Symbolic.Proofs.Swarm.SharedLowHelpers (TRStEntry StoresChildOf at?_le_some
  run_bind_some_decomp storesChildOf_bind_right storesChildOf_bind_left
  storesChildOf_logMessageKeyAndStore ensureReceiverChain_initiator_eq getLocalState_some_at?)

private theorem sf_runMoves_le (ms : List Move) (tr : ExecTrace) :
    tr ≤ (runMoves ms tr).1 := by
  induction ms generalizing tr with
  | nil => exact Trace.le_refl tr
  | cons m ms ih =>
    exact Trace.le_trans _ _ _ ((m.act.run tr).2.property) (ih (m.next tr))

private theorem sf_runMoves_append_fst (ms₁ ms₂ : List Move) (tr : ExecTrace) :
    (runMoves (ms₁ ++ ms₂) tr).1 = (runMoves ms₂ (runMoves ms₁ tr).1).1 := by
  induction ms₁ generalizing tr with
  | nil => rfl
  | cons m ms₁ ih => exact ih (m.next tr)

/-- Once `mi` loads snapshot `k` with `stateLoad? = some (p, k, true)` and succeeds on `tr₀`,
snapshot `k` is not current on any trace extending `mi.next tr₀`. -/
theorem not_isCurrentSnapshot_of_stateLoad_true_ok {mi : Move} {p : Participant}
    {k : Nat} {tr₀ tr₁ : ExecTrace}
    (hmi : mi.stateLoad? = some (p, k, true))
    (hok : (mi.act.run tr₀).1.isSome = true)
    (hle : mi.next tr₀ ≤ tr₁) :
    TripleRatchet.isCurrentSnapshot tr₁ k = false := by
  suffices h : ∃ (st₀ : TRState) (j : Nat) (st' : TRState),
      (tr₀.at? k : Option TRStEntry) = some ⟨⟨p, st₀⟩⟩ ∧
      tr₀.length ≤ j ∧ j < (mi.next tr₀).length ∧
      st'.initiator = st₀.initiator ∧
      ((mi.next tr₀).at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩ by
    obtain ⟨st₀, j, st', hat_k₀, hj_ge, hj_lt₀, hinit, hat_j₀⟩ := h
    have hk_lt₀ : k < tr₀.length := by
      have hk := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr₀ k
      rw [hat_k₀] at hk
      exact hk
    have hat_k₁ : (tr₁.at? k : Option TRStEntry) = some ⟨⟨p, st₀⟩⟩ :=
      at?_le_some (Trace.le_trans _ _ _ (mi.act.run tr₀).2.property hle) hat_k₀
    have hat_j₁ : (tr₁.at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩ :=
      at?_le_some hle hat_j₀
    have hj_lt₁ : j < tr₁.length :=
      Nat.lt_of_lt_of_le hj_lt₀ (Trace.length_le _ _ hle)
    sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
    rw [hat_k₁]
    dsimp only
    rw [Bool.eq_false_iff]
    intro hall
    have hmem : j ∈ List.range' (k + 1) (tr₁.length - (k + 1)) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hj_ok := List.all_eq_true.mp hall j hmem
    rw [hat_j₁] at hj_ok
    simp [hinit] at hj_ok
  cases mi with
  | encrypt me stateIdx coinsLen pqIdx wrap =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi
    rcases hmi with ⟨rfl, rfl, -⟩
    obtain ⟨_, henc, _, hval⟩ :=
      run_bind_some_decomp
        (TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) (fun _ => pure ()) tr₀ hok
    have henc_ok :
        ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr₀).1.isSome = true := by
      rw [henc]; rfl
    unfold TripleRatchet.messageEncrypt at henc_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ henc_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget
    rw [hget_val] at hrest_ok hrest_val
    have hsc_apply : ∀ {α : Type} {x : Traceful α} {tr : ExecTrace},
        (x.run tr).1.isSome = true → StoresChildOf me st₀.initiator x →
        ∃ j : Nat, tr.length ≤ j ∧ j < (x.run tr).2.val.length ∧
          ∃ st' : TRState, st'.initiator = st₀.initiator ∧
            ((x.run tr).2.val.at? j : Option TRStEntry) = some ⟨⟨me, st'⟩⟩ :=
      fun hok' h => h _ hok'
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := hsc_apply hrest_ok <|
      storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ =>
        storesChildOf_bind_left _
          (storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ rfl)
    have hpure_val :
        ((Move.act (.encrypt me stateIdx coinsLen pqIdx wrap)).run tr₀).2.val =
        ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr₀).2.val := by
      change ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx >>=
        fun _ => pure ()).run tr₀).2.val = _
      rw [hval, Traceful.run_pure]
    refine ⟨st₀, j, st', hat_k, hj1, ?_, hinit, ?_⟩
    · change j < ((Move.act (.encrypt me stateIdx coinsLen pqIdx wrap)).run tr₀).2.val.length
      rw [hpure_val]; unfold TripleRatchet.messageEncrypt; rw [hrest_val]; exact hj2
    · change (((Move.act (.encrypt me stateIdx coinsLen pqIdx wrap)).run tr₀).2.val.at? j :
        Option TRStEntry) = _
      rw [hpure_val]; unfold TripleRatchet.messageEncrypt; rw [hrest_val]; exact hat_j
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi
    rcases hmi with ⟨rfl, rfl, -⟩
    obtain ⟨_, hdec, _, hval⟩ :=
      run_bind_some_decomp
        (TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)
        (fun _ => pure ()) tr₀ hok
    have hdec_ok :
        ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).1.isSome = true := by
      rw [hdec]; rfl
    sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hdec_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ hdec_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget
    rw [hget_val] at hrest_ok hrest_val
    obtain ⟨msg, _, hrest2_ok, hrest2_val⟩ := run_bind_some_decomp _ _ tr₀ hrest_ok
    obtain ⟨⟨st₁, c, ratcheted⟩, hens, hrest3_ok, hrest3_val⟩ :=
      run_bind_some_decomp (TripleRatchet.ensureReceiverChain st₀ msg.ratchetKey) _ _ hrest2_ok
    have hinit₁ : st₁.initiator = st₀.initiator := ensureReceiverChain_initiator_eq hens
    have hsc_apply : ∀ {α : Type} {x : Traceful α} {tr : ExecTrace},
        (x.run tr).1.isSome = true → StoresChildOf me st₀.initiator x →
        ∃ j : Nat, tr.length ≤ j ∧ j < (x.run tr).2.val.length ∧
          ∃ st' : TRState, st'.initiator = st₀.initiator ∧
            ((x.run tr).2.val.at? j : Option TRStEntry) = some ⟨⟨me, st'⟩⟩ :=
      fun hok' h => h _ hok'
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := hsc_apply hrest3_ok (by
      dsimp only
      rcases TripleRatchet.consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
      · intro tr hfail; dsimp only at hfail; rw [Traceful.run_failure] at hfail; cases hfail
      · rcases DY.Spqr.spqrRecv st₁.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · intro tr hfail; dsimp only at hfail; rw [Traceful.run_failure] at hfail; cases hfail
        · refine
            storesChildOf_bind_right _ fun _ =>
            storesChildOf_bind_right _ fun _ =>
            storesChildOf_bind_right _ fun _ => ?_
          split
          · exact
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
                storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ hinit₁
          · exact
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
                storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ hinit₁)
    let tr₂ := ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.val
    let tr₃ := ((TripleRatchet.ensureReceiverChain st₀ msg.ratchetKey).run tr₂).2.val
    have hle02 : tr₀.length ≤ tr₂.length :=
      Trace.length_le _ _ ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.property
    have hle23 : tr₂.length ≤ tr₃.length :=
      Trace.length_le _ _ ((TripleRatchet.ensureReceiverChain st₀ msg.ratchetKey).run tr₂).2.property
    have hpure_val :
        ((Move.act (.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val =
        ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).2.val := by
      change ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx >>=
        fun _ => pure ()).run tr₀).2.val = _
      rw [hval, Traceful.run_pure]
    refine ⟨st₀, j, st', hat_k, Nat.le_trans hle02 (Nat.le_trans hle23 hj1), ?_, hinit, ?_⟩
    · change j < ((Move.act (.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val.length
      rw [hpure_val]; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      rw [hrest_val, hrest2_val, hrest3_val]; exact hj2
    · change (((Move.act (.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val.at? j :
        Option TRStEntry) = _
      rw [hpure_val]; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      rw [hrest_val, hrest2_val, hrest3_val]; exact hat_j
  | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi
    rcases hmi with ⟨rfl, rfl, -⟩
    obtain ⟨_, hdec, _, hval⟩ :=
      run_bind_some_decomp
        (TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)
        (fun _ => pure ()) tr₀ hok
    have hdec_ok :
        ((TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr₀).1.isSome = true := by
      rw [hdec]; rfl
    unfold TripleRatchet.messageDecryptSkipped at hdec_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ hdec_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget
    rw [hget_val] at hrest_ok hrest_val
    obtain ⟨msg, _, hrest2_ok, hrest2_val⟩ := run_bind_some_decomp _ _ tr₀ hrest_ok
    obtain ⟨e, _, hrest3_ok, hrest3_val⟩ := run_bind_some_decomp _ _ _ hrest2_ok
    have hsc_apply : ∀ {α : Type} {x : Traceful α} {tr : ExecTrace},
        (x.run tr).1.isSome = true → StoresChildOf me st₀.initiator x →
        ∃ j : Nat, tr.length ≤ j ∧ j < (x.run tr).2.val.length ∧
          ∃ st' : TRState, st'.initiator = st₀.initiator ∧
            ((x.run tr).2.val.at? j : Option TRStEntry) = some ⟨⟨me, st'⟩⟩ :=
      fun hok' h => h _ hok'
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := hsc_apply hrest3_ok (by
      rcases e.ev with _ | _ | _ | _ | _ | _ | ⟨s, pk, n, seed, rIdx, srcIdx⟩ | _ | _ | _ | _
      all_goals try (intro tr hfail; dsimp only at hfail; rw [Traceful.run_failure] at hfail; cases hfail)
      exact
        storesChildOf_bind_right _ fun _ =>
        storesChildOf_bind_right _ fun _ =>
        (by
          rcases DY.Spqr.spqrRecv st₀.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
          · intro tr hfail; dsimp only at hfail; rw [Traceful.run_failure] at hfail; cases hfail
          · exact
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ =>
                storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ rfl))
    let tr₂ := ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.val
    let tr₃ := ((DY.getEntry skIdx : Traceful (ProtocolEvent.ExecEntryT TREvent)).run tr₂).2.val
    have hle02 : tr₀.length ≤ tr₂.length :=
      Trace.length_le _ _ ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.property
    have hle23 : tr₂.length ≤ tr₃.length :=
      Trace.length_le _ _
        ((DY.getEntry skIdx : Traceful (ProtocolEvent.ExecEntryT TREvent)).run tr₂).2.property
    have hpure_val :
        ((Move.act (.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val =
        ((TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr₀).2.val := by
      change ((TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx >>=
        fun _ => pure ()).run tr₀).2.val = _
      rw [hval, Traceful.run_pure]
    refine ⟨st₀, j, st', hat_k, Nat.le_trans hle02 (Nat.le_trans hle23 hj1), ?_, hinit, ?_⟩
    · change j < ((Move.act (.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val.length
      rw [hpure_val]; unfold TripleRatchet.messageDecryptSkipped
      rw [hrest_val, hrest2_val, hrest3_val]; exact hj2
    · change (((Move.act (.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped)).run tr₀).2.val.at? j :
        Option TRStEntry) = _
      rw [hpure_val]; unfold TripleRatchet.messageDecryptSkipped
      rw [hrest_val, hrest2_val, hrest3_val]; exact hat_j
  | _ => simp [Move.stateLoad?] at hmi

/-- Appending any move `m` whose loaded snapshot (if any) satisfies
`isCurrentSnapshot (runTraceMoves r ms) k = true` preserves `StateFaithful r`. -/
theorem stateFaithful_snoc_of_isCurrentSnapshot {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hsf : StateFaithful r ms)
    (hcur : ∀ p k b, m.stateLoad? = some (p, k, b) →
      TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) k = true) :
    StateFaithful r (ms ++ [m]) := by
  refine stateFaithful_snoc hsf fun i mi p k b hi hmi hok hm => ?_
  have hij : i < ms.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsplit : ms = ms.take i ++ mi :: ms.drop (i + 1) := by
    have h1 := (List.take_append_drop i ms).symm
    obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hi
    have hdrop : ms.drop i = mi :: ms.drop (i + 1) := by
      rw [← hget]
      exact List.drop_eq_getElem_cons hij
    rw [hdrop] at h1
    exact h1
  have hle : mi.next (runTraceMoves r (ms.take i)) ≤ runTraceMoves r ms := by
    unfold runTraceMoves
    conv_rhs => rw [hsplit, ← List.cons_append, sf_runMoves_append_fst]
    exact sf_runMoves_le (ms.drop (i + 1)) (mi.next (runTraceMoves r (ms.take i)))
  have hfalse := not_isCurrentSnapshot_of_stateLoad_true_ok hmi hok hle
  rw [hcur p k b hm] at hfalse
  cases hfalse

private theorem stepIn_next_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability] (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability] (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem bind_pure_unit_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | _, _⟩
  · rfl
  · dsimp only; rw [Traceful.run_pure]

private theorem bind_pure_unit_isSome {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).1.isSome = (x.run tr).1.isSome := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | _, _⟩
  · rfl
  · dsimp only; rw [Traceful.run_pure]; rfl

private def loadMove : Step → Move
  | .messageEncrypt me si cl pq => .encrypt me si cl pq none
  | .messageDecrypt me si mi pq sp => .decrypt me si mi pq sp false
  | .messageDecryptSkipped me si mi sk pq sp => .decryptSkipped me si mi sk pq sp false
  | _ => .reject []

private theorem loadMove_spec {s : Step} {p : Participant} {k : Nat}
    (h : s.stateLoad? = some (p, k, true)) (tr : ExecTrace) :
    (loadMove s).stateLoad? = some (p, k, true) ∧ (loadMove s).next tr = s.next tr ∧
      ((loadMove s).act.run tr).1.isSome = s.ok tr := by
  cases s <;> simp only [Step.stateLoad?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
    Bool.false_eq_true, and_false, and_true] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [loadMove, Move.next, Move.act, Step.next, Step.toInput]
      symm; exact (stepIn_next_eq _ _ tr).trans (bind_pure_unit_snd _ tr).symm
    · dsimp only [loadMove, Move.act, Step.ok, Step.toInput]
      symm; exact (stepIn_ok_eq _ _ tr).trans (bind_pure_unit_isSome _ tr).symm

private theorem runSteps_append' : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append' a b (s.next tr)

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr =>
    Trace.le_trans tr (s.next tr) (runSteps ss (s.next tr))
      ((reachability.step s.toInput).2.run tr).2.property (runSteps_le ss (s.next tr))

/-- Appending a step `s` whose loaded snapshot is current on `runTrace r ss` preserves
`StepsStateFaithful` for any step prefix `ss`. -/
theorem stepsStateFaithful_snoc_of_isCurrentSnapshot_gen {r : ProtocolSetup} {ss : List Step} {s : Step}
    (hsf : DY.Libsignal.Composed.Refinement.StepsStateFaithful r ss)
    (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      TripleRatchet.isCurrentSnapshot (runTrace r ss) k = true) :
    DY.Libsignal.Composed.Refinement.StepsStateFaithful r (ss ++ [s]) := by
  intro i j si sj p k b hij hi hj hli hok hlj
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hli hok hlj
  · have hj' := hj
    have hjeq : j = ss.length := by
      have := (List.getElem?_eq_some_iff.mp hj').1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hj
    injection hj with hsj
    subst hsj
    have hilt : i < ss.length := hij
    rw [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    have hsplit : ss = ss.take i ++ si :: ss.drop (i + 1) := by
      have h1 := (List.take_append_drop i ss).symm
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hi
      have hdrop : ss.drop i = si :: ss.drop (i + 1) := by
        rw [← hget]
        exact List.drop_eq_getElem_cons hilt
      rw [hdrop] at h1
      exact h1
    obtain ⟨hml, hmn, hmo⟩ := loadMove_spec hli (runTrace r (ss.take i))
    have hle : (loadMove si).next (runTrace r (ss.take i)) ≤ runTrace r ss := by
      have htr : runTrace r ss =
          runSteps (ss.drop (i + 1)) (si.next (runTrace r (ss.take i))) := by
        conv_lhs => rw [hsplit]
        unfold runTrace
        rw [runSteps_append']
        rfl
      rw [hmn, htr]
      exact runSteps_le _ _
    have hfalse := not_isCurrentSnapshot_of_stateLoad_true_ok hml (by rw [hmo]; exact hok) hle
    rw [hcur p k b hlj] at hfalse
    cases hfalse

end Symbolic.Swarm.CREF
