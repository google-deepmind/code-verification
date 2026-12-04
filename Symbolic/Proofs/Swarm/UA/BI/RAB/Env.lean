/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.Steps
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.UA.BI.InvertDH
import Symbolic.Proofs.Swarm.UA.BI.InvertKEM
import Symbolic.Proofs.Swarm.UA.BI.RAB.Base
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.BI.G.PendingPreKey
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs

/-!
# Break and Invert Environment Steps

Proves `uab_env : UAEnvSpecB`, showing that a guarded break or invert environment event preserves
the trace invariant `UAInvB`. A break or invert event flattens to the empty retired event list,
preserves `AliceRecordPendingInSession`, and extends any clean explanation by decrypt-free steps.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.RAB.Env

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open CryptoVerification.E2E (PEParams)
open Symbolic.Swarm.CREF (compSemOf)
open Symbolic.Swarm.CREF.Cli (interpOfParams pubBytes_interpOfParams
  externContractsHoldCli_interpOfParams)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli)
open Symbolic.Proofs.Swarm.UA.Defs (AliceRecordPendingInSession flatEvent flatEvents)
open Symbolic.Proofs.Swarm.UA.Base (flatEvents_append)
open Symbolic.Proofs.Swarm.UA.BI.G.PendingPreKey (aliceRecordPendingInSession_of_explains_append)
open Symbolic.Proofs.Swarm.UA.BI.Step (preCond_breakDH preCond_breakKEM explains_snoc_env_silent)
open Symbolic.Proofs.Swarm.UA.BI.InvertDH (explains_snoc_invertDH_step)
open Symbolic.Proofs.Swarm.UA.BI.InvertKEM (explains_snoc_invertKEM_step)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UAInvB UAEnvSpecB)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Base (collisionAtCli_append readCollisionCli_append)

theorem flatEvent_env_of_isBreakInvert {e : EnvEvent} (hbi : e.IsBreakInvert) :
    flatEvent (.env e) = [] := by
  cases e with
  | leak _ _ => exact (hbi : False).elim
  | registerCorrupt _ _ => exact (hbi : False).elim
  | _ => rfl

theorem invertsGuarded_interpOfParams {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {evs : List CliEvent} (h : InvertsGuarded interp r evs) :
    InvertsGuarded (interpOfParams interp P) r evs := by
  intro pre post e heq
  have h' := h pre post e heq
  cases e with
  | invertDH pk sk =>
    obtain ⟨h1, h2, h3⟩ := h'
    exact ⟨h1, h2, by rw [pubBytes_interpOfParams]; exact h3⟩
  | invertKEM pk sk => exact h'
  | _ => trivial

theorem aliceRecordPendingInSession_env {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {t_clean : CliTurn} {evs : List CliEvent} {e : EnvEvent} (hr : ProtocolSetupWF r)
    (hap : ∀ g ss vis, Explains interp' r S g ss vis evs → ¬ ReadCollisionCli interp' r S g ss evs →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r) (activeBundleIds evs)) :
    ∀ g ss vis, Explains interp' r S g ss vis (evs ++ [.env e]) →
      ¬ ReadCollisionCli interp' r S g ss (evs ++ [.env e]) →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r) (activeBundleIds (evs ++ [.env e])) := by
  intro g ss vis hex hnrc
  exact aliceRecordPendingInSession_of_explains_append hr hex hnrc
    (fun _ hmem => by simp at hmem) rfl (fun ss₁ vis₁ => hap g ss₁ vis₁)

/-- Extends an explanation across a guarded break or invert event using decrypt-free steps. -/
theorem explains_snoc_breakInvert_step {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEvent} {e : EnvEvent}
    (hext : ExternContractsHoldCli interp) (hr : ProtocolSetupWF r) (hbi : e.IsBreakInvert)
    (h : Explains interp r S g ss vis evs) (hg : InvertsGuarded interp r (evs ++ [.env e])) :
    ∃ (ext : List Step) (v : List VisEntry), (∀ x ∈ ext, x.decryptMsgIdx? = none) ∧
      Explains interp r S g (ss ++ ext) (vis ++ v) (evs ++ [.env e]) := by
  cases e with
  | leak _ _ => exact (hbi : False).elim
  | registerCorrupt _ _ => exact (hbi : False).elim
  | breakDH =>
    refine ⟨[.breakDH], [], fun x hx => by rw [List.mem_singleton.mp hx]; rfl, ?_⟩
    rw [List.append_nil]
    exact explains_snoc_env_silent h (preCond_breakDH _) trivial rfl ⟨rfl, rfl⟩
  | breakKEM =>
    refine ⟨[.breakKEM], [], fun x hx => by rw [List.mem_singleton.mp hx]; rfl, ?_⟩
    rw [List.append_nil]
    exact explains_snoc_env_silent h (preCond_breakKEM _) trivial rfl ⟨rfl, rfl⟩
  | invertDH pk sk => exact explains_snoc_invertDH_step hext hr h hg
  | invertKEM pk sk => exact explains_snoc_invertKEM_step hext hr h hg

private def exit0RunCount : List CliEvent → Nat
  | [] => 0
  | .run ev :: tl => (match ev.exit with | some (0, _) => 1 | _ => 0) + exit0RunCount tl
  | .env _ :: tl => exit0RunCount tl

private theorem exit0RunCount_append_env (evs : List CliEvent) (e : EnvEvent) :
    exit0RunCount (evs ++ [.env e]) = exit0RunCount evs := by
  induction evs with
  | nil => rfl
  | cons x tl ih =>
    cases x <;> simp [exit0RunCount, ih]

private theorem filter_cls_party_invisible :
    ∀ {ss : List Step}, (∀ x ∈ ss, x.cls = .invisible) → ss.filter (·.cls == .party) = []
  | [], _ => rfl
  | s :: ss, h => by
    have hs : (s.cls == .party) = false := by rw [h s List.mem_cons_self]; rfl
    rw [List.filter_cons_of_neg (by simp [hs])]
    exact filter_cls_party_invisible fun x hx => h x (List.mem_cons_of_mem s hx)

private theorem matchesEventsAt_party_length {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option _root_.DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hme : _root_.DY.Libsignal.Composed.Refinement.MatchesEventsAt interp r S g initIds tr ss evs vis) :
    (ss.filter (·.cls == .party)).length = exit0RunCount evs := by
  induction hme with
  | nil hinv => simp [filter_cls_party_invisible hinv, exit0RunCount]
  | @run0 _ _ pre _ ev _ _ hpre hrej _ ih =>
    have hex0 : (match ev.exit with | some (0, _) => 1 | _ => 0) = 0 := by
      rcases hex : ev.exit with _ | ⟨code, out⟩
      · rfl
      · rcases Nat.eq_zero_or_pos code with rfl | hpos
        · exact absurd hex (hrej out)
        · simp [Nat.ne_of_gt hpos]
    rw [List.filter_append, filter_cls_party_invisible hpre, List.nil_append, ih]
    simp [exit0RunCount, hex0]
  | @run1 _ _ pre s _ ev _ _ _ hpre hrm _ ih =>
    have hs : (s.cls == .party) = true := by simp [hrm.1]
    obtain ⟨out, hexit⟩ := hrm.2.2.2.2.2.1
    rw [List.filter_append, filter_cls_party_invisible hpre, List.nil_append, List.filter_cons]
    simp only [hs, ↓reduceIte, List.length_cons, ih, exit0RunCount, hexit]
    omega
  | @env _ _ pre s _ ev _ _ _ hpre hem _ ih =>
    have hs : (s.cls == .party) = false := by
      cases ev with
      | leak _ _ => simp [hem.1]
      | breakDH | breakKEM => rcases hem with ⟨rfl, _⟩; rfl
      | invertDH _ _ | invertKEM _ _ => rcases hem with ⟨_, rfl, _⟩; rfl
      | registerCorrupt _ _ => cases hem
    rw [List.filter_append, filter_cls_party_invisible hpre, List.nil_append, List.filter_cons]
    simp only [hs, Bool.false_eq_true, ↓reduceIte, ih, exit0RunCount]

theorem not_readCollisionCli_append_env {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss ext : List Step} {vis vis' : List VisEntry} {evs : List CliEvent} {e : EnvEvent}
    (hnrc : ¬ ReadCollisionCli interp r S g ss evs)
    (hme₀ : _root_.DY.Libsignal.Composed.Refinement.MatchesEvents interp r S g (setupTrace r) ss evs vis)
    (hme : _root_.DY.Libsignal.Composed.Refinement.MatchesEvents interp r S g (setupTrace r) (ss ++ ext) (evs ++ [.env e]) vis') :
    ¬ ReadCollisionCli interp r S g (ss ++ ext) (evs ++ [.env e]) := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out,
    hevs, hss, hcmd, hexit, hm₁, hcol⟩
  have hm_party : m.cls = .party :=
    Symbolic.Proofs.Swarm.UA.Base.stepReadsCollisionOn_cls_party hcol
  have hm_ext : m ∉ ext := by
    intro hm
    have hc1 := matchesEventsAt_party_length hme₀
    have hc2 := matchesEventsAt_party_length hme
    rw [List.filter_append, List.length_append, exit0RunCount_append_env, ← hc1] at hc2
    have hnil : ext.filter (·.cls == .party) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hmem : m ∈ ext.filter (·.cls == .party) := List.mem_filter.mpr ⟨hm, by simp [hm_party]⟩
    rw [hnil] at hmem
    cases hmem
  obtain ⟨evs₂', hevs'⟩ : ∃ evs₂', evs = evs₁ ++ .run ev :: evs₂' := by
    rcases List.append_eq_append_iff.mp hevs with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    ·
      rcases a' with _ | ⟨a, as⟩
      · simp only [List.nil_append] at h2
        injection h2 with h2a
        cases h2a
      · simp only [List.cons_append] at h2
        injection h2 with _ h2b
        have := congrArg List.length h2b
        simp at this
    · rcases c' with _ | ⟨c, cs⟩
      · simp only [List.nil_append, List.append_nil] at h1 h2
        injection h2 with h2a
        cases h2a
      · simp only [List.cons_append] at h2
        injection h2 with hc hcs
        subst hc
        exact ⟨cs, by rw [h1]⟩
  obtain ⟨ss₂', hss'⟩ : ∃ ss₂', ss = ss₁ ++ m :: ss₂' := by
    rcases List.append_eq_append_iff.mp hss with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact absurd (by rw [h2]; simp) hm_ext
    · rcases c' with _ | ⟨c, cs⟩
      · simp only [List.nil_append] at h2
        exact absurd (by rw [← h2]; simp) hm_ext
      · simp only [List.cons_append] at h2
        injection h2 with hc hcs
        subst hc
        exact ⟨cs, by rw [h1]⟩
  exact hnrc ⟨evs₁, ev, evs₂', ss₁, ss₂', m, vis₁, out,
    hevs', hss', hcmd, hexit, hm₁, hcol⟩

/-- A guarded break or invert environment event preserves `UAInvB`. -/
theorem uab_env : UAEnvSpecB := by
  intro interp P r hext _hagree hr t t_clean accepted evs e who ok _hsim hbi hg _hfits hinv
  rcases hinv with hcol | ⟨hlive, hap, g₀, ss₀, vis₀, hex₀, hnrc₀⟩
  · exact Or.inl (collisionAtCli_append _ hcol)
  · refine Or.inr ⟨?_, aliceRecordPendingInSession_env hr hap, ?_⟩
    · rw [flatEvents_append]
      simpa only [flatEvents, List.flatMap_cons, List.flatMap_nil, flatEvent_env_of_isBreakInvert hbi,
        List.append_nil] using hlive
    · obtain ⟨ext, v, _, hex⟩ :=
        explains_snoc_breakInvert_step (externContractsHoldCli_interpOfParams P hext) hr hbi hex₀
          (invertsGuarded_interpOfParams hg)
      exact ⟨g₀, ss₀ ++ ext, vis₀ ++ v, hex,
        not_readCollisionCli_append_env hnrc₀ hex₀.2.2.2 hex.2.2.2⟩

end Symbolic.Proofs.Swarm.UA.BI.RAB.Env
