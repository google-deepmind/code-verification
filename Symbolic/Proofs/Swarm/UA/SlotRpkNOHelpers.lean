/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import

/-!
# Helpers for Bob's Non-Promote Pre-Key `recv` Slot

Provides `recv` schedule/flattening lemmas, bridges between move-level and step-level pre-key
predicates, `¬ ReadCollisionCliClassical` preservation across non-decrypting step extensions,
and `AliceRecordPendingInSession` preservation across Bob's `recv` calls.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Traceful ExecTraceTypes)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed (ComposedEvent reachability)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup Ghost OpaqueSymbolSemantics Step VisEntry Move
  BundlePreKeyIds activeBundleIds
  ProtocolSetupWF ExplainsClassical MatchesEventsClassical MatchesEventsClassicalAt
  RunMatches RunRejected ModelRunWF StepsWF
  pendingPreKey runSteps runTrace setupTrace PreKeyFields PreKeyRep parsePreKeyWire
  KnownBaseKey KnownBaseKeyOn preKeyRepresentations preKeyRepresentationsOn
  RecvCollisionOn BobSessionStartCollidesOrImplicitRejects BobSessionStartCollidesOrImplicitRejectsOn MemoCollisionOn
  runTraceMoves runVis honestSalts honestSaltsOf prefixTerms plaintextTerms callStarts)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CliTurn CliCall DirectorySnapshot runEventOf
  cliEntryEvents cliExitEvents ReadCollisionCliClassical peerOf)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open _root_.DY.Libsignal.PQXDH (PQXDHEvent BobKeyHandles PreKeyMsgHandles)
open _root_.DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg isCurrentSnapshot)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.COMPOSED.CompTrace (NetEntry RndEntry NetE RndE TREntry PQXDHEntry CEntry
  TRStEntry at?_le_some at?_append_cases proj_inj_eq Preserves)
open Symbolic.Swarm.CREF (CBadSigmaFrame
  bks_lt_length_of_at? bks_getEventAt_of_le bks_lt_length_of_getEventAt
  bks_getLocalState_of_stored bks_stored_of_getLocalState isCurrentSnapshot_of_le_of_lt
  TR.setupTrace_reachable TR.FreshSigma.traceEntriesLt_of_reachable)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (UAMode MatchesEventsAtM MatchesEventsM ExplainsM
  ReadCollisionCliM matchesEventsAtM_rec envMatchesM_cls readCollisionCliM_iff)
open Symbolic.Proofs.Swarm.UA.Defs (AlicePendingKeysOn AliceRecordPendingInSession
  SchedFits callsOf flatEvents failedSend)
open Symbolic.Proofs.Swarm.UA.Base (callsOf_append callsOf_run_call schedFits_of_append
  flatEvents_append flatEvents_run_call failedSend_runEventOf callStarts_flatEvents_length
  ghostWF_of_append modelRunWF_of_append readCollisionCli_append runSteps_append runTrace_append)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le runSteps_reachable stepsWF_append_iff
  matchesEventsM_visStampsLt matchesEventsM_transfer recvCollisionOn_transfer)

cref_hide_foreign_instances

/-! ## Schedule and Pre-Key Predicate Bridges -/

/-- Schedule and event-flattening consequences for any `recv` call `c`. -/
theorem schedFits_recv_call {c : CliCall} {peer : Address} {code : Nat} {out : HwBytes}
    {evs_pre : List CliEvent} {who : List Participant} {ok : Nat → Bool}
    (hcmd : c.cmd = .recv peer)
    (hfit : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok) :
    SchedFits (callsOf evs_pre) who ok ∧
      who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
      ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) ∧
      flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))]) =
        flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) := by
  let ev := runEventOf c (some (code, out))
  have hfs : failedSend ev = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨⟨_, hsend⟩, _⟩ := (failedSend_runEventOf c code out).mp h
    rw [hcmd] at hsend
    cases hsend
  have hcalls_ev : callsOf [.run ev] = [(c.party, decide (code = 0))] :=
    callsOf_run_call c code out hfs
  have hcalls : callsOf (evs_pre ++ [.run ev]) = callsOf evs_pre ++ [(c.party, decide (code = 0))] := by
    rw [callsOf_append, hcalls_ev]
  have hfit' : SchedFits (callsOf evs_pre ++ [(c.party, decide (code = 0))]) who ok :=
    hcalls ▸ hfit
  have hfit_pre : SchedFits (callsOf evs_pre) who ok := schedFits_of_append hfit'
  have hk_eq : (callStarts (flatEvents evs_pre)).length = (callsOf evs_pre).length :=
    callStarts_flatEvents_length evs_pre
  have hwho_k : who[(callStarts (flatEvents evs_pre)).length]? = some c.party := by
    rw [hk_eq]
    obtain ⟨rest, hwho_eq⟩ := hfit'.1
    have hmap : ((callsOf evs_pre ++ [(c.party, decide (code = 0))]).map Prod.fst) =
        (callsOf evs_pre).map Prod.fst ++ [c.party] := by simp
    rw [hmap, List.append_assoc] at hwho_eq
    rw [← hwho_eq, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    rfl
  have hok_k : ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) := by
    rw [hk_eq]
    exact hfit'.2 (callsOf evs_pre).length c.party (decide (code = 0)) (by simp)
  have hflat_ev : flatEvents [.run ev] = cliEntryEvents c ++ cliExitEvents c code out :=
    flatEvents_run_call c code out hfs
  have hflat : flatEvents (evs_pre ++ [.run ev]) =
      flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) := by
    rw [flatEvents_append, hflat_ev]
  exact ⟨hfit_pre, hwho_k, hok_k, hflat⟩

/-- `preKeyRepresentations` on moves equals `preKeyRepresentationsOn` on `runTrace r ss` when
`runTraceMoves r ms = runTrace r ss`. -/
theorem preKeyRepresentations_iff_on {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {ss : List Step} {b : HwBytes} {x : PreKeyRep}
    (htr : runTraceMoves r ms = runTrace r ss) :
    x ∈ preKeyRepresentations interp r S g ms b ↔
      x ∈ preKeyRepresentationsOn interp r S g (runTrace r ss) b := by
  unfold preKeyRepresentations preKeyRepresentationsOn
  rw [htr]

/-- `KnownBaseKey` on moves equals `KnownBaseKeyOn` on `runTrace r ss` when
`runTraceMoves r ms = runTrace r ss`. -/
theorem knownBaseKey_iff_on {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {ss : List Step} {p : PreKeyFields}
    (htr : runTraceMoves r ms = runTrace r ss) :
    KnownBaseKey interp r S g ms p ↔ KnownBaseKeyOn interp S g (runTrace r ss) p := by
  unfold KnownBaseKey KnownBaseKeyOn
  rw [htr]

/-- `BobSessionStartCollidesOrImplicitRejects` on moves equals
`BobSessionStartCollidesOrImplicitRejectsOn` on `(runTrace r ss, vis, honestSaltsOf r ss)` under
trace, salt, `prefixTerms`, and `plaintextTerms` agreement. -/
theorem bobStartCollision_iff_on {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {ss : List Step} {vis : List VisEntry}
    {p : PreKeyFields} {x : PreKeyRep}
    (htr : runTraceMoves r ms = runTrace r ss)
    (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    BobSessionStartCollidesOrImplicitRejects interp r S g ms p x ↔
      BobSessionStartCollidesOrImplicitRejectsOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) p x := by
  have hmemo : ∀ (new pts : List _root_.DY.Bytes),
      MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) (runVis r ms) new pts ↔
      MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis new pts := by
    intro new pts
    unfold MemoCollisionOn
    rw [hpre, hpt]
  unfold BobSessionStartCollidesOrImplicitRejects BobSessionStartCollidesOrImplicitRejectsOn
  dsimp only
  rw [htr, hsalts]
  refine or_congr_right ?_
  cases parseTrSignalMsg x.msg with
  | none => exact hmemo _ _
  | some msg => exact or_congr (hmemo _ _) Iff.rfl

/-! ## `MatchesEventsClassical` Non-Invisible Step Count and `¬ ReadCollisionCliClassical` Transfer -/

private def isNonInv (s : Step) : Bool :=
  match s.cls with
  | .invisible => false
  | _ => true

private def activeEvCount : List CliEvent → Nat
  | [] => 0
  | .run ev :: evs =>
    (match ev.exit with | some (0, _) => 1 | _ => 0) + activeEvCount evs
  | .env _ :: evs => 1 + activeEvCount evs

private theorem filter_isNonInv_invisible :
    ∀ {ss : List Step}, (∀ s ∈ ss, s.cls = .invisible) → ss.filter isNonInv = []
  | [], _ => rfl
  | s :: ss, h => by
    have hs : isNonInv s = false := by
      unfold isNonInv
      rw [h s List.mem_cons_self]
    rw [List.filter_cons_of_neg (by simp [hs])]
    exact filter_isNonInv_invisible fun s' hs' => h s' (List.mem_cons_of_mem s hs')

private theorem matchesEventsM_nonInv_length {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM mode interp r S g initIds tr ss evs vis) :
    (ss.filter isNonInv).length = activeEvCount evs := by
  refine matchesEventsAtM_rec
    (P := fun _ _ ss evs _ => (ss.filter isNonInv).length = activeEvCount evs)
    ?_ ?_ ?_ ?_ hme
  · intro _ _ _ hinv
    simp [filter_isNonInv_invisible hinv, activeEvCount]
  · intro _ _ pre s ss' ev evs' _ _ hpre hrm _ ih
    have hs : isNonInv s = true := by
      unfold isNonInv
      rw [hrm.1]
    obtain ⟨out, hexit⟩ := hrm.2.2.2.2.2.1
    rw [List.filter_append, filter_isNonInv_invisible hpre, List.nil_append,
      List.filter_cons_of_pos hs, List.length_cons, ih]
    simp [activeEvCount, hexit]
    omega
  · intro _ _ pre ss' ev evs' _ hpre hrej _ ih
    have hex_zero : (match ev.exit with | some (0, _) => 1 | _ => 0) = 0 := by
      rcases hex : ev.exit with _ | ⟨code, out⟩
      · rfl
      · rcases Nat.eq_zero_or_pos code with rfl | hpos
        · exact absurd hex (hrej out)
        · have hne : code ≠ 0 := Nat.ne_of_gt hpos
          simp [hne]
    rw [List.filter_append, filter_isNonInv_invisible hpre, List.nil_append, ih]
    simp [activeEvCount, hex_zero]
  · intro _ _ pre s ss' ev evs' _ _ hpre hem _ ih
    have hs : isNonInv s = true := by
      unfold isNonInv
      rw [envMatchesM_cls hem]
    rw [List.filter_append, filter_isNonInv_invisible hpre, List.nil_append,
      List.filter_cons_of_pos hs, List.length_cons, ih]
    simp [activeEvCount]
    omega

private theorem activeEvCount_append :
    ∀ (a b : List CliEvent), activeEvCount (a ++ b) = activeEvCount a + activeEvCount b
  | [], _ => by simp [activeEvCount]
  | .run ev :: a, b => by
    simp only [List.cons_append, activeEvCount, activeEvCount_append a b]
    omega
  | .env _ :: a, b => by
    simp only [List.cons_append, activeEvCount, activeEvCount_append a b]
    omega

private theorem filter_length_take_le {α : Type} (p : α → Bool) :
    ∀ (n : Nat) (xs : List α), ((xs.take n).filter p).length ≤ (xs.filter p).length
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, x :: xs => by
    cases hx : p x <;> simp only [List.take_succ_cons, List.filter_cons, hx, ↓reduceIte,
      Bool.false_eq_true, List.length_cons]
    · exact filter_length_take_le p n xs
    · exact Nat.succ_le_succ (filter_length_take_le p n xs)

/-- Parametric `¬ ReadCollisionCliM` preservation across non-decrypting step extensions. -/
theorem not_readCollisionCliM_snoc_noDecrypt_any {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat}
    {ss₀ δ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts)
    (hwf₀ : ModelRunWF r ss₀)
    (hme₀ : MatchesEventsM mode interp r S g₀ (setupTrace r) ss₀ evs_pre vis₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ pre₁ m post₁ vis₁,
      δ = pre₁ ++ m :: post₁ →
      ¬ _root_.DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn interp r S g'
        (runTrace r (ss₀ ++ pre₁)) vis₁ (honestSaltsOf r (ss₀ ++ pre₁)) ev₀.input m)
    (hnrc₀ : ¬ ReadCollisionCliM mode interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCliM mode interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) := by
  intro hrc
  obtain ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out,
    hevs, hss, ⟨peer, hcmd⟩, hexit, hme₁, hcol⟩ := (readCollisionCliM_iff (m := mode)).mp hrc
  have hm_nonInv : isNonInv m = true := by
    unfold isNonInv
    rw [Symbolic.Proofs.Swarm.UA.Base.stepReadsCollisionOn_cls_party hcol]
  rcases List.eq_nil_or_concat evs₂ with rfl | ⟨evs₂', last, hlast⟩
  · have hevs_eq : evs_pre = evs₁ := List.append_inj_left' hevs rfl
    have hrun_eq : [CliEvent.run ev₀] = [CliEvent.run ev] := List.append_inj_right' hevs rfl
    injection hrun_eq with h1
    injection h1 with hev_eq
    subst hevs_eq hev_eq
    have hle : ss₀.length ≤ ss₁.length := by
      by_contra hlt'
      have hilt : ss₁.length < ss₀.length := Nat.lt_of_not_le hlt'
      obtain ⟨k, hk⟩ : ∃ k, ss₀.length - ss₁.length = k + 1 :=
        ⟨ss₀.length - ss₁.length - 1, by omega⟩
      have hss₀ : ss₀ = ss₁ ++ m :: ss₂.take k := by
        have htake := congrArg (List.take ss₀.length) hss
        rw [List.take_left, List.take_append,
          List.take_of_length_le (Nat.le_of_lt hilt), hk, List.take_succ_cons] at htake
        exact htake
      have hcnt₀ := matchesEventsM_nonInv_length hme₀
      have hcnt₁ := matchesEventsM_nonInv_length hme₁
      rw [hss₀, List.filter_append, List.filter_cons_of_pos hm_nonInv,
        List.length_append, List.length_cons] at hcnt₀
      omega
    have hss₁_eq : ss₁ = ss₀ ++ ss₁.drop ss₀.length := by
      have htake := congrArg (List.take ss₀.length) hss
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      calc ss₁ = ss₁.take ss₀.length ++ ss₁.drop ss₀.length := (List.take_append_drop _ _).symm
        _ = ss₀ ++ ss₁.drop ss₀.length := by rw [← htake]
    have hδ_eq : δ = ss₁.drop ss₀.length ++ m :: ss₂ := by
      have hdrop := congrArg (List.drop ss₀.length) hss
      rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
      exact hdrop
    rw [hss₁_eq] at hcol
    exact hδ (ss₁.drop ss₀.length) m ss₂ vis₁ hδ_eq hcol
  · rw [List.concat_eq_append] at hlast
    subst hlast
    have hevs_pre : evs_pre = evs₁ ++ .run ev :: evs₂' := by
      have hsplit : evs₁ ++ .run ev :: (evs₂' ++ [last]) =
          (evs₁ ++ .run ev :: evs₂') ++ [last] := by simp [List.append_assoc]
      exact List.append_inj_left' (hevs.trans hsplit) rfl
    have hilt : ss₁.length < ss₀.length := by
      by_contra hge
      have hle : ss₀.length ≤ ss₁.length := Nat.le_of_not_lt hge
      have htake := congrArg (List.take ss₀.length) hss
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      have hcnt₀ := matchesEventsM_nonInv_length hme₀
      have hcnt₁ := matchesEventsM_nonInv_length hme₁
      have hle_cnt : (ss₀.filter isNonInv).length ≤ (ss₁.filter isNonInv).length := by
        rw [htake]; exact filter_length_take_le isNonInv ss₀.length ss₁
      rw [hevs_pre, activeEvCount_append] at hcnt₀
      simp only [activeEvCount, hexit] at hcnt₀
      omega
    obtain ⟨k, hk⟩ : ∃ k, ss₀.length - ss₁.length = k + 1 :=
      ⟨ss₀.length - ss₁.length - 1, by omega⟩
    have hss₀ : ss₀ = ss₁ ++ m :: ss₂.take k := by
      have htake := congrArg (List.take ss₀.length) hss
      rw [List.take_left, List.take_append,
        List.take_of_length_le (Nat.le_of_lt hilt), hk, List.take_succ_cons] at htake
      exact htake
    have hfr_symm : CBadSigmaFrame g' g₀ ts := ⟨fun i hi n => (hfr.1 i hi n).symm, hfr.2.symm⟩
    have hReach_setup : (setupTrace r).Reachable reachability := TR.setupTrace_reachable r
    have hwf₁ : StepsWF ss₁ (setupTrace r) := by
      have hwf_all := hwf₀.2.2.1
      rw [hss₀] at hwf_all
      exact ((stepsWF_append_iff ss₁ (m :: ss₂.take k) (setupTrace r)).mp hwf_all).1
    have hReach₁ : (runTrace r ss₁).Reachable reachability :=
      runSteps_reachable ss₁ hReach_setup hwf₁
    have hle_tr : runTrace r ss₁ ≤ runTrace r ss₀ := by
      rw [hss₀, runTrace_append]
      exact runSteps_le (m :: ss₂.take k) (runTrace r ss₁)
    have hlen₁ : (runTrace r ss₁).length ≤ ts :=
      Nat.le_trans (_root_.DY.Trace.length_le _ _ hle_tr) hlen₀
    have hme₁_0 : MatchesEventsM mode interp r S g₀ (setupTrace r) ss₁ evs₁ vis₁ :=
      matchesEventsM_transfer hfr_symm hme₁ hReach_setup hwf₁ hlen₁
    have htr₁' := TR.FreshSigma.traceEntriesLt_of_reachable interp S g' ts hReach₁ hlen₁
    have hvis₁' := matchesEventsM_visStampsLt hme₁ hReach_setup hwf₁ hlen₁ htr₁'
    have hcol_0 := Symbolic.Proofs.Swarm.UA.SlotInitTransfer.stepReadsCollisionOn_transfer
      hfr_symm hReach₁ hlen₁ hvis₁' hcol
    exact hnrc₀ ((readCollisionCliM_iff (m := mode)).mpr ⟨evs₁, ev, evs₂', ss₁, ss₂.take k, m,
      vis₁, out, hevs_pre, hss₀, ⟨peer, hcmd⟩, hexit, hme₁_0, hcol_0⟩)

/-- Appending a `recv` event explained by steps `δ` whose splits avoid `StepReadsCollisionOn`
preserves `¬ ReadCollisionCliClassical`, covering both rejected runs (`δ = []`) and accepting
`Step.bobStart` runs. -/
theorem not_readCollisionCli_snoc_noDecrypt_any {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat} {ss₀ δ : List Step} {vis₀ : List VisEntry}
    {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts)
    (hwf₀ : ModelRunWF r ss₀)
    (hme₀ : MatchesEventsClassical interp r S g₀ (setupTrace r) ss₀ evs_pre vis₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ pre₁ m post₁ vis₁,
      δ = pre₁ ++ m :: post₁ →
      ¬ _root_.DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn interp r S g'
        (runTrace r (ss₀ ++ pre₁)) vis₁ (honestSaltsOf r (ss₀ ++ pre₁)) ev₀.input m)
    (hnrc₀ : ¬ ReadCollisionCliClassical interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCliClassical interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) :=
  not_readCollisionCliM_snoc_noDecrypt_any (mode := .classical) hfr hwf₀ hme₀ hlen₀ hδ hnrc₀

/-! ## `AliceRecordPendingInSession` Preservation Across Bob `recv` Runs -/

/-- Parametric `AliceRecordPendingInSession` preservation across Bob's `recv` calls. -/
theorem aliceRecordPendingInSession_bob_recvM {mode : UAMode} {interp' : ExternInterpretation}
    {P : PEParams} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {t t_clean t_clean' : CliTurn} {c : CliCall}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} {accepted accepted' : List HwBytes}
    {evs_pre : List CliEvent} {peer : Address}
    (hwf : ProtocolSetupWF r)
    (hbob : c.party = r.bob)
    (hcmd : c.cmd = .recv peer)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted')
    (hpre_pend : ∀ g ss vis, ExplainsM mode interp' r S g ss vis evs_pre →
      ¬ ReadCollisionCliM mode interp' r S g ss evs_pre →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r)
        (activeBundleIds evs_pre)) :
    let ev := runEventOf c (some (code, out))
    ∀ g ss vis, ExplainsM mode interp' r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCliM mode interp' r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean'.leakRecords r)
        (activeBundleIds (evs_pre ++ [.run ev])) := by
  intro ev g ss vis hex hnrc
  have hrec_eq : t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice := by
    rw [CliTurn.leakRecords_eq_records_of_bobOff_false hsim'.clean_bobOff,
        CliTurn.leakRecords_eq_records_of_bobOff_false hsim.clean_bobOff]
    unfold CliTurn.records
    have hdirs' : t_clean'.dirs r.alice = (CliTurn.after t r c code out files).dirs r.alice :=
      hsim'.dirs_other r.alice hwf.1
    have hafter : (CliTurn.after t r c code out files).dirs r.alice = t.dirs r.alice := by
      simp [CliTurn.after, hbob, hwf.1]
    have hdirs : t_clean.dirs r.alice = t.dirs r.alice :=
      hsim.dirs_other r.alice hwf.1
    rw [hdirs', hafter, ← hdirs]
  have hevs : ∀ ev', .run ev' ∈ ([.run ev] : List CliEvent) →
      (∀ p d, ev'.cmd ≠ .init p d) ∧
      (ev'.party = r.alice → ∀ p out', ev'.cmd = .recv p → ev'.exit ≠ some (0, out')) := by
    intro ev' hev'
    rcases List.mem_singleton.mp hev' with h_eq
    injection h_eq with h_ev; subst h_ev
    have hcmd_ev : ev.cmd = .recv peer := hcmd
    have hparty_ev : ev.party = r.bob := hbob
    exact ⟨fun p d hc => (by rw [hcmd_ev] at hc; cases hc),
      fun ha => absurd (ha.symm.trans hparty_ev) hwf.1⟩
  exact Symbolic.Proofs.Swarm.UA.PendingPreKey.aliceRecordPendingInSession_of_explainsM_append
    hwf hex hnrc hevs hrec_eq (fun ss₁ vis₁ => hpre_pend g ss₁ vis₁)

/-- Any clean explanation `(g, ss, vis)` of `evs_pre ++ [.run ev]` for a Bob `recv` call `c`
preserves `AliceRecordPendingInSession` across `CliTurn.after`. -/
theorem aliceRecordPendingInSession_bob_recv {interp' : ExternInterpretation}
    {P : PEParams} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {t t_clean t_clean' : CliTurn} {c : CliCall}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} {accepted accepted' : List HwBytes}
    {evs_pre : List CliEvent} {peer : Address}
    (hwf : ProtocolSetupWF r)
    (hbob : c.party = r.bob)
    (hcmd : c.cmd = .recv peer)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted')
    (hpre_pend : ∀ g ss vis, ExplainsClassical interp' r S g ss vis evs_pre →
      ¬ ReadCollisionCliClassical interp' r S g ss evs_pre →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r)
        (activeBundleIds evs_pre)) :
    let ev := runEventOf c (some (code, out))
    ∀ g ss vis, ExplainsClassical interp' r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCliClassical interp' r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean'.leakRecords r)
        (activeBundleIds (evs_pre ++ [.run ev])) :=
  aliceRecordPendingInSession_bob_recvM (mode := .classical) hwf hbob hcmd hsim hsim' hpre_pend

end Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers
