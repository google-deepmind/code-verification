/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.Statement
public import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer

/-!
# Step Trace, Stamp, and Ghost Frame Transfer Helpers

Instantiates the parametric transfer lemmas from `Symbolic.Proofs.Swarm.UA.SlotInitTransfer`
at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SlotInitTransfer

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCli)
open Symbolic.Swarm.CREF (CBadSigmaFrame CBadGammaAgree)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt VisStampsLt TraceEntriesLt)

theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.step_le_next s tr

theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.runSteps_le

theorem step_next_reachable {s : Step} {tr : ExecTrace}
    (hreach : tr.Reachable reachability) (hpre : s.PreCond tr) :
    (s.next tr).Reachable reachability :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.step_next_reachable hreach hpre

theorem runSteps_reachable :
    ∀ (ss : List Step) {tr : ExecTrace},
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.runSteps_reachable

theorem stepsWF_append_iff :
    ∀ (xs ys : List Step) (tr : ExecTrace),
      StepsWF (xs ++ ys) tr ↔ StepsWF xs tr ∧ StepsWF ys (runSteps xs tr) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.stepsWF_append_iff

theorem stepsStateFaithful_append_noLoad {r : ProtocolSetup} {ss δ : List Step}
    (h : StepsStateFaithful r ss) (hδ : ∀ s ∈ δ, s.stateLoad? = none) :
    StepsStateFaithful r (ss ++ δ) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.stepsStateFaithful_append_noLoad h hδ

theorem matchesEventsAt_snoc_run1 {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEvent} {ev : RunEvent} {vis v : List VisEntry}
    (hme : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : RunMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v (evs.foldl stepBundleIds initIds)) :
    MatchesEventsAt interp r S g initIds tr (ss ++ pre ++ [s]) (evs ++ [.run ev]) (vis ++ v) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsAtM_snoc_run1 (m := .full) hme hpre hrm

theorem matchesEvents_snoc_run1 {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEvent} {ev : RunEvent} {vis v : List VisEntry}
    (hme : MatchesEvents interp r S g tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : RunMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v (activeBundleIds evs)) :
    MatchesEvents interp r S g tr (ss ++ pre ++ [s]) (evs ++ [.run ev]) (vis ++ v) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsM_snoc_run1 (m := .full) hme hpre hrm

theorem matchesEventsAt_snoc_run_inv {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ev : RunEvent} (hnotRej : ¬ RunRejected ev) :
    ∀ (evs : List CliEvent) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss (evs ++ [.run ev]) vis →
      ∃ ss₁ pre s post vis₁ v,
        ss = ss₁ ++ pre ++ [s] ++ post ∧
        vis = vis₁ ++ v ∧
        MatchesEventsAt interp r S g initIds tr ss₁ evs vis₁ ∧
        (∀ x ∈ pre, x.cls = .invisible) ∧
        RunMatches interp r S g (runSteps pre (runSteps ss₁ tr)) s ev v (evs.foldl stepBundleIds initIds) ∧
        (∀ x ∈ post, x.cls = .invisible) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsAtM_snoc_run_inv (m := .full) hnotRej

theorem matchesEvents_snoc_run_inv {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ev : RunEvent} (hnotRej : ¬ RunRejected ev)
    (evs : List CliEvent) {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (hme : MatchesEvents interp r S g tr ss (evs ++ [.run ev]) vis) :
    ∃ ss₁ pre s post vis₁ v,
      ss = ss₁ ++ pre ++ [s] ++ post ∧
      vis = vis₁ ++ v ∧
      MatchesEvents interp r S g tr ss₁ evs vis₁ ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre (runSteps ss₁ tr)) s ev v (activeBundleIds evs) ∧
      (∀ x ∈ post, x.cls = .invisible) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsM_snoc_run_inv (m := .full) hnotRej evs hme

theorem gamma_randTerm_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (i n : Nat) (hn : n ≠ 0) :
    gamma interp S g (randTerm i n) = g.σ i n :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.gamma_randTerm_eq interp S g i n hn

theorem lt_of_stampsLt_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts i n : Nat} (hn : n ≠ 0)
    (h : StampsLt interp S g ts (randTerm i n)) : i < ts :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.lt_of_stampsLt_randTerm hn h

theorem visStampsLt_of_stepView {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {s : Step} {tr T : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability)
    (hle : s.next tr ≤ T)
    (hlen : T.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisStampsLt interp S g ts v :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.visStampsLt_of_stepView hReach hle hlen htr hv

theorem bytesMatchEntry_transfer {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {k : VisEventKind} {b : HwBytes} {v : VisEntry} {initIds : Option BundlePreKeyIds}
    (hv : VisStampsLt interp S g₁ ts v) :
    BytesMatchEntry interp r S g₂ k b v initIds ↔ BytesMatchEntry interp r S g₁ k b v initIds :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.bytesMatchEntry_transfer hga hv

theorem matchesEvents_visStampsLt {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {ts : Nat} {tr : ExecTrace} {ss : List Step} {evs : List CliEvent}
    {vis : List VisEntry}
    (hme : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hReach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hlen : (runSteps ss tr).length ≤ ts)
    (htr : TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, VisStampsLt interp S g ts v :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsM_visStampsLt (m := .full) hme hReach hwf hlen htr

theorem ghostWF_transfer {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hfr : CBadSigmaFrame g₁ g₂ ts) {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g₁ ts v)
    (hg : GhostWF g₁ vis) :
    GhostWF g₂ vis :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.ghostWF_transfer hfr hvis hg

theorem matchesEvents_transfer {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {initIds : Option BundlePreKeyIds} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAt interp r S g₁ initIds tr ss evs vis)
    (hReach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hlen : (runSteps ss tr).length ≤ ts) :
    MatchesEventsAt interp r S g₂ initIds tr ss evs vis :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.matchesEventsM_transfer (m := .full) hfr hme hReach hwf hlen

theorem recvCollisionOn_transfer {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {t : _root_.DY.Bytes}
    (hReach₁ : (runTrace r ss₁).Reachable reachability)
    (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (ht : StampsLt interp S g₁ ts t)
    (hrc : RecvCollisionOn interp r S g₁ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t) :
    RecvCollisionOn interp r S g₂ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.recvCollisionOn_transfer hfr hReach₁ hlen₁ hvis₁ ht hrc

theorem kyberMismatchOn_of_gammaAgree {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat}
    (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {p : PreKeyFields} {x : PreKeyRep}
    (hct : StampsLt interp S g₁ ts x.ct)
    (hkm : _root_.DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S g₁ p x) :
    _root_.DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S g₂ p x :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.kyberMismatchOn_of_gammaAgree hga hct hkm

theorem stepReadsCollisionOn_transfer {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {input : HwBytes} {m : Step}
    (hReach₁ : (runTrace r ss₁).Reachable reachability)
    (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (hcol : _root_.DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn interp r S g₁
      (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m) :
    _root_.DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn interp r S g₂
      (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.stepReadsCollisionOn_transfer hfr hReach₁ hlen₁ hvis₁ hcol

theorem not_readCollisionCli_snoc_noDecrypt {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ g' : Ghost} {ts : Nat} {ss₀ δ : List Step} {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts)
    (hwf₀ : ModelRunWF r ss₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ x ∈ δ, Symbolic.Proofs.Swarm.UA.Base.isRecvReadStep x = false)
    (hnoAccRecv : ∀ peer out, ev₀.cmd = .recv peer → ev₀.exit ≠ some (0, out))
    (hnrc₀ : ¬ ReadCollisionCli interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCli interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.not_readCollisionCliM_snoc_noDecrypt (m := .full)
    hfr hwf₀ hlen₀ hδ hnoAccRecv hnrc₀

end Symbolic.Proofs.Swarm.UA.BI.G.SlotInitTransfer
