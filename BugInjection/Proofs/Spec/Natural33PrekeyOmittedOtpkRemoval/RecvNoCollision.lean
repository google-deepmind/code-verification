/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RealSetup
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.RealTableBridge
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.WitnessParse
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanTrace
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.CleanGhost
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.CleanPrefix
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.MemoCheck
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux

/-!
# Real-Primitive + Real-SPQR Receive Collision Absence on All `.recv` Events of `N33PrekeyOmittedOtpkRemovalCli`

Proves `not_nextEventCollides_recv_real_c2` (unconditional against the `C1 + C2` scoped
`KyberMismatchOn` specification) and `not_nextEventCollides_recv_real_of_noKyberMismatch` (against
the pre-`C2` specification) across every `.recv` split of `N33PrekeyOmittedOtpkRemovalCli.trace` (`ev 2` and `ev 5`)
under `n33CompFitsRealPinned` and `RealSpqrMatch S`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry PreKeyFields Explains
   MatchesEvents RecvCollisionOn MemoCollisionOn KnownBaseKeyOn
   ecKey pubBytes secretBytes setupTrace runTrace honestSaltsOf ptEntryAt BytesMatchEntry
   recvRepresentationsOn preKeyRepresentationsOn parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli
  (RecvBody RepresentationsCollideOrAcceptedCollide PrefixExplainingGhosts NextEventCollides)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup (n33CompFitsRealPinned)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.RealTableBridge
  (RealSpqrMatch StepReadsBobStartMismatch)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (trace0 ev2InF ev5InF ev2In_eq ev5In_eq ev2_facts ev5_facts p2 p5 parse_ev2 parse_ev5
   noRecvEvent_take2 recv_split_cases)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (s0Clean s1Clean s2Clean s3Clean s4Clean ssClean runTrace_ssClean_eqs
   not_readCollisionCli_ssClean)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.CleanGhost
  (r_facts_of_fit gClean not_stepReadsBobStartMismatch_2)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.CleanPrefix
  (not_knownBaseKeyOn_5 extract_clean_2 extract_clean_5)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.MemoCheck
  (BobSessionStartCollidesOrImplicitRejectsOnC2
   not_bobStartCollides_2 not_bobStartCollidesC2_2
   not_bobStartCollides_5 not_bobStartCollidesC2_5)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse.ev

/-! ## 1. Aliases to Canonical `C2` Receive-Collision Predicates -/

abbrev StepReadsCollisionOnC2 := DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn
abbrev ReadCollisionCliC2 := DY.Libsignal.Composed.Refinement.Cli.ReadCollisionCli
abbrev SignalMsgAcceptedOnlyViaCollisionC2 :=
  DY.Libsignal.Composed.Refinement.Cli.SignalMsgAcceptedOnlyViaCollision
abbrev PreKeyStartCollidesOrRejectsC2 :=
  DY.Libsignal.Composed.Refinement.Cli.PreKeyStartCollidesOrRejects
abbrev NextEventCollidesC2 := DY.Libsignal.Composed.Refinement.Cli.NextEventCollides
abbrev CollisionAfterExplainedPrefixC2 :=
  DY.Libsignal.Composed.Refinement.Cli.CollisionAfterExplainedPrefix

/-! ## 2. `¬ ReadCollisionCliC2` on `ssClean cls 2` and `ssClean cls 5` -/

theorem not_readCollisionCliC2_ssClean_2 (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (evs : List CliEvent) :
    ¬ ReadCollisionCliC2 interp r S g (ssClean cls 2) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hm⟩
  have hmem : m ∈ [s0Clean, s1Clean cls] := by
    change [s0Clean, s1Clean cls] = ss₁ ++ m :: ss₂ at hss
    rw [hss]
    exact List.mem_append_right _ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact hm

theorem not_readCollisionCliC2_ssClean_5 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} (evs : List CliEvent)
    (hfit : n33CompFitsRealPinned iw r) :
    ¬ ReadCollisionCliC2 iw.1 r S (gClean r cls) (ssClean cls 5) evs := by
  have hf := r_facts_of_fit hfit
  rintro ⟨_, ev', _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hm⟩
  have hss' : ss₁ ++ m :: ss₂ = [s0Clean, s1Clean cls, s2Clean, s3Clean, s4Clean cls] :=
    hss.symm
  rcases ss₁ with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hss'
    rcases hss' with ⟨rfl, _⟩
    exact hm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss'
    rcases hss' with ⟨_, rfl, _⟩
    exact hm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss'
    rcases hss' with ⟨rfl, rfl, rfl, _⟩
    change StepReadsCollisionOnC2 iw.1 r S (gClean r cls)
      (runTrace r (ssClean cls 2)) _ _ ev'.input s2Clean at hm
    rw [(runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1] at hm
    exact not_stepReadsBobStartMismatch_2 ev'.input hfit hm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss'
    rcases hss' with ⟨_, _, _, rfl, _⟩
    exact hm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss'
    rcases hss' with ⟨_, _, _, _, rfl, _⟩
    exact hm
  · have hlen := congrArg List.length hss'
    simp at hlen

private theorem not_nextEventCollidesC2_accepted_prekey
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {body : HwBytes} {p : PreKeyFields}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {x : DY.Libsignal.Composed.Refinement.PreKeyRep}
    (hcmd : ev.cmd = .recv peer)
    (hin : ev.input = wirePrekeyTag :: body)
    (hp : parsePreKeyWire (wirePrekeyTag :: body) = some p)
    (hnkb : ¬ KnownBaseKeyOn interp S g (runTrace r ss) p)
    (hExp : Explains interp r S g' ss' vis' evs₁)
    (hNoRead : ¬ ReadCollisionCliC2 interp r S g' ss' evs₁)
    (hx : x ∈ preKeyRepresentationsOn interp r S g' (runTrace r ss') (wirePrekeyTag :: body))
    (hNoBob : ¬ BobSessionStartCollidesOrImplicitRejectsOnC2 interp r S g'
        (runTrace r ss') vis' (honestSaltsOf r ss') p x) :
    ¬ NextEventCollidesC2 interp r S g ss vis evs₁ ev := by
  unfold NextEventCollidesC2 NextEventCollides
  rw [hcmd, hin]
  rintro ⟨_, ⟨htag, _⟩ | ⟨p', hp', ⟨hkb, _⟩ | ⟨_, _, hpk⟩⟩⟩
  · exact absurd htag (by decide)
  · rw [hp] at hp'
    injection hp' with hp_eq
    subst hp_eq
    exact hnkb hkb
  · rw [hp] at hp'
    injection hp' with hp_eq
    subst hp_eq
    exact hNoBob (hpk g' ss' vis' hExp hNoRead x hx)

/-! ## 3. Receive Non-Collision Across Both `.recv` Splits (`ev 2` and `ev 5`) -/

/-- Unconditional Stage-5 (`C1 + C2`) receive non-collision on `N33PrekeyOmittedOtpkRemovalCli.trace`. -/
theorem not_nextEventCollides_recv_real_c2
    (iw : cliCompShape.Interp)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : n33CompFitsRealPinned iw r)
    (hSpqr : RealSpqrMatch S)
    (hsplit : Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hrecv : ∃ peer, ev.cmd = .recv peer) :
    ¬ NextEventCollidesC2 iw.1 r S g ss vis evs₁ ev := by
  rcases recv_split_cases hsplit hrecv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hin2 : (Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse.ev 2).input = wirePrekeyTag :: ev2InF.tail := by
      rw [ev2In_eq]; decide +kernel
    have hp2 : parsePreKeyWire (wirePrekeyTag :: ev2InF.tail) = some p2 := by
      rw [← hin2]; exact parse_ev2
    obtain ⟨cls, hv, hex_c, hmem_c, _⟩ := extract_clean_2 hfit hSpqr hex
    rw [hin2] at hmem_c
    exact not_nextEventCollidesC2_accepted_prekey ev2_facts.2.1 hin2 hp2
      (not_knownBaseKeyOn_of_no_recv hfit.1.1.1 hex noRecvEvent_take2)
      hex_c (not_readCollisionCliC2_ssClean_2 iw.1 r S (gClean r cls) cls (trace0.take 2))
      hmem_c (not_bobStartCollidesC2_2 hfit hSpqr hv hex_c)
  · have hin5 : (Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse.ev 5).input = wirePrekeyTag :: ev5InF.tail := by
      rw [ev5In_eq]; decide +kernel
    have hp5 : parsePreKeyWire (wirePrekeyTag :: ev5InF.tail) = some p5 := by
      rw [← hin5]; exact parse_ev5
    obtain ⟨cls, hv, hex_c, hmem_c, _, _⟩ := extract_clean_5 hfit hSpqr hex
    rw [hin5] at hmem_c
    exact not_nextEventCollidesC2_accepted_prekey ev5_facts.2.1 hin5 hp5
      (not_knownBaseKeyOn_5 hfit hex)
      hex_c (not_readCollisionCliC2_ssClean_5 (trace0.take 5) hfit)
      hmem_c (not_bobStartCollidesC2_5 hfit hSpqr hv hex_c)

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision
