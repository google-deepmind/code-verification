/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunReal

/-!
# Real-Primitive `.recv` Collision Absence for `EvictedChainSkippedKeyCli`

Assembles `not_bobStartCollides_clean_real`, `not_recvCollisionOn_clean_real`, and
`RecvCleanRunReal` with `NoFullExplainsReal.knownBaseKeyOn_call24_real` to prove
`not_nextEventCollides_recv_real` across all 12 `.recv` splits of `EvictedChainSkippedKeyCli.trace`
under `evictedCompFitsReal (interp, W) r` and `RealSpqrMatch S`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvNoCollisionReal

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost KnownBaseKeyOn OpaqueSymbolSemantics PreKeyFields ProtocolSetup Step VisEntry
   parsePreKeyWire runTrace)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides RealSpqrMatch)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_nextEventCollides_accepted_prekey not_nextEventCollides_accepted_recv
   not_nextEventCollides_accepted_whisper not_preKeyStartCollidesOrRejects_of_clean)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
  (noRecvEvent not_knownBaseKeyOn_of_no_recv)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev ev3_preKey_fields ev24_preKey_fields)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
  (knownBaseKeyOn_call24_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (trace0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (mem_whisperOrReplayIndices_of_recv split_recv_trace0 trace0_take_25 trace0_take_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (hr_whisper_spec)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal (clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (not_bobStartCollides_clean_real not_recvCollisionOn_clean_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
  (accepts_ssClean_whisper_real cleanPreKeyRep_mem_real cleanRecvTerm_mem_24_real
   cleanRecvTerm_mem_whisper_real explains_ssClean_real ghostAndSemMatchSetup_gClean_real
   not_readCollisionCli_ssClean_real not_reselectCollisionOn_ssClean_real)

public section

set_option autoImplicit false

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

private theorem no_recv_trace0_take3 : (trace0.take 3).all noRecvEvent = true := by
  decide +kernel

private theorem cons_wirePrekeyTag_of_parse {b : DY.Libsignal.HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    ∃ body, b = wirePrekeyTag :: body := by
  unfold parsePreKeyWire at hp
  split at hp
  · split at hp
    · rename_i tag body htag
      exact ⟨body, by rw [htag]⟩
    · cases hp
  · cases hp

/-- No `.recv` event in `EvictedChainSkippedKeyCli.trace` triggers `NextEventCollides` after an
explained prefix under `evictedCompFitsReal (interp, W) r` and `RealSpqrMatch S`. -/
theorem not_nextEventCollides_recv_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (evCur : RunEvent) (evs₂ : List CliEvent)
    (hfit : evictedCompFitsReal (interp, W) r)
    (hSpqrMatch : RealSpqrMatch S)
    (hnfe : ∀ g' ss' vis',
      ¬ Explains interp r S g' ss' vis'
          Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace)
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace =
      evs₁ ++ .run evCur :: evs₂)
    (hex : Explains interp r S g ss vis evs₁)
    (hrecv : ∃ peer, evCur.cmd = .recv peer) :
    ¬ NextEventCollides interp r S g ss vis evs₁ evCur := by
  have hsplit0 : trace0 = evs₁ ++ .run evCur :: evs₂ := hsplit
  have hnfe0 : ∀ g' ss' vis', ¬ Explains interp r S g' ss' vis' trace0 := hnfe
  obtain ⟨hk, hevs₁, hevCur⟩ := split_recv_trace0 hsplit0 hrecv
  rw [hevs₁] at hex ⊢
  rw [hevCur] at hrecv ⊢
  obtain ⟨peer, hcmd⟩ := hrecv
  have hCompatClean := ghostAndSemMatchSetup_gClean_real hfit hex.1
  by_cases hk3 : evs₁.length = 3
  · rw [hk3] at hex hcmd ⊢
    obtain ⟨_, p3, hp3, _, _, _⟩ := ev3_preKey_fields
    obtain ⟨body3, hin3⟩ := cons_wirePrekeyTag_of_parse hp3
    have hNotKnown : ¬ KnownBaseKeyOn interp S g (runTrace r ss) p3 :=
      not_knownBaseKeyOn_of_no_recv hfit.1.1.1 hex no_recv_trace0_take3
    have hexClean3 := explains_ssClean_real (m := 3) hfit hSpqrMatch hCompatClean (by decide)
    have hrep3 := (cleanPreKeyRep_mem_real hfit hSpqrMatch hCompatClean).1
    have hNoBob3 := not_bobStartCollides_clean_real hfit hSpqrMatch hCompatClean hp3
    rw [hin3] at hp3 hrep3
    exact not_nextEventCollides_accepted_prekey hcmd hin3 hp3 hNotKnown
      (not_preKeyStartCollidesOrRejects_of_clean hexClean3
        (not_readCollisionCli_ssClean_real hfit hSpqrMatch hCompatClean (by decide))
        hrep3 hNoBob3)
  · have hk_wr := mem_whisperOrReplayIndices_of_recv hk hk3
    by_cases hk24 : evs₁.length = 24
    · rw [hk24] at hex hcmd ⊢
      obtain ⟨_, p24, hp24, _, _, _, _⟩ := ev24_preKey_fields
      obtain ⟨body24, hin24⟩ := cons_wirePrekeyTag_of_parse hp24
      have hKnown24 : KnownBaseKeyOn interp S g (runTrace r ss) p24 :=
        knownBaseKeyOn_call24_real r S g ss vis hfit hex p24 hp24
      apply not_nextEventCollides_accepted_recv hcmd hin24
      · intro htag
        have hne : wirePrekeyTag ≠ wireWhisperTag := by decide
        exact absurd htag hne
      · intro p' hp'
        rw [← hin24, hp24] at hp'
        injection hp' with heq
        subst heq
        refine ⟨fun _ => ?_, fun hnkb => absurd hKnown24 hnkb⟩
        rintro ⟨_, hall⟩
        have hexClean24 := explains_ssClean_real hfit hSpqrMatch hCompatClean (Nat.le_refl 24)
        have hNoRead24 :=
          not_readCollisionCli_ssClean_real hfit hSpqrMatch hCompatClean (Nat.le_refl 24)
        have ht24 := cleanRecvTerm_mem_24_real hfit hSpqrMatch hCompatClean hp24
        rcases hall (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs 24)
            (visClean r clsReal 24) hexClean24 hNoRead24 with hallColl | ⟨⟨_, _, hAcc⟩, _⟩
        · rcases hallColl _ ht24 with hrc | hrs
          · exact not_recvCollisionOn_clean_real hfit hSpqrMatch (by decide) hCompatClean hrc
          · exact not_reselectCollisionOn_ssClean_real hfit (by decide) hrs
        · obtain ⟨_, _, _, g₁, vis₁, _, _, _, _, _, hexFull⟩ := hAcc
          rw [← trace0_take_succ (by decide : 24 < 25), trace0_take_25] at hexFull
          exact hnfe0 g₁ _ vis₁ hexFull
    · obtain ⟨h, hh, hk_eq⟩ : ∃ h < 10, evs₁.length = 5 + 2 * h := by
        simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk_wr
        rcases hk_wr with h5 | h7 | h9 | h11 | h13 | h15 | h17 | h19 | h21 | h23 | h24
        · exact ⟨0, by decide, h5⟩
        · exact ⟨1, by decide, h7⟩
        · exact ⟨2, by decide, h9⟩
        · exact ⟨3, by decide, h11⟩
        · exact ⟨4, by decide, h13⟩
        · exact ⟨5, by decide, h15⟩
        · exact ⟨6, by decide, h17⟩
        · exact ⟨7, by decide, h19⟩
        · exact ⟨8, by decide, h21⟩
        · exact ⟨9, by decide, h23⟩
        · exact absurd h24 hk24
      rw [hk_eq] at hex hcmd hk_wr ⊢
      obtain ⟨body, _, hin, _, _, _⟩ := (hr_whisper_spec hh).2.2
      have hdrop : (ev (5 + 2 * h)).input.drop 1 = body := by rw [hin]; rfl
      have hexClean :=
        explains_ssClean_real (m := 5 + 2 * h) hfit hSpqrMatch hCompatClean (by omega)
      have ht := cleanRecvTerm_mem_whisper_real hfit hSpqrMatch hCompatClean hh
      rw [hdrop] at ht
      exact not_nextEventCollides_accepted_whisper hcmd hin hexClean
        (not_readCollisionCli_ssClean_real hfit hSpqrMatch hCompatClean (by omega))
        ht
        (accepts_ssClean_whisper_real hfit hSpqrMatch hCompatClean hh rfl)
        (not_recvCollisionOn_clean_real hfit hSpqrMatch hk_wr hCompatClean)
        (not_reselectCollisionOn_ssClean_real hfit hk_wr)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvNoCollisionReal
