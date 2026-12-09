/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.MacGuardGen
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.BobDone
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

@[expose] public section
set_option autoImplicit false
cref_hide_foreign_instances
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent)
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED.CompInv Symbolic.BugInjection Symbolic.BugInjection.Proofs.Common443 Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (getEventAt_eq_at? eventLoggedAt_eq_at?)
theorem trace_no_leak : ∀ e ∈ trace, eventKind e ≠ .leak := by decide
theorem prefix_clean_hyps_of_matchedPrefix {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ms ms₁ ms₂ : List Move} {τ : List MachineEvent} (hmp : Swarm.CREF.MatchedPrefix i r S g ms τ) (hnb : CompSetupSecrecy.NoBrk r ms) (hτ : ∀ e ∈ τ, eventKind e ≠ .leak) (hms : ms = ms₁ ++ ms₂) : r.alice ≠ r.bob ∧ (∀ m ∈ ms₁, m.isSetup = false) ∧ (runTraceMoves r ms₁).Reachable DY.Libsignal.Composed.reachability ∧ CompSetupSecrecy.NoBrk r ms₁ ∧ (∀ v ∈ runVis r ms₁, v.kind ≠ .leak) := by
  have ⟨hns, _, hnoleak⟩ := CompSetupSecrecy.crit_hyps_of_matchedPrefix_legacy hmp hτ
  refine ⟨CompSetupSecrecy.alice_ne_bob_of_modelRun hmp.2.1, fun m hm => hns m (hms ▸ List.mem_append_left _ hm),
    Swarm.CREF.matchedPrefix6_prefix_reachable hmp ms₁ ms₂ hms,
    CompSetupSecrecy.noBrk_of_le (by rw [hms, CompPrefixInvStruct.runTrace_append]; exact Swarm.CREF.runMoves_le _ _) hnb,
    fun v hv => hnoleak v ?_⟩
  have hrv : runVis r (ms₁ ++ ms₂) = runVis r ms₁ ++ (runMoves ms₂ (runTraceMoves r ms₁)).2 := by
    change (runMoves (r.setupMove :: (ms₁ ++ ms₂)) Trace.nil).2 = _
    rw [← List.cons_append, CompPrefixInvStruct.runMoves_append_snd]; rfl
  rw [hms, hrv]; exact List.mem_append_left _ hv
theorem bobStartOk_of_rpk_forall2 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {tr : ExecTrace} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat} {b_wire b_rng b_pt : HwBytes} {p : PreKeyFields} (hp : parsePreKeyWire b_wire = some p) (hm : List.Forall₂ (EventMatchesEntry i r S g) [.recv b_wire, .rng b_rng, .accept b_pt] ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr)) : ∃ w : CompSetupSecrecy.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx, ecKey (gamma i S g w.ek) = p.baseKey.take 33 ∧ gamma i S g w.raw = p.message := by
  have hnoleak_vis : ∀ v ∈ (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr, v.kind ≠ .leak :=
    CompSetupSecrecy.crit_noleak_of_forall2 (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> nofun) hm
  generalize hvis : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr = vis at hm hnoleak_vis
  rcases hm with _ | ⟨hm0, _ | ⟨_, _ | ⟨hm2, _ | _⟩⟩⟩; rename_i v₀ v₁ v₂
  have hmem2 : v₂ ∈ (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr := by rw [hvis]; simp
  obtain ⟨w⟩ := CompSetupSecrecy.bobStart_accept_ok hmem2 hm2.1.symm; obtain ⟨p', hp', hbk, _, hmsg, _⟩ := w.preKeyRecvMatches_of_vis hvis hnoleak_vis hm0; change parsePreKeyWire b_wire = some p' at hp'; rw [hp] at hp'; cases hp'; exact ⟨w, hbk.symm, hmsg.symm⟩
end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull
