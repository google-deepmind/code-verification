/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.Faithful -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux

/-!
# Session-Promotion Pre-Key Receive Auxiliary Lemmas

Instantiates `Symbolic.Proofs.Swarm.UA.SlotRpkPromAux` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkPromAux

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Traceful)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup Ghost OpaqueSymbolSemantics Step
  VisEntry ProtocolSetupWF Explains RunRejected runSteps runTrace PreKeyFields KnownBaseKeyOn
  recvRepresentationsOn RecvCollisionOn ReselectCollisionOn honestSaltsOf plaintextTerms
  prefixTerms)
open _root_.DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCli)
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (XlateInvSpecB)

theorem not_readCollisionCli_snoc_rejected {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {evs : List CliEvent} {ev : RunEvent}
    (hrej : RunRejected ev) (hnrc : ¬ ReadCollisionCli interp r S g ss evs) :
    ¬ ReadCollisionCli interp r S g ss (evs ++ [.run ev]) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.not_readCollisionCliM_snoc_rejected
    (mode := .full) hrej hnrc

theorem recvCollision_iff_of_terms {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List _root_.DY.Libsignal.Composed.Refinement.Move}
    {tr : ExecTrace} {vis : List VisEntry} {salts : List _root_.DY.Bytes} {t : _root_.DY.Bytes}
    (htr : _root_.DY.Libsignal.Composed.Refinement.runTraceMoves r ms = tr)
    (hsalts : _root_.DY.Libsignal.Composed.Refinement.honestSalts r ms = salts)
    (hpre : prefixTerms r tr (_root_.DY.Libsignal.Composed.Refinement.runVis r ms) =
      prefixTerms r tr vis)
    (hpt : plaintextTerms (_root_.DY.Libsignal.Composed.Refinement.runVis r ms) = plaintextTerms vis) :
    _root_.DY.Libsignal.Composed.Refinement.RecvCollision interp r S g ms t ↔
      RecvCollisionOn interp r S g tr vis salts t :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.recvCollision_iff_of_terms htr hsalts hpre hpt

theorem not_readCollisionCli_of_acceptsViaCli {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {evs_pre : List CliEvent} {ev : RunEvent} {g g₁ : Ghost}
    {ss : List Step} {vis : List VisEntry} {ext : List _root_.DY.Bytes}
    {m : Step} {msgIdx : Nat} {t_acc : _root_.DY.Bytes}
    (hInv : XlateInvSpecB) (hr : ProtocolSetupWF r) (hS : SemReady interp r S)
    (hfit : SchedFits (callsOf evs_pre) who ok)
    (hex_pre : Explains interp r S g ss vis evs_pre)
    (hnrc_pre : ¬ ReadCollisionCli interp r S g ss evs_pre)
    (hext_kn : ∀ x ∈ ext, x.AttackerKnows (runTrace r ss))
    (hm_dec : m.decryptMsgIdx? = some msgIdx)
    (haddr : g₁.addr = g.addr)
    (hσ : ∀ i, i < (runTrace r ss).length → g₁.σ i = g.σ i)
    (hget_acc : (runTrace r (ss ++ ext.map Step.network)).getMessageSentAt msgIdx = some t_acc)
    (hncol_acc : ¬ RecvCollisionOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) t_acc) :
    ¬ ReadCollisionCli interp r S g₁ (ss ++ ext.map Step.network ++ [m]) (evs_pre ++ [.run ev]) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.not_readCollisionCliM_of_acceptsViaCli (mode := .full)
    hInv hr hS hfit hex_pre hnrc_pre hext_kn hm_dec haddr hσ hget_acc hncol_acc

@[expose] def ValidLoadStep : Step → Prop
  | .network .. | .aliceStart .. | .bobStart ..
  | .messageEncrypt .. | .messageEncryptAbort ..
  | .messageDecrypt .. | .messageDecryptSkipped ..
  | .exposeKey .. | .exposeSpqr .. | .exposeSkipped ..
  | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK .. => True
  | _ => False

@[expose] def stepToLoadMove : Step → _root_.DY.Libsignal.Composed.Refinement.Move
  | .network msg => .attackerSend msg
  | .aliceStart a b i j h => .aliceStart a b i j h 0
  | .bobStart b a kh j mh p s => .bobStart b a kh j mh p s 0
  | .messageEncrypt me st c pq => .encrypt me st c pq none
  | .messageEncryptAbort me st => .encryptAbort me st
  | .messageDecrypt me st m pq s => .decrypt me st m pq s false
  | .messageDecryptSkipped me st m sk pq s => .decryptSkipped me st m sk pq s false
  | .exposeKey me st k => .exposeKey me st k
  | .exposeSpqr me st => .exposeSpqr me st
  | .exposeSkipped sk => .exposeSkipped sk
  | .compromiseIK p st => .compromiseIK p st
  | .compromiseSPK b st => .compromiseSPK b st
  | .compromisePQSPK b st => .compromisePQSPK b st
  | .compromiseOPK b st => .compromiseOPK b st
  | _ => .reject []

theorem run_bind_pure_unit_isSome {α : Type} (m : Traceful α) (tr : ExecTrace) :
    ((m >>= fun _ => pure () : Traceful Unit).run tr).1.isSome = (m.run tr).1.isSome :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.run_bind_pure_unit_isSome m tr

theorem run_bind_pure_unit_snd {α : Type} (m : Traceful α) (tr : ExecTrace) :
    ((m >>= fun _ => pure () : Traceful Unit).run tr).2.val = (m.run tr).2.val :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.run_bind_pure_unit_snd m tr

theorem stepToLoadMove_next {s : Step} (hv : ValidLoadStep s) (tr : ExecTrace) :
    (stepToLoadMove s).next tr = s.next tr := by
  have hv' : Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.ValidLoadStep s := by cases s <;> exact hv
  have heq : stepToLoadMove s = Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.stepToLoadMove s := by
    cases s <;> rfl
  rw [heq]
  exact Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.stepToLoadMove_next hv' tr

theorem stepToLoadMove_ok {s : Step} {p : Participant} {k : Nat} {b : Bool}
    (hload : s.stateLoad? = some (p, k, b)) (tr : ExecTrace) :
    (((stepToLoadMove s).act.run tr).1.isSome = true) ↔ (s.ok tr = true) := by
  have heq : stepToLoadMove s = Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.stepToLoadMove s := by
    cases s <;> rfl
  rw [heq]
  exact Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.stepToLoadMove_ok hload tr

theorem recvRepresentations_eq_of_trace {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List _root_.DY.Libsignal.Composed.Refinement.Move}
    {tr : ExecTrace} {b : HwBytes}
    (htr : _root_.DY.Libsignal.Composed.Refinement.runTraceMoves r ms = tr) :
    _root_.DY.Libsignal.Composed.Refinement.recvRepresentations interp r S g ms b =
      recvRepresentationsOn interp S g tr b :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.recvRepresentations_eq_of_trace htr

theorem knownBaseKey_iff_of_trace {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List _root_.DY.Libsignal.Composed.Refinement.Move}
    {tr : ExecTrace} {q : PreKeyFields}
    (htr : _root_.DY.Libsignal.Composed.Refinement.runTraceMoves r ms = tr) :
    _root_.DY.Libsignal.Composed.Refinement.KnownBaseKey interp r S g ms q ↔
      KnownBaseKeyOn interp S g tr q :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.knownBaseKey_iff_of_trace htr

theorem reselectCollision_iff_of_terms {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List _root_.DY.Libsignal.Composed.Refinement.Move}
    {tr : ExecTrace} {vis : List VisEntry} {salts : List _root_.DY.Bytes} {t : _root_.DY.Bytes}
    (htr : _root_.DY.Libsignal.Composed.Refinement.runTraceMoves r ms = tr)
    (hsalts : _root_.DY.Libsignal.Composed.Refinement.honestSalts r ms = salts)
    (hpfx : prefixTerms r tr (_root_.DY.Libsignal.Composed.Refinement.runVis r ms) =
      prefixTerms r tr vis)
    (hpt : plaintextTerms (_root_.DY.Libsignal.Composed.Refinement.runVis r ms) = plaintextTerms vis) :
    _root_.DY.Libsignal.Composed.Refinement.ReselectCollision interp r S g ms t ↔
      ReselectCollisionOn interp r S g tr vis salts t :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.reselectCollision_iff_of_terms htr hsalts hpfx hpt

theorem runMoves_append_eq :
    ∀ (ms₁ ms₂ : List _root_.DY.Libsignal.Composed.Refinement.Move) (tr : ExecTrace),
      _root_.DY.Libsignal.Composed.Refinement.runMoves (ms₁ ++ ms₂) tr =
        let (tr₁, v₁) := _root_.DY.Libsignal.Composed.Refinement.runMoves ms₁ tr
        let (tr₂, v₂) := _root_.DY.Libsignal.Composed.Refinement.runMoves ms₂ tr₁
        (tr₂, v₁ ++ v₂) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.runMoves_append_eq

theorem runMoves_attackerSend_map :
    ∀ (ext : List _root_.DY.Bytes) (tr : ExecTrace),
      _root_.DY.Libsignal.Composed.Refinement.runMoves
        (ext.map _root_.DY.Libsignal.Composed.Refinement.Move.attackerSend) tr =
        (runSteps (ext.map Step.network) tr, []) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.runMoves_attackerSend_map

theorem forall₂_append_eq_length_inv {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      xs₁.length = ys₁.length →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) →
      List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.forall₂_append_eq_length_inv

theorem randTerm_inj_of_ne_zero {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {i₁ n₁ i₂ n₂ : Nat} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (h : _root_.DY.Libsignal.Composed.Refinement.randTerm i₁ n₁ =
      _root_.DY.Libsignal.Composed.Refinement.randTerm i₂ n₂) : i₁ = i₂ ∧ n₁ = n₂ :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.randTerm_inj_of_ne_zero (interp := interp) (S := S)
    hn₁ hn₂ h

@[expose] def NoTREvFrom (n : Nat) (t : ExecTrace) : Prop :=
  ∀ i, n ≤ i →
    ((t.at? i : Option (_root_.DY.ProtocolEvent.ExecEntryT
      _root_.DY.Libsignal.TripleRatchet.TREvent)) = none)

@[expose] def QuietOnNone {α : Type} (x : Traceful α) : Prop :=
  ∀ tr, (x.run tr).1 = none → NoTREvFrom tr.length (x.run tr).2.val

theorem quietOnNone_messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
    QuietOnNone (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.quietOnNone_messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx

theorem quietOnNone_messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    QuietOnNone (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped
      me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.quietOnNone_messageDecryptSkipped me stateIdx msgIdx skIdx
    pqIdx spqrMsgIdx

theorem receivedPlaintext_eq_none_of_xquietFrom {tr t : ExecTrace}
    (hq : NoTREvFrom tr.length t) :
    _root_.DY.Libsignal.Composed.Refinement.receivedPlaintext tr t = none :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.receivedPlaintext_eq_none_of_xquietFrom hq

theorem bobDoneBaseKeys_runSteps_network :
    ∀ (ext : List _root_.DY.Bytes) (tr : ExecTrace),
      _root_.DY.Libsignal.Composed.Refinement.bobDoneBaseKeys (runSteps (ext.map Step.network) tr) =
        _root_.DY.Libsignal.Composed.Refinement.bobDoneBaseKeys tr :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.bobDoneBaseKeys_runSteps_network

theorem attackerKnows_runSteps_network :
    ∀ (ext : List _root_.DY.Bytes) {tr : ExecTrace} {u : _root_.DY.Bytes},
      (∀ x ∈ ext, x.AttackerKnows tr) →
      u.AttackerKnows tr →
      u.AttackerKnows (runSteps (ext.map Step.network) tr) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.attackerKnows_runSteps_network

theorem stepsWF_network_map :
    ∀ (ext : List _root_.DY.Bytes) {tr : ExecTrace},
      (∀ x ∈ ext, x.AttackerKnows tr) →
      _root_.DY.Libsignal.Composed.Refinement.StepsWF (ext.map Step.network) tr :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.stepsWF_network_map

theorem mid_accept_take_inv {coins out pt' : HwBytes} {mid : List MachineEvent} {k : Nat}
    (hmid : mid = [] ∨ mid = [MachineEvent.rng coins])
    (hk : (mid ++ [MachineEvent.accept out])[k]? = some (MachineEvent.accept pt'))
    (hrng : ((mid ++ [MachineEvent.accept out]).take k).all
      (fun ev => _root_.DY.Libsignal.Composed.Refinement.eventKind ev ==
        _root_.DY.Libsignal.Composed.Refinement.VisEventKind.rng) = true) :
    pt' = out ∧ (mid ++ [MachineEvent.accept out]).take (k + 1) = mid ++ [MachineEvent.accept out] :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.mid_accept_take_inv hmid hk hrng

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y :=
  Symbolic.Proofs.Swarm.UA.SlotRpkPromAux.forall₂_mem_left h hx

end Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkPromAux
