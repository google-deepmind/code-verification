/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
public import Symbolic.Proofs.DyWP.TraceWP -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec

/-!
# Ghost-Prefix Frame, `VisStampsLt`, & Collision-Free Snoc Algebra (`DyWP.GhostFrame`)

Unifies the ghost-agreement, stamp-bounding, invisible-step framing, and collision-preservation
machinery previously duplicated 4–5× across `SlotInit`, `SlotSend`, `RecvPrekeyN`, `SlotRecvW`,
and `SlotRecvProm`:
1. `GammaAgreeLt` + `gamma'_eq_of_stampsLt_agree` (connecting `g₁.addr = g.addr ∧ ∀ i < ts, g₁.σ i = g.σ i`
   and arbitrary `updateFreshAt` ghost extensions to a single parametric predicate).
2. `VisStampsLt` for `stepView`, `invertEntryKg`, and `MatchesEventsAtKeygen`.
3. Universal `GammaAgreeLt` congruences for `BytesMatchEntryKeygen`, `ReadsFaithfullyKeygen`,
   `PathFaithfulAtKg`, `DrawsMatchKeygen`, `OutputsMatchKeygen`, `RunMatchesKeygen`,
   `EnvMatchesKeygen`, `MatchesEventsAtKeygen`, `StateRel`, `TRKeyShape`,
   `MemoCollisionOnKeygen`, `RecvCollisionOnKeygen`, `KyberMismatchOnKeygen`,
   `ReadCollisionKeygen`, and `ExplainsKeygen`.
4. Network-prefix & invisible-step framing (`step_network_next`, `stepsWF_map_network`,
   `attackerKnows_runSteps_map_network_iff`, `recvCollisionOnKeygen_append_networks_iff`,
   `honestSaltsOfKeygen_append_invisible`, `matchesEventsAtKeygen_append_invisible`,
   `matchesEventsAtKeygen_vis_eq_of_append_invisible`).
5. Unified `matchesEventsAtKeygen_snoc_run1` & `not_readCollisionKeygen_snoc_run1`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.GhostFrame

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  ConcretizedTerm Ghost OpaqueSymbolSemantics Step StepsWF VisByteLayout VisEntry VisEventKind
  VisKnown allFuns aliceVis concretizeAll concretizeRandom concretizeTrWire exposures gamma gamma'
  lastSent newRandoms randTerm runSteps stepView
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen EnvMatchesKeygen
  ExplainsKeygen GhostWFKeygen KeygenBoot KeygenSetup KyberMismatchOnKeygen
  MacTagForgeryOrCollisionKg MatchesEventsAtKeygen MatchesEventsKeygen MemoCollisionOnKeygen
  ModelRunWFN OutputsMatchKeygen PathFaithfulAtKg PreKeyBundleLayoutMatchesKg
  PreKeyRecvMatchesKeygen PreKeyRecvOpkMatchesKeygen PreKeyRepKg ReadCollisionKeygen
  ReadsFaithfullyKeygen RecvCollisionOnKeygen RunMatchesKeygen SendMatchesKeygen
  StepReadsCollisionOnKeygen TrialCtxKg availableStatesKeygen bobDoneBaseKeysKg
  bobDoneLrBaseKeysKg honestKeysOfKg honestSaltsOfKeygen invertEntryKg nextBobBaseKeyKg
  nextBundleIdsKg ownKeysKeygen prefixTermsKeygen preKeyRepresentationsOnKeygen
  recvRepresentationsOnKg runTraceN setupRandomsAtN setupTraceN storedSecretsKg storedStatesN
  trialTermsKg whisperTrialsKeygen
)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TRSignalMsg TRState parseTrSignalMsg trMsgKeys)
open Symbolic.Proofs.DyWP.TraceWP (
  at?_mono_of_le runSteps_reachable
)
open Symbolic.Proofs.Keygen.SlotEnv (
  TrStE lt_length_of_at?_some modelRunWFN_reachable runSteps_append runSteps_le stepIn_next
  stepIn_preCond_of step_le_next stepsWF_append_iff
)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  MemoRel MemoStampsLt PQEvEntry StampsLt StateStampsLt TRSignalMsgStampsLt TraceEntriesLt
  VisStampsLt
)

/-! ## 1. `GammaAgreeLt` & `addr`/`σ` Prefix-Agreement Bridge -/

/-- Ghosts `g` and `g'` agree on `gamma'` for every symbolic term stamped below `ts`. -/
@[expose] def GammaAgreeLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (ts : Nat) : Prop :=
  ∀ t : DY.Bytes, StampsLt interp S g ts t → gamma' interp S g' t = gamma' interp S g t

theorem gammaAgreeLt_gamma {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {t : DY.Bytes}
    (ht : StampsLt interp S g ts t) :
    gamma interp S g' t = gamma interp S g t :=
  congrArg ConcretizedTerm.bytes (hga t ht)

theorem stampsLt_of_gammaAgreeLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {t : DY.Bytes}
    (ht : StampsLt interp S g ts t) :
    StampsLt interp S g' ts t := by
  unfold StampsLt; rw [hga t ht]; exact ht

theorem visStampsLt_of_gammaAgreeLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {v : VisEntry}
    (hv : VisStampsLt interp S g ts v) :
    VisStampsLt interp S g' ts v :=
  ⟨fun t ht => stampsLt_of_gammaAgreeLt hga (hv.1 t ht),
   fun ek hek => stampsLt_of_gammaAgreeLt hga (hv.2 ek hek)⟩

private theorem gTrWire0_pp2_agree (g g₁ : Ghost) (ts : Nat) (haddr : g₁.addr = g.addr)
    (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeTrWire g) (concretizeTrWire g₁) rec1 rec2 (MemoRel ts) := by
  intro ⟨v, rk, c, pc, ct, pq, ev⟩ ih h
  dsimp only [concretizeTrWire, MemoRel] at h ⊢
  have hrk : rec2 rk = rec1 rk := ih rk (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  have hct : rec2 ct = rec1 ct := ih ct (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  have hpq : rec2 pq = rec1 pq := ih pq (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (Symbolic.Swarm.CREF.TR.FreshSigma.memoStampsLt_of_mem h (by simp))
  rw [hrk, hct, hpq, haddr]

private theorem allFuns_partialProof2_agree (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g g₁ : Ghost) (ts : Nat)
    (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i)
    (rec1 rec2 : DY.Bytes → ConcretizedTerm) (id : Fin 12) :
    DY.Bytes.PartialProof2 (allFuns interp S g id) (allFuns interp S g₁ id) rec1 rec2 (MemoRel ts) := by
  match id with
  | ⟨0, _⟩ =>
    dsimp only [allFuns, DY.Libsignal.Composed.SubF.internal]
    intro x _ h
    dsimp only [concretizeRandom, MemoRel] at h ⊢
    split
    · rfl
    · next hsz =>
      simp only [hsz, ↓reduceIte] at h
      have hlt := h x.pack x.pack (g.σ x.timestamp x.size) x (List.mem_cons_self ..) (DY.BytesView.view_pack x)
      rw [hσ x.timestamp hlt]
  | ⟨1, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩ _ _ _; rfl
  | ⟨2, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gConcat0_pp2 ts rec1 rec2
  | ⟨3, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gDhPk_pp2 interp ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gDh_pp2 interp ts rec1 rec2
  | ⟨4, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gKdf0_pp2 interp ts rec1 rec2
  | ⟨5, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gSym0_pp2 interp ts rec1 rec2
  | ⟨6, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gTrunc0_pp2 ts rec1 rec2
  | ⟨7, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.gVariant0_pp2 ts rec1 rec2
  | ⟨8, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemPk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemEncap_pp2 interp ts rec1 rec2
    | ⟨2, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemSS_pp2 interp S ts rec1 rec2
    | ⟨3, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gKemRej_pp2 S ts rec1 rec2
  | ⟨9, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gVk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSign_pp2 S ts rec1 rec2
  | ⟨10, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro id2
    match id2 with
    | ⟨0, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrInit_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendState_pp2 S ts rec1 rec2
    | ⟨2, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendKey_pp2 S ts rec1 rec2
    | ⟨3, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrSendMsg_pp2 S ts rec1 rec2
    | ⟨4, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvState_pp2 S ts rec1 rec2
    | ⟨5, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrRecvKey_pp2 S ts rec1 rec2
    | ⟨6, _⟩ => exact Symbolic.Swarm.CREF.TR.FreshSigma.gSpqrChainKey_pp2 S ts rec1 rec2
  | ⟨11, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact gTrWire0_pp2_agree g g₁ ts haddr rec1 rec2

theorem gammaAgreeLt_of_addr_sigma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    {g g₁ : Ghost} {ts : Nat} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    GammaAgreeLt interp S g g₁ ts := by
  intro b hb
  have hpf : DY.Bytes.Proof2 (concretizeAll interp S g) (concretizeAll interp S g₁) (MemoRel ts) :=
    DY.Bytes.PartialProof2.combine (allFuns_partialProof2_agree interp S g g₁ ts haddr hσ _ _)
  exact hpf.prove b hb

theorem gammaAgreeLt_rev_of_addr_sigma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    {g g₁ : Ghost} {ts : Nat} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    GammaAgreeLt interp S g₁ g ts :=
  gammaAgreeLt_of_addr_sigma interp S haddr.symm fun i hi => (hσ i hi).symm

theorem lt_of_stampsLt_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts rts n : Nat} (hn : n ≠ 0)
    (hst : StampsLt interp S g ts (randTerm rts n)) : rts < ts := by
  unfold StampsLt gamma' randTerm at hst
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hst
  dsimp only [concretizeRandom, DY.Libsignal.Composed.Refinement.node, MemoStampsLt] at hst
  split at hst
  · rename_i hzero; exact absurd hzero hn
  · exact hst _ _ _ ⟨rts, n⟩ (List.mem_singleton_self _)
      (DY.BytesView.view_pack ({ timestamp := rts, size := n } : DY.Random.Random DY.Bytes))

/-! ## 2. `VisStampsLt` for `stepView`, `invertEntryKg`, & `MatchesEventsAtKeygen` -/

private theorem opkNetOK_of_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) :
    DY.Libsignal.Composed.Refinement.OpkNetOK tr :=
  Symbolic.Swarm.COMPOSED.CompTrace.composed_reachable_induction
    DY.Libsignal.Composed.Refinement.opkNetOK_nil
    (fun msg _ _ hok =>
      DY.Libsignal.Composed.Refinement.opkNetOK_append_other hok (⟨msg⟩ : DY.Network.ExecEntryT) rfl)
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_registerIdentity
    (fun p skIdx => by
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage skIdx) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _) fun _ =>
            DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _)
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genSignedPrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genPQPrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_genOneTimePrekey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_aliceStart
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_bobStart
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageEncrypt
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageEncryptAbort
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageDecrypt
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_messageDecryptSkipped
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeKey
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeSpqr
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_exposeSkipped
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseIK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseSPK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromisePQSPK
    DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_compromiseOPK
    (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _)
    (DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_logEvent_pq _)
    (fun msgIdx => by
      unfold DY.Libsignal.PQXDH.invertDH
      refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage msgIdx) fun _ => ?_
      split
      · exact DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_sendMessage _
      · exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure)
    (fun msgIdx => by
      unfold DY.Libsignal.PQXDH.invertKEM
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage msgIdx) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.monadLiftErr _) fun _ =>
            DY.Libsignal.Composed.Refinement.OpkNetOK.preserves_sendMessage _)
    hReach

private theorem aliceDone_ek_ct_known {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {a b : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes} {ek ct : DY.Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys} {d : Nat}
    (hEv : tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  have hLog : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
    simp only [DY.Trace.getEventAt_eq_1] at hEv
    simp only [DY.Trace.EventLoggedAt_eq_1]
    rcases hat : (tr.at? d : Option PQEvEntry) with _ | ⟨⟨ev'⟩⟩
    · simp [hat] at hEv
    · simp [hat] at hEv; subst hEv; rfl
  obtain ⟨t, _, rfl, hSlot, _⟩ :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hReach).aliceDone
      a b ikA ikB spk pqpk opk ek ct keys d hLog
  obtain ⟨_, _, _, a', b', ikA', ikB', spk', pqpk', opk', ek', ct', keys', hNetEk, hNetCt, hLog'⟩ := hSlot
  rw [DY.Trace.EventLoggedAt_eq_1] at hLog hLog'
  have hEq : (some ⟨.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys'⟩ : Option PQEvEntry) =
      some ⟨.AliceDone a b ikA ikB spk pqpk opk ek ct keys⟩ := hLog'.symm.trans hLog
  injection hEq with hEntry; injection hEntry with hEvEq
  injection hEvEq with _ _ _ _ _ _ _ hEk hCt _; subst hEk; subst hCt
  exact ⟨Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetEk,
    Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNetCt⟩

private theorem pendingPreKey_known {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {stateIdx : Nat} {ek ct : DY.Bytes}
    (h : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx = some (ek, ct)) :
    ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey DY.ExecTrace.getLocalStateAt
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨pqev, hpq_mem, hi⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hpq_mem
      split at hi
      · cases hi
        split at hget
        · split at hget
          · exact aliceDone_ek_ct_known hReach hget
          · cases hget
        · cases hget
      · cases hi
  · cases h

private theorem encSendEntry_known {tr tr' : ExecTrace} (hReach : tr.Reachable reachability)
    (hle : tr ≤ tr') {stateIdx : Nat} {wrapped : Bool} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.encSendEntry tr tr' stateIdx wrapped) :
    VisKnown tr' v := by
  rcases hw : lastSent tr tr' with _ | w
  · simp [DY.Libsignal.Composed.Refinement.encSendEntry, hw] at hv
  · have hwKnown := DY.Libsignal.Composed.Refinement.lastSent_known hw
    rcases hp : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩ <;>
      cases wrapped <;> simp only [DY.Libsignal.Composed.Refinement.encSendEntry, hw, hp] at hv
    · rcases List.mem_singleton.mp hv with rfl
      intro _ t ht; rcases List.mem_singleton.mp ht with rfl; exact hwKnown
    · cases hv
    · cases hv
    · rcases List.mem_singleton.mp hv with rfl
      obtain ⟨hEk, hCt⟩ := pendingPreKey_known hReach hp
      intro _ t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact DY.Bytes.AttackerKnows_le _ _ _ hle hEk
      · exact DY.Bytes.AttackerKnows_le _ _ _ hle hCt
      · exact hwKnown

theorem stepView_known {s : Step} {tr : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisKnown (s.next tr) v := by
  have hle := step_le_next s tr
  have hopk := opkNetOK_of_reachable hReach
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx _ _ =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort _ _ =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx _ _ | .messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      by_cases hok : s.ok tr = true
      · simp only [hok, ↓reduceIte] at hown; exact hown
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hown; exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h => exact DY.Libsignal.Composed.Refinement.aliceVis_known hle hown'
    | bobStart b _ kh _ mh _ _ =>
      exact DY.Libsignal.Composed.Refinement.bobVis_known hle
        (fun t ht => DY.Bytes.AttackerKnows_le _ _ _ hle
          (DY.Libsignal.Composed.Refinement.bobOpkPk_known hopk ht)) hown'
    | messageEncrypt _ stateIdx _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact DY.Libsignal.Composed.Refinement.visKnown_of_kind
          ((DY.Libsignal.Composed.Refinement.encDraws_kind _ hdr).elim Or.inl (Or.inr ∘ Or.inl))
      · exact encSendEntry_known hReach hle hsend
    | messageEncryptAbort _ _ =>
      exact DY.Libsignal.Composed.Refinement.visKnown_of_kind
        ((DY.Libsignal.Composed.Refinement.encDraws_kind _ hown').elim Or.inl (Or.inr ∘ Or.inl))
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      exact DY.Libsignal.Composed.Refinement.decVis_known hle hown'
    | _ => cases hown'
  · exact DY.Libsignal.Composed.Refinement.exposures_known hexp

theorem visStampsLt_of_stepView {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) (hle : s.next tr ≤ T)
    (hlen : T.length ≤ ts) (htr : TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisStampsLt interp S g ts v := by
  have hlen' : (s.next tr).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle) hlen
  have hvk : VisKnown T v := (stepView_known hReach hv).mono hle
  have hobsT : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      ∀ t ∈ v.terms, StampsLt interp S g ts t :=
    fun hk t ht => Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr (hvk hk t ht)
  have hobs : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      Symbolic.Swarm.CREF.TR.FreshSigma.layoutKeys v.layout = [] → VisStampsLt interp S g ts v :=
    fun hk hl => Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms hl (hobsT hk)
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx _ _ =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort _ _ =>
          DY.Libsignal.Composed.Refinement.encDraws (newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx _ _ | .messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
          DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      by_cases hok : s.ok tr = true
      · simp only [hok, ↓reduceIte] at hown; exact hown
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hown; exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ h =>
      unfold aliceVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_aliceDraws _ _ (fun t ht => ?_) hown'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp
    | bobStart b _ kh _ mh _ _ =>
      unfold DY.Libsignal.Composed.Refinement.bobVis at hown'
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · rcases List.mem_append.mp hown' with hown' | hown'
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hown'
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hr
        · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with _ | pt
          · rw [hp] at hown'; cases hown'
          · rw [hp] at hown'; rcases List.mem_singleton.mp hown' with rfl
            refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
            rw [List.mem_singleton.mp hx]
            exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hp
    | messageEncrypt me stateIdx cl pq =>
      dsimp only at hown'
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
          (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hdr
      · unfold DY.Libsignal.Composed.Refinement.encSendEntry at hsend
        cases hw : lastSent tr ((Step.messageEncrypt me stateIdx cl pq).next tr) with
        | none => rw [hw] at hsend; cases hsend
        | some w =>
          rw [hw] at hsend
          cases hp : DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx <;> cases wrapped <;>
            simp only [hp] at hsend
          · rcases List.mem_singleton.mp hsend with rfl; exact hobs (.inl rfl) rfl
          · cases hsend
          · cases hsend
          · rcases List.mem_singleton.mp hsend with rfl; exact hobs (.inl rfl) rfl
    | messageEncryptAbort _ _ =>
      exact Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_mem_encDraws _
        (fun _ hp => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hp) hown'
    | messageDecrypt _ stateIdx msgIdx _ _ | messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
      dsimp only at hown'
      unfold DY.Libsignal.Composed.Refinement.decVis at hown'
      rcases List.mem_append.mp hown' with hown' | hown'
      · rcases List.mem_append.mp hown' with hown' | hown'
        · rcases hm : tr.getMessageSentAt msgIdx with _ | b
          · rw [hm] at hown'; cases hown'
          · rw [hm] at hown'; rcases List.mem_singleton.mp hown' with rfl
            refine ⟨hobsT (.inr (.inl rfl)), ?_⟩
            cases wrapped
            · intro _ ht; cases ht
            · exact fun ek hek => Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_sessionBaseKeys
                (DY.Trace.le_trans _ _ _ (step_le_next _ tr) hle) htr hek
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hown'
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_mem_newRandoms hlen' hr
      · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr _ with _ | pt
        · rw [hp] at hown'; cases hown'
        · rw [hp] at hown'; rcases List.mem_singleton.mp hown' with rfl
          refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms rfl fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_of_receivedPlaintext hle htr hp
    | _ => cases hown'
  · unfold exposures at hexp
    rcases List.mem_append.mp hexp with hexp | hexp
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hexp
      unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
      split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hexp
      unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
      split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl

theorem visStampsLt_of_invertEntryKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {s : Step} {tr T : ExecTrace} {layout : VisByteLayout}
    (hle : s.next tr ≤ T) (htr : TraceEntriesLt interp S g ts T)
    (hl : Symbolic.Swarm.CREF.TR.FreshSigma.layoutKeys layout = [])
    {v : VisEntry} (hv : v ∈ invertEntryKg s tr layout) :
    VisStampsLt interp S g ts v := by
  unfold invertEntryKg at hv
  cases hls : lastSent tr (s.next tr) with
  | none => rw [hls] at hv; cases hv
  | some w =>
    rw [hls] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
    subst hv
    refine Symbolic.Swarm.CREF.TR.FreshSigma.visStampsLt_of_terms hl fun t ht => ?_
    rw [List.mem_singleton.mp ht]
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr
      (DY.Bytes.AttackerKnows_le _ _ _ hle (DY.Libsignal.Composed.Refinement.lastSent_known hls))

theorem visStampsLt_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {T : ExecTrace}
    (hlen : T.length ≤ ts) (htr : TraceEntriesLt interp S g ts T)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (hReach : tr.Reachable reachability) (hwf : StepsWF ss tr) (hle_T : runSteps ss tr ≤ T)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ v ∈ vis, VisStampsLt interp S g ts v := by
  induction hm with
  | nil _ => intro _ hv; exact nomatch hv
  | @run1 _ _ tr pre s ss' ev evs' v vs _ hrm _ ih =>
    intro u hu
    rw [stepsWF_append_iff] at hwf
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := hwf
    have hReach_pre := runSteps_reachable pre hReach hwf_pre
    have hReach_next := DY.Trace.Reachable.Step s.toInput hpre_s hReach_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · have hle_s : s.next (runSteps pre tr) ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle_rest
      rw [hrm.2.2.2.2.2.2.1] at hu_v
      exact visStampsLt_of_stepView hReach_pre hle_s hlen htr hu_v
    · exact ih hReach_next hwf_ss' hle_rest u hu_vs
  | @run0 _ _ tr pre ss' _ _ _ _ _ _ ih =>
    intro u hu; rw [stepsWF_append_iff] at hwf
    exact ih (runSteps_reachable pre hReach hwf.1) hwf.2 (by simpa only [runSteps_append] using hle_T) u hu
  | @env _ _ tr pre s ss' ev _ v vs _ hem _ ih =>
    intro u hu; rw [stepsWF_append_iff] at hwf
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := hwf
    have hReach_pre := runSteps_reachable pre hReach hwf_pre
    have hReach_next := DY.Trace.Reachable.Step s.toInput hpre_s hReach_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · have hle_s : s.next (runSteps pre tr) ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle_rest
      cases ev with
      | leak _ _ =>
        obtain ⟨_, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hu_v
        exact visStampsLt_of_stepView hReach_pre hle_s hlen htr hu_v
      | breakDH | breakKEM => obtain ⟨_, hv_eq⟩ := hem; rw [hv_eq] at hu_v; cases hu_v
      | invertDH _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hu_v
        exact visStampsLt_of_invertEntryKg hle_s htr rfl hu_v
      | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hu_v
        exact visStampsLt_of_invertEntryKg hle_s htr rfl hu_v
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih hReach_next hwf_ss' hle_rest u hu_vs
  | clear _ ih => exact ih hReach hwf hle_T

/-! ## 3. Universal `GammaAgreeLt` Congruences -/

private theorem preKeyBundleLayoutMatchesKg_congr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyBundleLayoutMatchesKg interp S g' b terms ↔ PreKeyBundleLayoutMatchesKg interp S g b terms := by
  match terms with
  | [spk, spkSig, pqpk, pqpkSig] =>
    simp only [PreKeyBundleLayoutMatchesKg,
      DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)), gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)), gammaAgreeLt_gamma hga (hv pqpkSig (by simp))]
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    simp only [PreKeyBundleLayoutMatchesKg,
      DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
      gammaAgreeLt_gamma hga (hv spk (by simp)), gammaAgreeLt_gamma hga (hv spkSig (by simp)),
      gammaAgreeLt_gamma hga (hv pqpk (by simp)), gammaAgreeLt_gamma hga (hv pqpkSig (by simp)),
      gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem sendMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {initIds : Option BundlePreKeyIdsKg} {b : HwBytes} {terms : List DY.Bytes}
    (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    SendMatchesKeygen interp ks S g' initIds b terms ↔ SendMatchesKeygen interp ks S g initIds b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [SendMatchesKeygen, gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)), gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyRecvMatchesKeygen interp ks S g' b terms ↔ PreKeyRecvMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [PreKeyRecvMatchesKeygen, gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)), gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem preKeyRecvOpkMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyRecvOpkMatchesKeygen interp ks S g' b terms ↔ PreKeyRecvOpkMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] => exact and_congr_left fun _ => preKeyRecvMatchesKeygen_congr hga hv
  | [ek, ct, msg, opk] =>
    refine and_congr (preKeyRecvMatchesKeygen_congr hga fun t ht =>
      hv t (by simp at ht; rcases ht with rfl | rfl | rfl <;> simp)) ?_
    simp only [gammaAgreeLt_gamma hga (hv opk (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem bytesMatchEntryKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {k : VisEventKind} {b : HwBytes} {v : VisEntry} {initIds : Option BundlePreKeyIdsKg}
    (hv : VisStampsLt interp S g ts v) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g' k b v initIds ↔
      BytesMatchEntryKeygen interp kemKeyGen ks S g k b v initIds := by
  have hmap : v.terms.map (gamma interp S g') = v.terms.map (gamma interp S g) :=
    List.map_congr_left fun t ht => gammaAgreeLt_gamma hga (hv.1 t ht)
  have hkeys := hv.2; have hv1 := hv.1
  unfold BytesMatchEntryKeygen; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | bundle => exact preKeyBundleLayoutMatchesKg_congr hga hv1
  | preKeySend => exact sendMatchesKeygen_congr hga hv1
  | preKeyRecv => exact preKeyRecvOpkMatchesKeygen_congr hga hv1
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun p => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    refine and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (hkeys ek hek)]
  | fresh _ | unconstrained => rfl
  | kyberCoin _ =>
    apply and_congr_right; intro _
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | leakPq pq =>
    cases pq with
    | false =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    | true =>
      refine exists_congr fun t => and_congr_right fun ht => ?_
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | leakRecord =>
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]

theorem recvRepresentationsOnKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr) {b : HwBytes} {t : DY.Bytes} :
    t ∈ recvRepresentationsOnKg interp S g' tr b ↔ t ∈ recvRepresentationsOnKg interp S g tr b := by
  constructor <;> intro ht
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [← gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [← gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [← gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [← gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [← gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [← gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩
  · have ht_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr ht.1
    refine ⟨ht.1, by rw [gammaAgreeLt_gamma hga ht_lt]; exact ht.2.1, ht.2.2.1, fun msg hparse => ?_⟩
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt, hpq_lt⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse
    have hmsg := ht.2.2.2 msg hparse
    refine ⟨by rw [gammaAgreeLt_gamma hga hw_lt]; exact hmsg.1,
      by rw [gammaAgreeLt_gamma hga hm_lt]; exact hmsg.2.1, hmsg.2.2.1, fun sm hsm => ?_⟩
    have hsm' := hmsg.2.2.2 sm hsm
    exact ⟨by rw [gammaAgreeLt_gamma hga hct_lt]; exact hsm'.1,
      by rw [gammaAgreeLt_gamma hga hrk_lt]; exact hsm'.2.1,
      by rw [gammaAgreeLt_gamma hga hpq_lt]; exact hsm'.2.2.1, hsm'.2.2.2⟩

theorem preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {x : PreKeyRepKg} :
    x ∈ preKeyRepresentationsOnKeygen interp ks S g' tr b ↔
      x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b := by
  constructor <;> intro hx
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg], StampsLt interp S g ts u := fun u hu => by
      simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mp hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse, by rwa [← gammaAgreeLt_gamma hga hw_lt], by rwa [← gammaAgreeLt_gamma hga hm_lt],
      hspqr, by rwa [← gammaAgreeLt_gamma hga hct_lt'], by rwa [← gammaAgreeLt_gamma hga hrk_lt],
      by rwa [← gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩
  · have hek_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.1
    have hct_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
    have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg], StampsLt interp S g ts u := fun u hu => by
      simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    refine ⟨hx.1, hx.2.1, hx.2.2.1, (preKeyRecvMatchesKeygen_congr hga hv_list).mpr hx.2.2.2.1, ?_⟩
    obtain ⟨p, hpw, msg, hparse, hw, hmac, hspqr, hct, hrk, hpq, hcnt, hver⟩ := hx.2.2.2.2
    obtain ⟨hw_lt, hm_lt, hrk_lt, hct_lt', hpq_lt⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg hmsg_lt hparse
    exact ⟨p, hpw, msg, hparse, by rwa [gammaAgreeLt_gamma hga hw_lt], by rwa [gammaAgreeLt_gamma hga hm_lt],
      hspqr, by rwa [gammaAgreeLt_gamma hga hct_lt'], by rwa [gammaAgreeLt_gamma hga hrk_lt],
      by rwa [gammaAgreeLt_gamma hga hpq_lt], hcnt, hver⟩

theorem stampsLt_bobDoneBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {ek : DY.Bytes} (hek : ek ∈ bobDoneBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  unfold bobDoneBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek; simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm; cases ev <;> simp at hfm; subst hfm
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

theorem stampsLt_bobDoneLrBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {ek : DY.Bytes} (hek : ek ∈ bobDoneLrBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  unfold bobDoneLrBaseKeysKg at hek
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek; simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option PQEvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [hat] at hfm; cases hfm
  · rw [hat] at hfm; cases ev <;> simp at hfm; rcases hfm with ⟨_, rfl⟩
    exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqev htr hat

theorem readsFaithfullyKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {v : VisEntry} {b : HwBytes} :
    ReadsFaithfullyKeygen interp ks S g' tr v b ↔ ReadsFaithfullyKeygen interp ks S g tr v b := by
  unfold ReadsFaithfullyKeygen
  cases v.layout with
  | whisper =>
    cases v.terms with
    | cons t ts' => cases ts' with | nil => (cases b <;> [exact Iff.rfl; exact recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr]) | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyInner _ =>
    cases v.terms with
    | cons t ts' => cases ts' with | nil => exact forall_congr' fun _ => imp_congr_right fun _ => recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr | cons _ _ => exact Iff.rfl
    | nil => exact Iff.rfl
  | preKeyRecv =>
    cases v.terms with
    | cons _ ts1 => cases ts1 with | cons _ ts2 => (cases ts2 with | cons _ _ => exact preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr | nil => exact Iff.rfl) | nil => exact Iff.rfl
    | nil => exact Iff.rfl
  | _ => exact Iff.rfl

theorem pathFaithfulAtKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {bobBk : Option HwBytes} {s : Step} {b : HwBytes} :
    PathFaithfulAtKg interp ks S g' tr bobBk s b ↔ PathFaithfulAtKg interp ks S g tr bobBk s b := by
  unfold PathFaithfulAtKg
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  cases s <;> dsimp only <;> try exact Iff.rfl
  · refine and_congr_right fun _ => and_congr_left fun _ => ?_
    unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg
    cases p.kyberPreKeyId with
    | none => exact Iff.rfl
    | some kid =>
      dsimp only; split_ifs
      · refine forall_congr' fun ek => imp_congr_right fun hek => ?_
        rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneLrBaseKeysKg htr hek)]
      · exact Iff.rfl
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]
  · refine and_congr_right fun _ => exists_congr fun ek => and_congr_right fun hek => ?_
    rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)]

theorem drawsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {drs : List VisEntry} {coins : HwBytes} (hv : ∀ v ∈ drs, VisStampsLt interp S g ts v) :
    DrawsMatchKeygen interp kemKeyGen ks S g' drs coins ↔
      DrawsMatchKeygen interp kemKeyGen ks S g drs coins := by
  have hfa : ∀ (ps : List HwBytes) (vs : List VisEntry), (∀ v ∈ vs, VisStampsLt interp S g ts v) →
      (List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g' .rng p v) ps vs ↔
        List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g .rng p v) ps vs) := by
    intro ps; induction ps with
    | nil => intro vs _; cases vs <;> simp
    | cons p ps ih =>
      intro vs hvs; cases vs with
      | nil => simp
      | cons v vs =>
        simp only [List.forall₂_cons]
        exact and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvs v List.mem_cons_self))
          (ih vs fun u hu => hvs u (List.mem_cons_of_mem _ hu))
  unfold DrawsMatchKeygen
  exact exists_congr fun pieces => and_congr_right fun _ => and_congr_right fun _ => hfa pieces drs hv

theorem outputsMatchKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {ev : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIdsKg}
    (hv : ∀ v ∈ outs, VisStampsLt interp S g ts v) :
    OutputsMatchKeygen interp kemKeyGen ks S g' ev outs initIds ↔
      OutputsMatchKeygen interp kemKeyGen ks S g ev outs initIds := by
  unfold OutputsMatchKeygen
  cases ev.exit with
  | none => exact Iff.rfl
  | some p =>
    cases p with
    | mk code out =>
      cases code with
      | succ _ => exact Iff.rfl
      | zero =>
        cases ev.cmd <;> try exact Iff.rfl
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))
        · refine exists_congr fun v => and_congr_right fun h => ?_
          exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hv v (by simp [h]))

theorem runMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : RunEvent} {vis : List VisEntry}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr s ev vis initIds bobBk ↔
      RunMatchesKeygen interp kemKeyGen ks S g tr s ev vis initIds bobBk := by
  unfold RunMatchesKeygen
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun inp => exists_congr fun drs =>
    exists_congr fun outs => and_congr_right fun hveq => ?_
  exact and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis inp (by simp [hveq])))
    (and_congr (drawsMatchKeygen_congr_of_visStampsLt hga fun v hv => hvis v (by simp [hveq, hv]))
      (and_congr (outputsMatchKeygen_congr_of_visStampsLt hga fun v hv => hvis v (by simp [hveq, hv]))
        (and_congr (readsFaithfullyKeygen_congr_of_traceEntriesLt hga htr)
          (pathFaithfulAtKg_congr_of_traceEntriesLt hga htr))))

theorem envMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    EnvMatchesKeygen interp kemKeyGen ks S g' tr s ev vis ↔
      EnvMatchesKeygen interp kemKeyGen ks S g tr s ev vis := by
  unfold EnvMatchesKeygen
  cases ev with
  | leak _ _ =>
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun v => and_congr_right fun h => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [h]))
  | breakDH | breakKEM | registerCorrupt _ _ => exact Iff.rfl
  | invertDH _ _ | invertKEM _ _ =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact gammaAgreeLt_gamma hga (Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at)
    rw [hmap]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => ?_
    exact bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))

theorem matchesEventsAtKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      TraceEntriesLt interp S g ts (runSteps ss tr) →
      (∀ v ∈ vis, VisStampsLt interp S g ts v) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g' initIds bobBk tr ss evs vis
  | _, _, _, _, _, _, _, _, .nil hinv => .nil hinv
  | _, _, tr, _, _, _, htr_end, hvis, .run1 hpre hrm hrest => by
    rename_i pre s ss' ev evs' v vs
    have htr_pre : TraceEntriesLt interp S g ts (runSteps pre tr) :=
      Symbolic.Swarm.CREF.g2s_tel_of_le (by
        rw [runSteps_append]; exact DY.Trace.le_trans _ _ _ (step_le_next s _) (runSteps_le ss' _)) htr_end
    have htr_rest : TraceEntriesLt interp S g ts (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append, runSteps] using htr_end
    exact .run1 hpre ((runMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hrm)
      (matchesEventsAtKeygen_congr_of_stampsLt hga htr_rest
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, tr, _, _, _, htr_end, hvis, .run0 hpre hrej hrest =>
    .run0 hpre hrej (matchesEventsAtKeygen_congr_of_stampsLt hga
      (by simpa only [runSteps_append] using htr_end) hvis hrest)
  | _, _, tr, _, _, _, htr_end, hvis, .env hpre hem hrest => by
    rename_i pre s ss' ev evs' v vs
    have htr_pre : TraceEntriesLt interp S g ts (runSteps pre tr) :=
      Symbolic.Swarm.CREF.g2s_tel_of_le (by
        rw [runSteps_append]; exact DY.Trace.le_trans _ _ _ (step_le_next s _) (runSteps_le ss' _)) htr_end
    have htr_rest : TraceEntriesLt interp S g ts (runSteps ss' (s.next (runSteps pre tr))) := by
      simpa only [runSteps_append, runSteps] using htr_end
    exact .env hpre ((envMatchesKeygen_congr_of_stampsLt hga htr_pre fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hem)
      (matchesEventsAtKeygen_congr_of_stampsLt hga htr_rest
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, _, _, _, _, htr_end, hvis, .clear hrest =>
    .clear (matchesEventsAtKeygen_congr_of_stampsLt hga htr_end hvis hrest)

theorem stateRel_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {st : TRState} {rec : DY.Libsignal.Rust.RecordRec}
    (hst : StateStampsLt interp S g ts st) (hrel : StateRel interp S g st rec) :
    StateRel interp S g' st rec := by
  refine ⟨hrel.1, hrel.2.trans ?_⟩
  unfold Symbolic.Swarm.CREF.TR.sessionOf
  have hrc : st.recv.map (fun c =>
      ({ senderRatchetKey := Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g c.ratchetKey)
         senderRatchetKeyPrivate := []
         chainKey := some (c.index.toBitVec, gamma interp S g c.chainKey)
         messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) =
      st.recv.map (fun c =>
      ({ senderRatchetKey := Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g' c.ratchetKey)
         senderRatchetKeyPrivate := []
         chainKey := some (c.index.toBitVec, gamma interp S g' c.chainKey)
         messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) :=
    List.map_congr_left fun c hc => by
      obtain ⟨hrk, hck⟩ := hst.2.2.2.2.2.2 c hc
      rw [gammaAgreeLt_gamma hga hrk, gammaAgreeLt_gamma hga hck]
  simp only [gammaAgreeLt_gamma hga hst.1, gammaAgreeLt_gamma hga hst.2.1,
    gammaAgreeLt_gamma hga hst.2.2.1, gammaAgreeLt_gamma hga hst.2.2.2.1,
    gammaAgreeLt_gamma hga hst.2.2.2.2.1, gammaAgreeLt_gamma hga hst.2.2.2.2.2.1, hrc]

theorem trKeyShape_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {st : TRState}
    (hst : StateStampsLt interp S g ts st) (hks : TRKeyShape interp S g st) :
    TRKeyShape interp S g' st where
  dhs_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.1]; exact hks.dhs_len
  cks_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.2.1]; exact hks.cks_len
  myIk_ser := by rw [gammaAgreeLt_gamma hga hst.1]; exact hks.myIk_ser
  peerIk_ser := by rw [gammaAgreeLt_gamma hga hst.2.1]; exact hks.peerIk_ser

/-! ### `ReadCollisionKeygen` & `ExplainsKeygen` Congruence -/

theorem stampsLt_honestKeysOfKg : ∀ (ss : List Step) (tr : ExecTrace) (u : DY.Bytes),
    u ∈ honestKeysOfKg tr ss → ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [honestKeysOfKg] at hu
  | s :: ss, tr, u, hu => by
    unfold honestKeysOfKg at hu
    rcases List.mem_append.mp hu with hu | hu
    · cases s with
      | messageEncrypt me si cl pq =>
        unfold Step.publishedSpqrKey? at hu; dsimp only at hu
        split_ifs at hu
        · cases hu
        · exact ⟨DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr,
            Symbolic.Swarm.CREF.cbadG2_getMessageSentAt_le (runSteps_le ss _) (Option.mem_toList.mp hu)⟩
      | _ => simp [Step.publishedSpqrKey?] at hu
    · exact stampsLt_honestKeysOfKg ss (s.next tr) u hu

theorem stampsLt_honestSaltsOfKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {ss : List Step}
    (htr : TraceEntriesLt interp S g ts (runTraceN ks ss)) :
    ∀ s ∈ honestSaltsOfKeygen ks ss, StampsLt interp S g ts s := by
  intro s hs; unfold honestSaltsOfKeygen at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_zeroKey interp S g ts
  · obtain ⟨k, hk⟩ := stampsLt_honestKeysOfKg ss (setupTraceN ks) s hs
    exact Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

theorem stateStampsLt_availableStatesKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {st : TRState} (hst : st ∈ availableStatesKeygen ks tr) :
    StateStampsLt interp S g ts st := by
  unfold availableStatesKeygen at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  unfold storedStatesN DY.ExecTrace.getLocalStateAt at hls
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls; simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he; exact Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat

private theorem stampsLt_ownKeysKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) (st : TRState) {msg : TRSignalMsg}
    (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    ∀ k ∈ ownKeysKeygen ks tr st msg, StampsLt interp S g ts k := by
  intro k hk; unfold ownKeysKeygen at hk
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hk
  have hst'' := stateStampsLt_availableStatesKeygen htr (List.mem_filter.mp hst').1
  exact (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_spqrRecvKey_pack interp S g ts _).mpr
    ⟨hst''.2.2.2.2.2.1, hmsg.2.2.2.2⟩

private theorem stampsLt_whisperTrialsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {msg : TRSignalMsg}
    (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
      StampsLt interp S g ts ctx.peerIk ∧ StampsLt interp S g ts ctx.myIk ∧
      (∀ u ∈ ctx.extra, StampsLt interp S g ts u) ∧
      (∀ k ∈ ctx.ownSalts, StampsLt interp S g ts k) ∧
      (∀ seed, ctx.seed? = some seed → StampsLt interp S g ts seed) := by
  intro ctx hctx; unfold whisperTrialsKeygen at hctx
  split_ifs at hctx with hver
  · obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    have hown := stampsLt_ownKeysKeygen (ks := ks) htr st hmsg
    rcases List.mem_append.mp hctx_st with hchain | hskip
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hchain
      have hc_lt : Symbolic.Swarm.CREF.TR.FreshSigma.ChainStampsLt interp S g ts c := by
        rcases List.mem_append.mp hc_mem with hc1 | hc2
        · exact hst.2.2.2.2.2.2 c (List.mem_filter.mp hc1).1
        · cases hfr : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with
          | some _ => rw [hfr] at hc2; simp at hc2
          | none =>
            rw [hfr] at hc2
            cases hhs : DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState msg.ratchetKey with
            | none => rw [hhs] at hc2; simp at hc2
            | some p =>
              rw [hhs] at hc2; have rfl_c : c = p.2 := List.mem_singleton.mp hc2; subst rfl_c
              unfold DY.Libsignal.TripleRatchet.recvHalfStep at hhs
              split at hhs
              · cases hhs
              · injection hhs with hp; subst hp
                exact ⟨hmsg.2.2.1, (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_createChain hst.2.2.1 hmsg.2.2.1 hst.2.2.2.1).2⟩
      cases hcm : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with
      | none =>
        refine ⟨hst.2.1, hst.1, (fun u hu => by simp at hu; subst hu; exact hc_lt.2),
          (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        obtain ⟨hseed, hc'⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_consumeMessageKey hc_lt hcm
        refine ⟨hst.2.1, hst.1, ?_, hown, (fun s hs => by injection hs with hs'; exact hs' ▸ hseed)⟩
        intro u hu; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hsk
        · exact hc_lt.2
        · exact hc'.2
        · exact Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedSeeds hc_lt u hsk
    · obtain ⟨i, hi_mem, hfm⟩ := List.mem_filterMap.mp hskip
      cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rw [hge] at hfm; cases hfm
      | some ev =>
        rw [hge] at hfm
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          dsimp only at hfm
          split_ifs at hfm with hcond hsi
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), hown, (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
          · injection hfm with hctx_eq; subst hctx_eq
            have hsk := Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n seed rIdx src (List.mem_range.mp hi_mem) hge
            exact ⟨hst.2.1, hst.1, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun s' hs' => by injection hs' with hs''; exact hs'' ▸ hsk.1)⟩
        | _ => cases hfm
  · cases hctx

private theorem whisperTrialsKeygen_eq_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {msg : TRSignalMsg}
    (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    whisperTrialsKeygen interp ks S g' tr msg = whisperTrialsKeygen interp ks S g tr msg := by
  unfold whisperTrialsKeygen; split_ifs
  · refine List.flatMap_congr fun st hst_mem => ?_
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    refine congrArg₂ (· ++ ·) (congrArg (List.map _) (congrArg (· ++ _) ?_)) ?_
    · refine List.filter_congr fun c hc => ?_
      simp only [gammaAgreeLt_gamma hga (hst.2.2.2.2.2.2 c hc).1, gammaAgreeLt_gamma hga hmsg.2.2.1]
    · refine List.filterMap_congr fun i hi => ?_
      cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          have hpk := (Symbolic.Swarm.CREF.cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n seed rIdx src (List.mem_range.mp hi) hge).2
          simp only [gammaAgreeLt_gamma hga hpk, gammaAgreeLt_gamma hga hmsg.2.2.1]
        | _ => rfl
  · rfl

theorem stampsLt_prefixTermsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {vis : List VisEntry} (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts tr) (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    ∀ t ∈ prefixTermsKeygen ks tr vis, StampsLt interp S g ts t := by
  have hhs := Symbolic.Swarm.CREF.g2s_inv_of_reachable interp S g hreach ts hlen htr
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  intro t ht
  unfold prefixTermsKeygen DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen
    DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
  rcases ht with ((⟨v, ⟨hv, _⟩, ht⟩ | ⟨ls, hls, rfl⟩) | hsec) | ⟨v, ⟨hv, _⟩, ht⟩
  · exact (hvis v hv).1 t ht
  · unfold storedStatesN DY.ExecTrace.getLocalStateAt at hls
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hls; simp only [Option.map_eq_some_iff] at hfm
    obtain ⟨e, hat, rfl⟩ := hfm
    have hst := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_st htr hat
    obtain ⟨_, _, ⟨doneIdx, _, hev, _⟩, _⟩ := horig.storedOK e.st.participant e.st.state j hat
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_tr interp S g e.st hst (hhs _ doneIdx hev)
  · unfold storedSecretsKg DY.ExecTrace.getLocalStateAt at hsec
    obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hsec; simp only [Option.map_eq_some_iff] at hfm
    obtain ⟨ls, ⟨e, hat, rfl⟩, rfl⟩ := hfm
    exact Symbolic.Swarm.CREF.g2s_stampsLt_serialize_pq interp S g e.st
      (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_at?_pqst htr hat)
  · exact (hvis v hv).1 t ht

theorem memoCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hpre : ∀ t ∈ prefixTermsKeygen ks tr vis, StampsLt interp S g ts t)
    (hnew : ∀ t ∈ newTerms, StampsLt interp S g ts t) :
    MemoCollisionOnKeygen interp ks S g' known tr vis newTerms newPts ↔
      MemoCollisionOnKeygen interp ks S g known tr vis newTerms newPts := by
  have hm : ∀ L : List DY.Bytes, (∀ t ∈ L, StampsLt interp S g ts t) →
      L.flatMap (fun t => (gamma' interp S g' t).memo) =
        L.flatMap (fun t => (gamma' interp S g t).memo) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro hL; simp only [List.flatMap_cons, hga a (hL a List.mem_cons_self),
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
  unfold MemoCollisionOnKeygen; simp only [hm _ hnew, hm _ hpre]

private theorem stampsLt_trialTermsKg {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    {salts : List DY.Bytes} {msg : TRSignalMsg} (htr : TraceEntriesLt interp S g ts tr)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s) (hmsg : TRSignalMsgStampsLt interp S g ts msg)
    {ctx : TrialCtxKg} (hctx : ctx ∈ whisperTrialsKeygen interp ks S g tr msg) :
    ∀ u ∈ trialTermsKg salts msg ctx, StampsLt interp S g ts u := by
  obtain ⟨hpeer, hmy, hextra, _, hseed⟩ := stampsLt_whisperTrialsKeygen htr hmsg ctx hctx
  intro u hu; unfold trialTermsKg at hu
  rcases List.mem_append.mp hu with he | hs
  · exact hextra u he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hs; cases hs
    | some seed =>
      rw [hsd] at hs; obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hs
      exact Symbolic.Swarm.CREF.cbadG2_stampsLt_saltTerms hpeer hmy hmsg (hseed seed hsd) (hsalts salt hsalt) u hu_salt

private theorem macTagForgeryOrCollisionKg_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} {salts : List DY.Bytes}
    (htr : TraceEntriesLt interp S g ts tr) (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s)
    {msg : TRSignalMsg} (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    MacTagForgeryOrCollisionKg interp S g' (fun u => u.AttackerKnows tr) salts msg
        (whisperTrialsKeygen interp ks S g' tr msg) ↔
      MacTagForgeryOrCollisionKg interp S g (fun u => u.AttackerKnows tr) salts msg
        (whisperTrialsKeygen interp ks S g tr msg) := by
  rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg]
  have hwt := stampsLt_whisperTrialsKeygen (ks := ks) htr hmsg
  have hmac_eq := gammaAgreeLt_gamma hga hmsg.2.1
  have hwire_eq := gammaAgreeLt_gamma hga hmsg.1
  have hmk_eq : ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
      ∀ seed, ctx.seed? = some seed → ∀ s ∈ ctx.ownSalts ++ salts,
        let mk := trMsgKeys s seed
        gamma interp S g' mk.cipherKey = gamma interp S g mk.cipherKey ∧
        gamma interp S g' mk.macKey = gamma interp S g mk.macKey ∧
        gamma interp S g' mk.iv = gamma interp S g mk.iv ∧
        gamma interp S g' (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
          gamma interp S g (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) := by
    intro ctx hctx seed hseed s hs
    have htr_c := hwt ctx hctx
    have hs_lt : StampsLt interp S g ts s := (List.mem_append.mp hs).elim (htr_c.2.2.2.1 s) (hsalts s)
    obtain ⟨hc, hm, hi⟩ := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_trMsgKeys hs_lt (htr_c.2.2.2.2 seed hseed)
    exact ⟨gammaAgreeLt_gamma hga hc, gammaAgreeLt_gamma hga hm, gammaAgreeLt_gamma hga hi,
      gammaAgreeLt_gamma hga (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_computeMac hm htr_c.1 htr_c.2.1 hmsg.1)⟩
  unfold MacTagForgeryOrCollisionKg DY.Libsignal.Composed.Refinement.Keygen.UnknownSeedMacGuessKg
    DY.Libsignal.Composed.Refinement.Keygen.TruncatedMacSeedCollisionKg
  apply or_congr
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk); dsimp only
    rw [hk_eq.2.2.2, hmac_eq, hk_eq.1, hk_eq.2.1, hk_eq.2.2.1]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun salt => imp_congr_right fun hsalt => ?_
    have hs_eq := hmk_eq ctx hctx seed hseed salt (List.mem_append_right _ hsalt)
    rw [hs_eq.1, hs_eq.2.1, hs_eq.2.2.1]
  · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
      and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
    have hk_eq := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk); dsimp only
    rw [hk_eq.2.2.2, hmac_eq]
    refine and_congr_right fun _ => exists_congr fun ctx₀ => and_congr_right fun hctx₀ =>
      exists_congr fun seed₀ => and_congr_right fun hseed₀ => ?_
    rw [gammaAgreeLt_gamma hga ((hwt ctx hctx).2.2.2.2 seed hseed),
        gammaAgreeLt_gamma hga ((hwt ctx₀ hctx₀).2.2.2.2 seed₀ hseed₀)]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · refine exists_congr fun salt₀ => and_congr_right fun hsalt₀ => ?_
      rw [(hmk_eq ctx₀ hctx₀ seed₀ hseed₀ salt₀ hsalt₀).2.2.2]
    · refine exists_congr fun peerIk₀ => exists_congr fun myIk₀ => exists_congr fun salt₀ =>
        exists_congr fun w => and_congr_right fun hterm => ?_
      have hw_lt : StampsLt interp S g ts w := by
        have hm_lt := hmsg.2.1; rw [hterm] at hm_lt
        exact Symbolic.Swarm.CREF.stampsLt_wire_of_computeMac hm_lt
      rw [gammaAgreeLt_gamma hga hw_lt, hwire_eq]

theorem recvCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} {vis : List VisEntry}
    {salts : List DY.Bytes} {t : DY.Bytes}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts tr) (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s) (ht_lt : StampsLt interp S g ts t) :
    RecvCollisionOnKeygen interp ks S g' tr vis salts t ↔
      RecvCollisionOnKeygen interp ks S g tr vis salts t := by
  have hpre_lt := stampsLt_prefixTermsKeygen (ks := ks) hreach hlen htr hvis
  unfold RecvCollisionOnKeygen
  cases hp : parseTrSignalMsg t with
  | none =>
    exact memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt
      fun u hu => by simp at hu; subst hu; exact ht_lt
  | some msg =>
    dsimp only
    have hmsg_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg ht_lt hp
    rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg_lt]
    refine or_congr (memoCollisionOnKeygen_congr_of_gammaAgree hga hpre_lt fun u hu => ?_) ?_
    · rcases List.mem_cons.mp hu with rfl | hu_flat
      · exact ht_lt
      · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
        exact stampsLt_trialTermsKg htr hsalts hmsg_lt hctx u hu_ctx
    · have hmac := macTagForgeryOrCollisionKg_congr_of_gammaAgree (ks := ks) hga htr hsalts hmsg_lt
      rwa [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg_lt] at hmac

theorem kyberMismatchOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {p : DY.Libsignal.PQXDH.Refinement.PreKeyFields} {x : PreKeyRepKg}
    (hct_lt : StampsLt interp S g ts x.ct) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g' p x ↔
      KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  unfold KyberMismatchOnKeygen
  refine exists_congr fun kid => exists_congr fun pqskTerm => exists_congr fun seed =>
    exists_congr fun eTerm => exists_congr fun ct => exists_congr fun ss =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hct_eq => ?_
  have he_lt : StampsLt interp S g ts eTerm :=
    ((Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_kemEncap_pack interp S g ts ⟨_, eTerm⟩).mp (hct_eq ▸ hct_lt)).2
  rw [gammaAgreeLt_gamma hga he_lt]

theorem readCollisionKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) (hga_rev : GammaAgreeLt interp S g' g ts)
    {ss : List Step} {evs : List CliEventKg} (hmw : ModelRunWFN ks ss)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (htr : TraceEntriesLt interp S g ts (runTraceN ks ss))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁', hcol'⟩
  have hwf_all := hmw.2.2.1
  rw [hss, stepsWF_append_iff] at hwf_all
  have hreach1 : (runTraceN ks ss₁).Reachable reachability :=
    runSteps_reachable ss₁ hmw.2.1 hwf_all.1
  have hle_tr1 : runTraceN ks ss₁ ≤ runTraceN ks ss := by
    rw [hss]; unfold runTraceN; rw [runSteps_append]; exact runSteps_le _ _
  have hlen1 : (runTraceN ks ss₁).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle_tr1) hlen
  have htr1 : TraceEntriesLt interp S g ts (runTraceN ks ss₁) :=
    Symbolic.Swarm.CREF.g2s_tel_of_le hle_tr1 htr
  have htr1' : TraceEntriesLt interp S g' ts (runTraceN ks ss₁) :=
    Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g' ts hreach1 hlen1
  have hvis1' : ∀ v ∈ vis₁, VisStampsLt interp S g' ts v :=
    visStampsLt_of_matchesEventsAtKeygen hlen1 htr1' hmw.2.1 hwf_all.1 (DY.Trace.le_refl _) hm₁'
  have hvis1 : ∀ v ∈ vis₁, VisStampsLt interp S g ts v := fun v hv =>
    visStampsLt_of_gammaAgreeLt hga_rev (hvis1' v hv)
  have hm₁ : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁ :=
    matchesEventsAtKeygen_congr_of_stampsLt hga_rev htr1' hvis1' hm₁'
  have hcol : StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (honestSaltsOfKeygen ks ss₁) ev.input m := by
    cases m with
    | bobStart _ _ _ _ mh _ _ =>
      obtain ⟨p, ek, ct, msg, hpw, hek, hct, hmsg, hkm⟩ := hcol'
      have hct_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hct
      exact ⟨p, ek, ct, msg, hpw, hek, hct, hmsg, (kyberMismatchOnKeygen_congr_of_gammaAgree hga hct_lt).mp hkm⟩
    | messageDecrypt _ _ msgIdx _ _ | messageDecryptSkipped _ _ msgIdx _ _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      have ht_lt := Symbolic.Swarm.CREF.cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent
      exact ⟨b, t, hrb, hsent,
        (recvCollisionOnKeygen_congr_of_gammaAgree hga hreach1 hlen1 htr1 hvis1
          (stampsLt_honestSaltsOfKeygen htr1) ht_lt).mp hrc'⟩
    | _ => exact False.elim hcol'
  exact hnrc ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩

theorem explainsKeygen_of_agree_stampsLt
    {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEventKg} {ts : Nat}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    ExplainsKeygen interp kemKeyGen ks kb S g₁ ss vis evs := by
  have hreach := modelRunWFN_reachable hE.2.2.2.1
  have htr := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp S g ts hreach hlen
  have hvis_lt := visStampsLt_of_matchesEventsAtKeygen hlen htr hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
    (DY.Trace.le_refl _) hE.2.2.2.2
  have hga := gammaAgreeLt_of_addr_sigma interp S haddr hσ
  refine ⟨hE.1, ⟨fun p hp => ?_, hE.2.1.2⟩, ⟨fun v hv hkind rts n hn hr => ?_, ?_, ?_⟩,
    hE.2.2.2.1, matchesEventsAtKeygen_congr_of_stampsLt hga htr hvis_lt hE.2.2.2.2⟩
  · have hlt_setup : p.1 < (setupTraceN ks).length := by
      unfold setupRandomsAtN DY.Libsignal.Composed.Refinement.newIndices at hp
      obtain ⟨j, hj_mem, hj⟩ := List.mem_filterMap.mp hp
      have hj_lt : j < (setupTraceN ks).length := by
        simpa [DY.Trace.length_eq_1] using List.mem_range'_1.mp hj_mem
      cases hat : ((setupTraceN ks).at? j : Option DY.Random.ExecEntryT) with
      | none => rw [hat] at hj; cases hj
      | some e => rw [hat] at hj; simp only [Option.map_some, Option.some.injEq] at hj; rw [← hj]; exact hj_lt
    have hlt_ts : p.1 < ts := Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hlt_setup (DY.Trace.length_le _ _ (runSteps_le ss _))) hlen
    rw [hσ p.1 hlt_ts]; exact hE.2.1.1 p hp
  · have hlt_r : rts < ts := lt_of_stampsLt_randTerm hn ((hvis_lt v hv).1 (randTerm rts n) hr)
    rw [hσ rts hlt_r]; exact hE.2.2.1.1 v hv hkind rts n hn hr
  · intro t; rw [haddr]; exact hE.2.2.1.2.1 t
  · intro v hv hkind; rw [haddr]; exact hE.2.2.1.2.2 v hv hkind

/-! ## 4. Network-Prefix, Invisible-Step Framing, & Unified `snoc_run1` -/

@[dylean_trace_simps]
theorem step_network_next (tr : ExecTrace) (x : DY.Bytes) :
    (Step.network x).next tr = tr.append (⟨x⟩ : DY.Network.ExecEntryT) := by
  unfold Step.next Step.toInput
  rw [stepIn_next DY.Network.reachability x tr]
  simp only [DY.Network.reachability, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]

theorem stepsWF_map_network : ∀ (ext : List DY.Bytes) (tr : ExecTrace),
    (∀ x ∈ ext, x.AttackerKnows tr) → StepsWF (ext.map .network) tr
  | [], _, _ => trivial
  | x :: xs, tr, hkn => by
    refine ⟨stepIn_preCond_of DY.Network.reachability x tr (hkn x List.mem_cons_self), trivial,
      stepsWF_map_network xs _ fun y hy => ?_⟩
    rw [step_network_next]
    exact DY.Bytes.AttackerKnows_le y tr _ (DY.Trace.append_le tr _) (hkn y (List.mem_cons_of_mem _ hy))

theorem attackerKnows_append_network_iff {tr : ExecTrace} {x t : DY.Bytes} (hx : x.AttackerKnows tr) :
    t.AttackerKnows (tr.append (⟨x⟩ : DY.Network.ExecEntryT)) ↔ t.AttackerKnows tr := by
  constructor
  · intro ht
    refine DY.Bytes.AttackerKnows.is_least_fixpoint (·.AttackerKnows tr) t _
      (fun u hu => DY.Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge u tr hu)
      (fun u hbase => ?_) ht
    simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hbase
    rcases (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net tr x u).mp hbase with rfl | h0
    · exact hx
    · exact DY.Bytes.AttackerKnows.prove_from_base u tr h0
  · exact DY.Bytes.AttackerKnows_le t tr _ (DY.Trace.append_le tr _)

theorem attackerKnows_runSteps_map_network_iff :
    ∀ (ext : List DY.Bytes) (tr : ExecTrace), (∀ x ∈ ext, x.AttackerKnows tr) →
      ∀ t : DY.Bytes, t.AttackerKnows (runSteps (ext.map .network) tr) ↔ t.AttackerKnows tr
  | [], _, _, _ => Iff.rfl
  | x :: xs, tr, hkn, t => by
    have hx := hkn x List.mem_cons_self
    simp only [List.map_cons, runSteps, step_network_next]
    have hxs : ∀ y ∈ xs, y.AttackerKnows (tr.append (⟨x⟩ : DY.Network.ExecEntryT)) := fun y hy =>
      (attackerKnows_append_network_iff hx).mpr (hkn y (List.mem_cons_of_mem _ hy))
    exact (attackerKnows_runSteps_map_network_iff xs _ hxs t).trans (attackerKnows_append_network_iff hx)

theorem filterMap_range_eq_of_suffix_none {α : Type} {n m : Nat} {f g : Nat → Option α}
    (hle : n ≤ m) (hlo : ∀ i, i < n → f i = g i) (hhi : ∀ i, n ≤ i → i < m → f i = none) :
    (List.range m).filterMap f = (List.range n).filterMap g := by
  have hm : m = n + (m - n) := (Nat.add_sub_of_le hle).symm
  rw [hm, List.range_add, List.filterMap_append]
  have hleft := List.filterMap_congr fun i hi => hlo i (List.mem_range.mp hi)
  have hright : ((List.range (m - n)).map (n + ·)).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]; intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hhi (n + k) (Nat.le_add_right n k) (by have := List.mem_range.mp hk; omega)
  rw [hleft, hright, List.append_nil]

theorem at?_non_net_runSteps_map_network {E : Type} [ExecTraceTypes.Has E]
    (hne : ∀ (e : DY.Network.ExecEntryT),
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = none) :
    ∀ (ext : List DY.Bytes) (tr : ExecTrace) (i : Nat),
      ((runSteps (ext.map .network) tr).at? i : Option E) = (tr.at? i : Option E)
  | [], _, _ => rfl
  | x :: xs, tr, i => by
    simp only [List.map_cons, runSteps]
    rw [at?_non_net_runSteps_map_network hne xs, step_network_next]
    exact Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry tr (⟨x⟩ : DY.Network.ExecEntryT) (hne ⟨x⟩) i

theorem recvCollisionOnKeygen_append_networks_iff {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry} {salts ext : List DY.Bytes} {t : DY.Bytes}
    (hext : ∀ x ∈ ext, x.AttackerKnows tr) :
    RecvCollisionOnKeygen interp ks S g (runSteps (ext.map .network) tr) vis salts t ↔
      RecvCollisionOnKeygen interp ks S g tr vis salts t := by
  let tr₂ := runSteps (ext.map .network) tr
  have hlen : tr.length ≤ tr₂.length := DY.Trace.length_le _ _ (runSteps_le _ tr)
  have hst_at : ∀ i, (tr₂.at? i : Option TrStE) = (tr.at? i : Option TrStE) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have hpq_at : ∀ i, (tr₂.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) =
      (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have htr_at : ∀ i, (tr₂.at? i : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) =
      (tr.at? i : Option Symbolic.Swarm.CREF.TR.RecvDec.TREntry) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have hstored : storedStatesN ks tr₂ = storedStatesN ks tr := by
    unfold storedStatesN DY.Libsignal.Composed.Refinement.newIndices
    by_cases hbase : (setupTraceN ks).length ≤ tr.length
    · have hsub : tr₂.length - (setupTraceN ks).length =
          (tr.length - (setupTraceN ks).length) + (tr₂.length - tr.length) := by omega
      rw [hsub, ← List.range'_append, List.filterMap_append]; simp only [Nat.one_mul]
      have hleft : (List.range' (setupTraceN ks).length (tr.length - (setupTraceN ks).length)).filterMap
          (tr₂.getLocalStateAt TRState) =
          (List.range' (setupTraceN ks).length (tr.length - (setupTraceN ks).length)).filterMap
          (tr.getLocalStateAt TRState) :=
        List.filterMap_congr fun i _ => by simp only [DY.ExecTrace.getLocalStateAt, hst_at i]
      have hright : (List.range' ((setupTraceN ks).length + (tr.length - (setupTraceN ks).length))
          (tr₂.length - tr.length)).filterMap (tr₂.getLocalStateAt TRState) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro i hi
        have hge : tr.length ≤ i := by have := List.mem_range'_1.mp hi; omega
        simp only [DY.ExecTrace.getLocalStateAt, hst_at i, Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr hge]; rfl
      rw [hleft, hright, List.append_nil]
    · have h0 : tr.length - (setupTraceN ks).length = 0 := by omega
      rw [h0, List.range'_zero, List.filterMap_nil, List.filterMap_eq_nil_iff]
      intro i hi; have hge : tr.length ≤ i := by have := List.mem_range'_1.mp hi; omega
      simp only [DY.ExecTrace.getLocalStateAt, hst_at i, Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr hge]; rfl
  have hsec : storedSecretsKg tr₂ = storedSecretsKg tr := by
    unfold storedSecretsKg DY.ExecTrace.getLocalStateAt
    exact filterMap_range_eq_of_suffix_none hlen (fun i _ => by rw [hpq_at i])
      (fun i hge _ => by rw [hpq_at i, Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr hge]; rfl)
  have havail : availableStatesKeygen ks tr₂ = availableStatesKeygen ks tr := by
    unfold availableStatesKeygen; rw [hstored]
  have hpre : prefixTermsKeygen ks tr₂ vis = prefixTermsKeygen ks tr vis := by
    unfold prefixTermsKeygen DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen; rw [hstored, hsec]
  have hkn : (fun u : DY.Bytes => u.AttackerKnows tr₂) = (fun u : DY.Bytes => u.AttackerKnows tr) := by
    funext u; exact propext (attackerKnows_runSteps_map_network_iff ext tr hext u)
  have hwt : ∀ msg, whisperTrialsKeygen interp ks S g tr₂ msg = whisperTrialsKeygen interp ks S g tr msg := by
    intro msg; unfold whisperTrialsKeygen; split
    · rw [havail]; apply List.flatMap_congr; intro st _
      have hown : ownKeysKeygen ks tr₂ st msg = ownKeysKeygen ks tr st msg := by unfold ownKeysKeygen; rw [havail]
      dsimp only; rw [hown]; congr 1
      exact filterMap_range_eq_of_suffix_none hlen
        (fun i _ => by simp only [DY.Trace.getEventAt_eq_1, htr_at i])
        (fun i hge _ => by simp only [DY.Trace.getEventAt_eq_1, htr_at i, Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr hge])
    · rfl
  unfold RecvCollisionOnKeygen
  cases parseTrSignalMsg t with
  | none => unfold MemoCollisionOnKeygen; rw [hpre, hkn]
  | some msg => dsimp only; rw [hwt msg, hkn]; unfold MemoCollisionOnKeygen; rw [hpre]

@[expose] def nextBundleIdsOfEventKg (initIds : Option BundlePreKeyIdsKg) (ev : RunEvent) :
    Option BundlePreKeyIdsKg :=
  match ev.exit with | some (0, _) => nextBundleIdsKg initIds ev | _ => initIds

@[expose] def finalInitIdsKg (initIds : Option BundlePreKeyIdsKg) :
    List CliEventKg → Option BundlePreKeyIdsKg
  | [] => initIds
  | .run ev :: evs => finalInitIdsKg (nextBundleIdsOfEventKg initIds ev) evs
  | .env _ :: evs | .clear _ :: evs => finalInitIdsKg initIds evs

theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v
        (finalInitIdsKg initIds evs) (evs.foldl (nextBobBaseKeyKg ks) bobBk) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
        (evs ++ [.run ev]) (vis ++ v)
  | initIds, bobBk, tr, ss, _, _, .nil hinv, hrm => by
    have hpre' : ∀ x ∈ ss ++ pre, x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hinv x) (hpre x)
    have h0 : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ((ss ++ pre) ++ s :: [])
        [.run ev] (v ++ []) :=
      .run1 hpre' (by simpa only [runSteps_append, finalInitIdsKg, List.foldl_nil] using hrm)
        (.nil fun _ hx => nomatch hx)
    simpa only [List.append_assoc, List.append_nil, List.nil_append] using h0
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.run1 _ _ _ _ _ _ _ _ _ _ _ ev₀ _ _ _ hp hrm₀ hrest, hrm => by
    obtain ⟨out₀, hex₀⟩ := hrm₀.2.2.2.2.2.1
    have hnext : nextBundleIdsOfEventKg initIds ev₀ = nextBundleIdsKg initIds ev₀ := by
      simp [nextBundleIdsOfEventKg, hex₀]
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKg, hnext, List.foldl_cons] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run1 hp hrm₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.run0 _ _ _ _ _ _ _ _ _ _ ev₀ _ _ hp hrej₀ hrest, hrm => by
    have hnext : nextBundleIdsOfEventKg initIds ev₀ = initIds := by
      unfold nextBundleIdsOfEventKg
      cases hex : ev₀.exit with
      | none => rfl
      | some p => rcases p with ⟨code, out⟩; cases code with | zero => exact False.elim (hrej₀ out hex) | succ _ => rfl
    have hbob : nextBobBaseKeyKg ks bobBk (.run ev₀) = bobBk := by
      unfold nextBobBaseKeyKg
      cases hex : ev₀.exit with
      | none => simp [hex]
      | some p => rcases p with ⟨code, out⟩; cases code with | zero => exact False.elim (hrej₀ out hex) | succ _ => simp [hex]
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, finalInitIdsKg, hnext, List.foldl_cons, hbob] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run0 hp hrej₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hem₀ hrest, hrm => by
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKg, List.foldl_cons, nextBobBaseKeyKg] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.env hp hem₀ ih
  | initIds, bobBk, _, _, _, _, @MatchesEventsAtKeygen.clear _ _ _ _ _ _ _ _ _ _ _ _ hrest, hrm => by
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest (by simpa only [finalInitIdsKg, List.foldl_cons] using hrm)
    simpa only [List.cons_append] using MatchesEventsAtKeygen.clear ih

theorem matchesEventsAtKeygen_append_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tail : List Step} (htail : ∀ x ∈ tail, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ tail) evs vis
  | _, _, _, _, _, _, .nil hinv => .nil fun x hx => (List.mem_append.mp hx).elim (hinv x) (htail x)
  | _, _, _, _, _, _, .run1 hpre hrm hrest => by
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.run1 hpre hrm (matchesEventsAtKeygen_append_invisible htail hrest)
  | _, _, _, _, _, _, .run0 hpre hrej hrest => by
    simpa only [List.append_assoc] using
      MatchesEventsAtKeygen.run0 hpre hrej (matchesEventsAtKeygen_append_invisible htail hrest)
  | _, _, _, _, _, _, .env hpre hem hrest => by
    simpa only [List.append_assoc, List.cons_append] using
      MatchesEventsAtKeygen.env hpre hem (matchesEventsAtKeygen_append_invisible htail hrest)
  | _, _, _, _, _, _, .clear hrest => .clear (matchesEventsAtKeygen_append_invisible htail hrest)

@[expose] def visibleStepsKg (ss : List Step) : List Step :=
  ss.filter fun s => decide (s.cls ≠ .invisible)

@[expose] def expectedVisibleCountKg : List CliEventKg → Nat
  | [] => 0
  | .run ev :: rest => (match ev.exit with | some (0, _) => 1 | _ => 0) + expectedVisibleCountKg rest
  | .env _ :: rest => 1 + expectedVisibleCountKg rest
  | .clear _ :: rest => expectedVisibleCountKg rest

private theorem expectedVisibleCountKg_append (evs₁ evs₂ : List CliEventKg) :
    expectedVisibleCountKg (evs₁ ++ evs₂) = expectedVisibleCountKg evs₁ + expectedVisibleCountKg evs₂ := by
  induction evs₁ with
  | nil => simp [expectedVisibleCountKg]
  | cons e _ ih => cases e <;> simp [expectedVisibleCountKg, ih, Nat.add_assoc]

private theorem envMatchesKeygen_cls_eq_env {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hem : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v) : s.cls = .env := by
  cases ev with
  | leak _ _ => exact hem.1
  | breakDH | breakKEM => rw [hem.1]; rfl
  | invertDH _ _ | invertKEM _ _ => obtain ⟨_, hs, _⟩ := hem; rw [hs]; rfl
  | registerCorrupt _ _ => exact False.elim hem

private theorem envMatchesKeygen_vis_unique {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v₁ v₂ : List VisEntry}
    (h₁ : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v₁)
    (h₂ : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v₂) : v₁ = v₂ := by
  cases ev with
  | leak _ _ => exact h₁.2.2.2.1.trans h₂.2.2.2.1.symm
  | breakDH | breakKEM => rw [h₁.2, h₂.2]
  | invertDH _ _ | invertKEM _ _ =>
    obtain ⟨h1, hs1, _, _, hv1, _⟩ := h₁; obtain ⟨h2, hs2, _, _, hv2, _⟩ := h₂
    have hh : h1 = h2 := by have := hs1.symm.trans hs2; injection this
    subst hh; exact hv1.trans hv2.symm
  | registerCorrupt _ _ => exact False.elim h₁

theorem visibleStepsKg_length_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    (visibleStepsKg ss).length = expectedVisibleCountKg evs := by
  induction hm with
  | @nil _ _ _ ss₀ hinv =>
    have hnil : ss₀.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [hinv x hx]
    unfold visibleStepsKg; rw [hnil]; rfl
  | @run1 _ _ _ pre s ss₀ ev _ _ _ hpre hrm _ ih =>
    have hpre_nil : pre.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [hpre x hx]
    have hs_vis : s.cls ≠ .invisible := by rw [hrm.1]; decide
    obtain ⟨out, hex⟩ := hrm.2.2.2.2.2.1
    unfold visibleStepsKg at ih ⊢
    rw [List.filter_append, hpre_nil, List.nil_append, List.filter_cons_of_pos (by simp [hs_vis]), List.length_cons, ih]
    simp only [expectedVisibleCountKg, hex]; omega
  | @run0 _ _ _ pre ss₀ ev _ _ hpre hrej _ ih =>
    have hpre_nil : pre.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [hpre x hx]
    unfold visibleStepsKg at ih ⊢; rw [List.filter_append, hpre_nil, List.nil_append, ih]
    cases hex : ev.exit with
    | none => simp only [expectedVisibleCountKg, hex, Nat.zero_add]
    | some p =>
      rcases p with ⟨code, out⟩
      cases code with | zero => exact False.elim (hrej out hex) | succ _ => simp only [expectedVisibleCountKg, hex, Nat.zero_add]
  | @env _ _ _ pre s ss₀ _ _ _ _ hpre hem _ ih =>
    have hpre_nil : pre.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [hpre x hx]
    have hs_vis : s.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem]; decide
    unfold visibleStepsKg at ih ⊢
    rw [List.filter_append, hpre_nil, List.nil_append, List.filter_cons_of_pos (by simp [hs_vis]), List.length_cons, ih]
    simp only [expectedVisibleCountKg]; omega
  | clear _ ih => exact ih

theorem honestKeysOfKg_append (ss₁ ss₂ : List Step) (tr : ExecTrace) :
    honestKeysOfKg tr (ss₁ ++ ss₂) = honestKeysOfKg tr ss₁ ++ honestKeysOfKg (runSteps ss₁ tr) ss₂ := by
  induction ss₁ generalizing tr with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, honestKeysOfKg, runSteps, ih, List.append_assoc]

theorem honestKeysOfKg_invisible (pre : List Step) (tr : ExecTrace)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) : honestKeysOfKg tr pre = [] := by
  induction pre generalizing tr with
  | nil => rfl
  | cons s ss ih =>
    have hs := hpre s List.mem_cons_self
    have hpub : s.publishedSpqrKey? tr = none := by
      cases s <;> first | rfl | (simp [Step.cls] at hs)
    simp [honestKeysOfKg, hpub, ih (s.next tr) fun x hx => hpre x (List.mem_cons_of_mem _ hx)]

theorem honestSaltsOfKeygen_append_invisible (ks : KeygenSetup) (ss pre : List Step)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    honestSaltsOfKeygen ks (ss ++ pre) = honestSaltsOfKeygen ks ss := by
  unfold honestSaltsOfKeygen; rw [honestKeysOfKg_append, honestKeysOfKg_invisible pre _ hpre, List.append_nil]

private theorem split_invisible_prefix_eq {pre₁ pre₂ ss₁ ss₂ : List Step} {s₁ s₂ : Step}
    (heq : pre₁ ++ s₁ :: ss₁ = pre₂ ++ s₂ :: ss₂)
    (h₁ : ∀ x ∈ pre₁, x.cls = .invisible) (h₂ : ∀ x ∈ pre₂, x.cls = .invisible)
    (hs₁ : s₁.cls ≠ .invisible) (hs₂ : s₂.cls ≠ .invisible) :
    pre₁ = pre₂ ∧ s₁ = s₂ ∧ ss₁ = ss₂ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ h₂ y List.mem_cons_self) hs₁
  | cons x xs ih =>
    cases pre₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ h₁ x List.mem_cons_self) hs₂
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := ih heq.2 (fun z hz => h₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => h₂ z (List.mem_cons_of_mem _ hz))
      exact ⟨congrArg (· :: _) heq.1, rfl, rfl⟩

private theorem list_append_split_cases {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) :
    (∃ mid, c = a ++ mid ∧ b = mid ++ d) ∨ (∃ mid, a = c ++ mid ∧ d = mid ++ b) := by
  induction a generalizing c with
  | nil => exact Or.inl ⟨c, rfl, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil => exact Or.inr ⟨x :: xs, rfl, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, htail⟩ := h
      rcases ih htail with ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · exact Or.inl ⟨mid, rfl, rfl⟩
      · exact Or.inr ⟨mid, rfl, rfl⟩

private theorem vis_eq_nil_of_all_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hinv : ∀ x ∈ ss, x.cls = .invisible) : vis = [] := by
  induction hm with
  | nil _ => rfl
  | run1 _ hrm _ _ => have hs := hinv _ (List.mem_append_right _ List.mem_cons_self); rw [hrm.1] at hs; cases hs
  | run0 _ _ _ ih => exact ih fun x hx => hinv x (List.mem_append_right _ hx)
  | env _ hem _ _ => have hs := hinv _ (List.mem_append_right _ List.mem_cons_self); rw [envMatchesKeygen_cls_eq_env hem] at hs; cases hs
  | clear _ ih => exact ih hinv

private theorem matchesEventsAtKeygen_prepend_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {p ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hp : ∀ x ∈ p, x.cls = .invisible)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps p tr) ss evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (p ++ ss) evs vis := by
  generalize htr₀ : runSteps p tr = tr₀ at hm
  induction hm with
  | nil hinv => exact .nil fun x hx => (List.mem_append.mp hx).elim (hp x) (hinv x)
  | @run1 _ _ _ pre s ss₀ ev evs₀ v vs hpre hrm htail _ =>
    subst htr₀
    have htr := runSteps_append p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr] at hrm htail
    simpa [List.append_assoc] using MatchesEventsAtKeygen.run1 (pre := p ++ pre) hppre hrm htail
  | @run0 _ _ _ pre ss₀ ev evs₀ vs hpre hrej htail _ =>
    subst htr₀; have htr := runSteps_append p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr] at htail
    simpa [List.append_assoc] using MatchesEventsAtKeygen.run0 (pre := p ++ pre) hppre hrej htail
  | @env initIds₀ bobBk₀ _ pre s ss₀ ev evs₀ v vs hpre hem htail _ =>
    subst htr₀; have htr' := runSteps_append p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx => (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr'] at hem htail
    simpa [List.append_assoc] using MatchesEventsAtKeygen.env (initIds := initIds₀) (bobBk := bobBk₀) (pre := p ++ pre) hppre hem htail
  | clear _ ih => exact .clear (ih htr₀)

private theorem matchesEventsAtKeygen_shift_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss p rest : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (heq : ss = p ++ rest) (hp : ∀ x ∈ p, x.cls = .invisible) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps p tr) rest evs vis := by
  induction hm generalizing p rest with
  | nil hinv => exact .nil fun x hx => hinv x (heq ▸ List.mem_append_right p hx)
  | @run1 _ _ tr₀ pre s ss₀ ev evs₀ v vs hpre hrm htail _ =>
    rcases list_append_split_cases heq with ⟨mid, rfl, hmid⟩ | ⟨mid, rfl, hrest⟩
    · cases mid with
      | nil =>
        have htr : runSteps (pre ++ []) tr₀ = runSteps pre tr₀ := by simp
        rw [htr]; simp only [List.nil_append] at hmid; rw [← hmid]
        exact .run1 (pre := []) (fun _ h => nomatch h) hrm htail
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hmid
        have hs := hp s (List.mem_append_right pre (hmid.1 ▸ List.mem_cons_self))
        rw [hrm.1] at hs; cases hs
    · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hpre x (List.mem_append_right p hx)
      have htr := (runSteps_append p mid tr₀).symm; rw [← htr] at hrm htail; rw [hrest]
      exact .run1 hmid_inv hrm htail
  | @run0 _ _ tr₀ pre ss₀ ev evs₀ vs hpre hrej htail ih =>
    rcases list_append_split_cases heq with ⟨mid, rfl, hmid⟩ | ⟨mid, rfl, hrest⟩
    · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hp x (List.mem_append_right pre hx)
      rw [runSteps_append pre mid tr₀]
      exact .run0 (pre := []) (fun _ h => nomatch h) hrej (ih hmid hmid_inv)
    · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hpre x (List.mem_append_right p hx)
      have htr := (runSteps_append p mid tr₀).symm; rw [← htr] at htail; rw [hrest]
      exact .run0 hmid_inv hrej htail
  | @env _ _ tr₀ pre s ss₀ ev evs₀ v vs hpre hem htail _ =>
    rcases list_append_split_cases heq with ⟨mid, rfl, hmid⟩ | ⟨mid, rfl, hrest⟩
    · cases mid with
      | nil =>
        have htr : runSteps (pre ++ []) tr₀ = runSteps pre tr₀ := by simp
        rw [htr]; simp only [List.nil_append] at hmid; rw [← hmid]
        exact .env (pre := []) (fun _ h => nomatch h) hem htail
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hmid
        have hs := hp s (List.mem_append_right pre (hmid.1 ▸ List.mem_cons_self))
        rw [envMatchesKeygen_cls_eq_env hem] at hs; cases hs
    · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hpre x (List.mem_append_right p hx)
      have htr := (runSteps_append p mid tr₀).symm; rw [← htr] at hem htail; rw [hrest]
      exact .env hmid_inv hem htail
  | clear _ ih => exact .clear (ih heq hp)

theorem matchesEventsAtKeygen_vis_eq_of_append_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm₁ : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ {tail : List Step} {vis' : List VisEntry}, (∀ x ∈ tail, x.cls = .invisible) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ tail) evs vis' →
      vis' = vis := by
  induction hm₁ with
  | @nil _ _ _ ss₀ _ =>
    intro tail vis' _ hm₂; generalize hss' : ss₀ ++ tail = ss' at hm₂; cases hm₂; rfl
  | @run1 _ _ _ pre₁ s₁ ss₁ _ _ v₁ vs₁ hpre₁ hrm₁ _ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ s₁ :: ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @run1 _ _ _ pre₂ s₂ ss₂ _ _ v₂ vs₂ hpre₂ hrm₂ htail₂ =>
      have hs₁ : s₁.cls ≠ .invisible := by rw [hrm₁.1]; decide
      have hs₂ : s₂.cls ≠ .invisible := by rw [hrm₂.1]; decide
      obtain ⟨rfl, rfl, hss₂⟩ := split_invisible_prefix_eq
        (by simpa [List.append_assoc] using hss') hpre₁ hpre₂ hs₁ hs₂
      have htail_eq : vs₂ = vs₁ := ih htail_inv (hss₂ ▸ htail₂)
      rw [hrm₂.2.2.2.2.2.2.1.trans hrm₁.2.2.2.2.2.2.1.symm, htail_eq]
    | @run0 _ _ _ _ _ _ _ _ _ hrej _ =>
      obtain ⟨out, hex⟩ := hrm₁.2.2.2.2.2.1; exact False.elim (hrej out hex)
  | @run0 _ _ tr₀ pre₁ ss₁ _ _ vs₁ hpre₁ hrej₁ htail₁ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @run1 _ _ _ _ _ _ _ _ _ _ _ hrm₂ _ =>
      obtain ⟨out, hex⟩ := hrm₂.2.2.2.2.2.1; exact False.elim (hrej₁ out hex)
    | @run0 _ _ _ pre₂ ss₂ _ _ vs₂ hpre₂ _ htail₂ =>
      rcases list_append_split_cases (by simpa [List.append_assoc] using hss' : pre₁ ++ (ss₁ ++ tail) = pre₂ ++ ss₂) with
        ⟨mid, rfl, hmid_eq⟩ | ⟨mid, rfl, hss₂_eq⟩
      · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hpre₂ x (List.mem_append_right pre₁ hx)
        rcases list_append_split_cases hmid_eq with ⟨mid₂, rfl, htail_split⟩ | ⟨rest, rfl, hss₂_eq⟩
        · have hss₁_inv : ∀ x ∈ ss₁, x.cls = .invisible := fun x hx => hmid_inv x (List.mem_append_left mid₂ hx)
          have hss₂_inv : ∀ x ∈ ss₂, x.cls = .invisible := fun x hx => htail_inv x (htail_split ▸ List.mem_append_right mid₂ hx)
          rw [vis_eq_nil_of_all_invisible htail₂ hss₂_inv, vis_eq_nil_of_all_invisible htail₁ hss₁_inv]
        · have htr := (runSteps_append pre₁ mid tr₀).symm; rw [← htr] at htail₂
          have hprep := matchesEventsAtKeygen_prepend_invisible hmid_inv htail₂
          have hss_eq' : mid ++ ss₂ = (mid ++ rest) ++ tail := by
            simpa [List.append_assoc] using congrArg (mid ++ ·) hss₂_eq
          rw [hss_eq'] at hprep; exact ih htail_inv hprep
      · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible := fun x hx => hpre₁ x (List.mem_append_right pre₂ hx)
        have hshift := matchesEventsAtKeygen_shift_invisible htail₂ (by simpa [List.append_assoc] using hss₂_eq) hmid_inv
        rw [← runSteps_append] at hshift; exact ih htail_inv hshift
  | @env _ _ _ pre₁ s₁ ss₁ _ _ v₁ vs₁ hpre₁ hem₁ _ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ s₁ :: ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @env _ _ _ pre₂ s₂ ss₂ _ _ v₂ vs₂ hpre₂ hem₂ htail₂ =>
      have hs₁ : s₁.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem₁]; decide
      have hs₂ : s₂.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem₂]; decide
      obtain ⟨rfl, rfl, hss₂⟩ := split_invisible_prefix_eq
        (by simpa [List.append_assoc] using hss') hpre₁ hpre₂ hs₁ hs₂
      have htail_eq : vs₂ = vs₁ := ih htail_inv (hss₂ ▸ htail₂)
      rw [envMatchesKeygen_vis_unique hem₂ hem₁, htail_eq]
  | @clear _ _ _ ss₀ _ _ _ _ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : ss₀ ++ tail = ss' at hm₂
    cases hm₂ with | clear htail₂ => exact ih htail_inv (hss' ▸ htail₂)

private theorem stepReadsCollisionOnKeygen_cls_ne_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {vis₁ : List VisEntry} {salts : List DY.Bytes} {inp : HwBytes}
    {m : Step} (h : StepReadsCollisionOnKeygen interp kemKeyGen ks S g tr vis₁ salts inp m) :
    m.cls ≠ .invisible := by
  cases m <;> first | exact False.elim h | simp [Step.cls]

/-- Universal collision-preservation snoc lemma for ANY visible step `m` (`aliceStart`,
`messageEncrypt`, `bobStart`, `messageDecrypt`, `messageDecryptSkipped`) after invisible prefix `pre`. -/
theorem not_readCollisionKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss pre : List Step} {evs₁ : List CliEventKg} {vis : List VisEntry}
    {ev : RunEvent} {m : Step}
    (hm_evs : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs₁ vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs₁)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) (hm_vis : m.cls ≠ .invisible)
    (hno_step : ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks (ss ++ pre))
      vis (honestSaltsOfKeygen ks ss) ev.input m) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) := by
  intro ⟨evs₁', ev', evs₂', ss₁', ss₂', m', vis₁', out', hevs_eq, hss_eq, hcmd', hex', hm₁', hstep⟩
  have hm'_vis := stepReadsCollisionOnKeygen_cls_ne_invisible hstep
  have hvis_ss := visibleStepsKg_length_of_matchesEventsAtKeygen hm_evs
  have hvis_ss₁' := visibleStepsKg_length_of_matchesEventsAtKeygen hm₁'
  cases hrev : evs₂'.reverse with
  | nil =>
    have hevs₂'_nil : evs₂' = [] := List.reverse_eq_nil_iff.mp hrev; subst hevs₂'_nil
    have hsnoc : evs₁ ++ [.run ev] = evs₁' ++ [.run ev'] := by simpa using hevs_eq
    have hevs₁_eq : evs₁ = evs₁' := List.append_inj_left' hsnoc rfl
    have hev_eq : ([.run ev] : List CliEventKg) = [.run ev'] := List.append_inj_right' hsnoc rfl
    subst hevs₁_eq
    have hev' : ev' = ev := (CliEventKg.run.inj (List.cons.inj hev_eq).1).symm; subst hev'
    have hvis_lhs : (visibleStepsKg (ss ++ pre ++ [m])).length = (visibleStepsKg ss).length + 1 := by
      have hpre_nil : pre.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [hpre x hx]
      unfold visibleStepsKg
      rw [List.filter_append, List.filter_append, hpre_nil, List.filter_cons_of_pos (by simp [hm_vis]), List.filter_nil]
      simp
    have hvis_rhs : (visibleStepsKg (ss₁' ++ m' :: ss₂')).length =
        (visibleStepsKg ss₁').length + 1 + (visibleStepsKg ss₂').length := by
      unfold visibleStepsKg; rw [List.filter_append, List.filter_cons_of_pos (by simp [hm'_vis])]
      simp only [List.length_append, List.length_cons]; omega
    have hss₂'_vis0 : (visibleStepsKg ss₂').length = 0 := by
      have := congrArg (fun l => (visibleStepsKg l).length) hss_eq
      rw [hvis_lhs, hvis_rhs, hvis_ss₁', hvis_ss] at this; omega
    have hss₂'_nil : ss₂' = [] := by
      cases hss₂_rev : ss₂'.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hss₂_rev
      | cons last rest =>
        have hss₂_snoc : ss₂' = rest.reverse ++ [last] := by simpa using congrArg List.reverse hss₂_rev
        have h1 : (ss ++ pre) ++ [m] = (ss₁' ++ m' :: rest.reverse) ++ [last] := by
          simpa [hss₂_snoc, List.append_assoc] using hss_eq
        have hlast_eq : last = m := (List.cons.inj (List.append_inj_right' h1 rfl)).1.symm; subst hlast_eq
        have hge1 : 1 ≤ (visibleStepsKg ss₂').length := by
          rw [hss₂_snoc]; unfold visibleStepsKg; rw [List.filter_append, List.filter_cons_of_pos (by simp [hm_vis])]; simp
        omega
    subst hss₂'_nil
    have hss_snoc : (ss ++ pre) ++ [m] = ss₁' ++ [m'] := by simpa [List.append_assoc] using hss_eq
    have hss₁'_eq : ss ++ pre = ss₁' := List.append_inj_left' hss_snoc rfl
    have hm'_eq : m' = m := (List.cons.inj (List.append_inj_right' hss_snoc rfl)).1.symm
    subst hm'_eq; subst hss₁'_eq
    have hvis₁'_eq := matchesEventsAtKeygen_vis_eq_of_append_invisible hm_evs hpre hm₁'
    rw [hvis₁'_eq, honestSaltsOfKeygen_append_invisible ks ss pre hpre] at hstep
    exact hno_step hstep
  | cons last rest =>
    have hevs₂'_snoc : evs₂' = rest.reverse ++ [last] := by simpa using congrArg List.reverse hrev
    have hevs₁_split : evs₁ = evs₁' ++ .run ev' :: rest.reverse := by
      have h1 : evs₁ ++ [.run ev] = (evs₁' ++ .run ev' :: rest.reverse) ++ [last] := by
        simpa [hevs₂'_snoc, List.append_assoc] using hevs_eq
      exact List.append_inj_left' h1 rfl
    have hvis_lt : (visibleStepsKg ss₁').length + 1 ≤ (visibleStepsKg ss).length := by
      rw [hvis_ss₁', hvis_ss, hevs₁_split, expectedVisibleCountKg_append]; simp only [expectedVisibleCountKg, hex']; omega
    have hlen_lt : ss₁'.length < ss.length := by
      by_contra hge; have hle := Nat.le_of_not_lt hge
      have hpref : ss₁'.take ss.length = ss := by
        have ht := congrArg (List.take ss.length) hss_eq
        rw [List.append_assoc, List.take_left, List.take_append_of_le_length hle] at ht; exact ht.symm
      have hss₁'_split : ss₁' = ss ++ ss₁'.drop ss.length := by conv_lhs => rw [← List.take_append_drop ss.length ss₁', hpref]
      have hge_vis : (visibleStepsKg ss).length ≤ (visibleStepsKg ss₁').length := by
        rw [hss₁'_split]; unfold visibleStepsKg; rw [List.filter_append, List.length_append]; omega
      omega
    have hss_take : ss.take ss₁'.length = ss₁' := by
      have ht := congrArg (List.take ss₁'.length) hss_eq
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlen_lt), List.take_left] at ht; exact ht
    have hss_elem : ss[ss₁'.length]'hlen_lt = m' := by
      have hi1 : ss₁'.length < (ss ++ (pre ++ [m])).length := by simp; omega
      have hi2 : ss₁'.length < (ss₁' ++ m' :: ss₂').length := by simp
      have he : (ss ++ (pre ++ [m]))[ss₁'.length]'hi1 = (ss₁' ++ m' :: ss₂')[ss₁'.length]'hi2 := by
        have hss_eq' : ss ++ (pre ++ [m]) = ss₁' ++ m' :: ss₂' := by simpa [List.append_assoc] using hss_eq
        simp [hss_eq']
      rw [List.getElem_append_left hlen_lt, List.getElem_append_right (Nat.le_refl _)] at he; simpa using he
    have hss_split : ss = ss₁' ++ m' :: ss.drop (ss₁'.length + 1) := by
      have hdrop : ss.drop ss₁'.length = ss[ss₁'.length]'hlen_lt :: ss.drop (ss₁'.length + 1) :=
        List.drop_eq_getElem_cons hlen_lt
      conv_lhs => rw [← List.take_append_drop ss₁'.length ss, hss_take, hdrop, hss_elem]
    exact hnrc ⟨evs₁', ev', rest.reverse, ss₁', ss.drop (ss₁'.length + 1), m', vis₁', out',
      hevs₁_split, hss_split, hcmd', hex', hm₁', hstep⟩

end Symbolic.Proofs.DyWP.GhostFrame
