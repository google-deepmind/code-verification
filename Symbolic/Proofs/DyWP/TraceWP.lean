/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.IkShapeId -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepPQ -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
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
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.FreshStepInit
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPureA
import Symbolic.Proofs.Swarm.CREF.SendWire.RecvSimV3SendPure
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRPq
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong
import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTRHelpers
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStampInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBobSid
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepStart

/-!
# DyLean Trace Weakest-Precondition Algebra & `Step ↔ Move` Universal Lifters (`DyWP.TraceWP`)

Provides the core symbolic trace-progression machinery shared across all `Keygen` CLI slots:
1. Pre-indexed `@[dylean_trace_simps]` rules for `ExecTrace` append, length, `at?`, `EventLoggedAt`,
   `getMessageSentAt`, `getLocalState`, `runSteps`, `StepsWF`, and `Traceful` monad stepping.
2. Universal `Step ↔ Move` reduction (`stepToMove?`, `step_next_eq_move_next`,
   `invertDH_next_eq_self_or_sendMessage`, `invertKEM_next_eq_self_or_sendMessage`), lifting
   existing `Swarm.CREF` `Move`-invariants directly to `runTraceN ks ss` in a few lines each:
   - `SkippedKeySrcLt`, `TraceOkRK`, `TraceOkR`, `TraceIkOk`, `TraceStatesStoredRkKnown`,
     `SpqrInitA2BKdf`, `RkNodupP`, `NoAliceDoneFrom` / `AliceKemLen32`, `ptEntry_mem_vis_is_randTerm32`,
     `spqrEmptyMsg_false_of_honest_trunc8`, and `TRRecvFreshAllKg` (`rfs_RF`).
3. `dummySetupOfKg` and `availableStatesKeygen` / `setupTraceN` bridge lemmas.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.TraceWP

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  Ghost Move OpaqueSymbolSemantics ProtocolSetup Step StepsWF VisEntry randTerm runSteps stepIn stepView
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliEventKg ExplainsKeygen GhostWFKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
  MatchesEventsKeygen RunMatchesKeygen availableStatesKeygen genPrekeyPairs plaintextTermsKg
  runTraceN setupActN setupTraceN storedStatesN
)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (RecvChain TREvent TRState isCurrentSnapshot)
open Symbolic.Proofs.Keygen.SlotEnv (
  AppendsOnlyEnv TrStE appendsOnlyEnv_of_all_invisible appendsOnlyEnv_of_envMatchesKeygen
  lt_length_of_at?_some runSteps_append runSteps_le stepIn_next stepIn_ok step_le_next
  stepsWF_append_iff
)
open Symbolic.Swarm.CREF (traceStatesP_rk_move_next)
open Symbolic.Swarm.CREF.CliPure.RpkCli.Skr (skippedKeySrcLt_move_next)
open Symbolic.Swarm.CREF.CliPure.TR (SkippedKeySrcLt traceStatesP_kdf_move_next)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (SpqrInitA2BKdf)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure (
  NoAliceDone NoAliceDoneFrom noAliceDone_append noAliceDone_bind noAliceDone_logEvent_pq
  noAliceDone_nonAlice noAliceDone_of_quiet noAliceDone_storePQ
)
open Symbolic.Swarm.CREF.XplSteps (xfix_pure xquiet_of_fix)
open Symbolic.Swarm.CREF.TR (
  TRRecvFreshAllAt rfs_AInv rfs_RF rfs_RF_append_non rfs_RF_bobStart rfs_ainv_aliceStart
  trRecvFreshAllAt_decryptSkipped_next trRecvFreshAllAt_decrypt_next
  trRecvFreshAllAt_encryptAbort_next trRecvFreshAllAt_encrypt_next
  traceStatesStoredRkKnown_move_next traceStatesStoredRkKnown_nil
  TraceStatesStoredRkKnown
)
open Symbolic.Swarm.CREF.TR.G1.Ik (TraceIkOk traceIkOk_move_next traceIkOk_nil)
open Symbolic.Swarm.CREF.TR.G1.Spine (
  AliceKemLen32 TraceOkR TraceOkRK traceOkRK_move_next traceOkRK_nil traceOkR_move_next
  traceOkR_nil
)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (
  TraceStatesP TracefulP traceStatesP_at?_st traceStatesP_of_at? tracefulP_genOneTimePrekey
  tracefulP_genPQPrekey tracefulP_genSignedPrekey tracefulP_registerIdentity
  tracefulP_run_snd
)

/-! ## 1. Core `ExecTrace` & `Traceful` `@[dylean_trace_simps]` Algebra -/

@[dylean_trace_simps]
theorem append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

@[dylean_trace_simps]
theorem at?_append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e :=
  DY.Trace.at?_append tr e

theorem at?_append_of_lt {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (e : F) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E) = (tr.at? i : Option E) :=
  Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt tr e hi

theorem at?_append_non_entry {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (e : F)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = none)
    (i : Nat) :
    ((tr.append e).at? i : Option E) = (tr.at? i : Option E) :=
  Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry tr e hnone i

theorem at?_mono_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace}
    (hle : t ≤ T) {i : Nat} (hi : i < t.length) :
    (T.at? i : Option E) = (t.at? i : Option E) := by
  have hiT : i < T.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le t T hle)
  simp only [DY.Trace.at?, hi, hiT, ↓reduceDIte, DY.Trace.at_le t T i hi hle]

theorem at?_eq_some_lt_length {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : (tr.at? i : Option E) = some e) : i < tr.length :=
  lt_length_of_at?_some h

@[dylean_trace_simps]
theorem run_bind_pure_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => Pure.pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  cases (x.run tr).1 <;> simp [DY.Traceful.run_pure]

@[dylean_trace_simps]
theorem runSteps_append_eq (l₁ l₂ : List Step) (tr : ExecTrace) :
    runSteps (l₁ ++ l₂) tr = runSteps l₂ (runSteps l₁ tr) :=
  runSteps_append l₁ l₂ tr

theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr →
    (runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable ss (DY.Trace.Reachable.Step s.toInput hpre htr) hrest

theorem invertDH_next_eq_self_or_sendMessage (h : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.invertDH h).run tr).2.val = tr ∨
    ∃ sk, ((DY.Libsignal.PQXDH.invertDH h).run tr).2.val =
      ((DY.Network.sendMessage sk).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertDH
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have hgd : ∀ p, ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := fun p => by
    unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]
  cases ((DY.Libsignal.PQXDH.guardTrace _).run tr).1 with
  | none => exact Or.inl (hgd _)
  | some _ =>
    dsimp only; rw [hgd _, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
    have hrcv : ((DY.Network.receiveMessage h).run tr).2.val = tr := by
      rw [DY.Network.receiveMessage_eq_1, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have hge : ((DY.getEntry h : Traceful DY.Network.ExecEntryT).run tr).2.val = tr := by
        simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases ((DY.getEntry h : Traceful DY.Network.ExecEntryT).run tr).1 with
      | none => exact hge
      | some _ => dsimp only; rw [DY.Traceful.run_pure]; exact hge
    cases ((DY.Network.receiveMessage h).run tr).1 with
    | none => exact Or.inl hrcv
    | some pk =>
      dsimp only; rw [hrcv]
      cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
      | none => exact Or.inl (by dsimp only; rw [DY.Traceful.run_failure])
      | some sk => exact Or.inr ⟨sk, rfl⟩

theorem invertKEM_next_eq_self_or_sendMessage (h : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.invertKEM h).run tr).2.val = tr ∨
    ∃ sk, ((DY.Libsignal.PQXDH.invertKEM h).run tr).2.val =
      ((DY.Network.sendMessage sk).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.invertKEM
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  have hgd : ∀ p, ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := fun p => by
    unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]
  cases ((DY.Libsignal.PQXDH.guardTrace _).run tr).1 with
  | none => exact Or.inl (hgd _)
  | some _ =>
    dsimp only; rw [hgd _, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
    have hrcv : ((DY.Network.receiveMessage h).run tr).2.val = tr := by
      rw [DY.Network.receiveMessage_eq_1, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have hge : ((DY.getEntry h : Traceful DY.Network.ExecEntryT).run tr).2.val = tr := by
        simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases ((DY.getEntry h : Traceful DY.Network.ExecEntryT).run tr).1 with
      | none => exact hge
      | some _ => dsimp only; rw [DY.Traceful.run_pure]; exact hge
    cases ((DY.Network.receiveMessage h).run tr).1 with
    | none => exact Or.inl hrcv
    | some pk =>
      dsimp only; rw [hrcv, Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
      have hlift : ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr).2.val = tr := by
        dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
        rw [DY.Traceful.run_mk]
      cases ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr).1 with
      | none => exact Or.inl hlift
      | some sk => exact Or.inr ⟨sk, by dsimp only; rw [hlift]⟩

/-! ## 2. `dummySetupOfKg` & `availableStatesKeygen` Helpers -/

@[expose] def dummySetupOfKg (ks : KeygenSetup) : ProtocolSetup where
  alice := ks.alice
  bob := ks.bob
  withOpk := false
  regIdA := 0#32
  regIdB := 0#32
  spkId := 1#32
  kpkId := 1#32
  opkId := 1#32
  kyberSecB := []
  fresh := fun _ _ => []
  opaqueBytes := fun _ => []

theorem setupTrace_dummy_le_setupTraceN (ks : KeygenSetup) :
    DY.Libsignal.Composed.Refinement.setupTrace (dummySetupOfKg ks) ≤ setupTraceN ks := by
  have hstep : ∀ {α β γ : Type} (x : Traceful α) (f : α → Traceful β) (g : α → Traceful γ)
      (tr : ExecTrace),
      (∀ a, ((f a).run (x.run tr).2.val).2.val ≤ ((g a).run (x.run tr).2.val).2.val) →
      ((x >>= f).run tr).2.val ≤ ((x >>= g).run tr).2.val := fun x f g tr hfg => by
    rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd,
      Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
    cases (x.run tr).1 with
    | none => exact DY.Trace.le_refl _
    | some a => exact hfg a
  unfold DY.Libsignal.Composed.Refinement.setupTrace DY.Libsignal.Composed.Refinement.setupAct
    setupTraceN setupActN dummySetupOfKg
  dsimp only
  refine hstep (DY.Libsignal.PQXDH.registerIdentity ks.alice) _ _ _ fun idA => ?_
  refine hstep (DY.Libsignal.PQXDH.registerIdentity ks.bob) _ _ _ fun idB => ?_
  refine hstep (DY.Libsignal.PQXDH.genSignedPrekey ks.bob idB) _ _ _ fun _ => ?_
  refine hstep (DY.Libsignal.PQXDH.genPQPrekey ks.bob idB) _ _ _ fun _ => ?_
  change ((pure () : Traceful Unit).run _).2.val ≤ _
  rw [DY.Traceful.run_pure]
  exact ((_ : Traceful Unit).run _).2.property

theorem mem_availableStates_dummy_of_kg {ks : KeygenSetup} {tr : ExecTrace} {st : TRState}
    (hst : st ∈ availableStatesKeygen ks tr) :
    st ∈ DY.Libsignal.Composed.Refinement.availableStates (dummySetupOfKg ks) tr := by
  have hlen : (DY.Libsignal.Composed.Refinement.setupTrace (dummySetupOfKg ks)).length ≤
      (setupTraceN ks).length :=
    DY.Trace.length_le _ _ (setupTrace_dummy_le_setupTraceN ks)
  unfold availableStatesKeygen storedStatesN DY.Libsignal.Composed.Refinement.newIndices at hst
  unfold DY.Libsignal.Composed.Refinement.availableStates
    DY.Libsignal.Composed.Refinement.storedStates DY.Libsignal.Composed.Refinement.newIndices
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, hj, hget⟩ := List.mem_filterMap.mp hls
  rw [List.mem_range'_1] at hj
  refine List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨j, ?_, hget⟩, rfl⟩
  rw [List.mem_range'_1]; omega

private theorem traceStatesP_genPrekeyPairs {P : TRState → Prop} (p : Participant) (idH : Nat) :
    ∀ n, TracefulP P (fun _ => True) (genPrekeyPairs p idH n)
  | 0 => TracefulP.pure trivial
  | n + 1 =>
    TracefulP.bind (traceStatesP_genPrekeyPairs p idH n) fun _ _ =>
      TracefulP.bind (tracefulP_genOneTimePrekey p) fun _ _ =>
        TracefulP.bind (tracefulP_genPQPrekey p idH) fun _ _ => TracefulP.pure trivial

theorem traceStatesP_setupTraceN {P : TRState → Prop} (ks : KeygenSetup) :
    TraceStatesP P (setupTraceN ks) := by
  have hact : TracefulP P (fun _ => True) (setupActN ks.alice ks.bob ks.nA ks.nB) := by
    unfold setupActN
    exact TracefulP.bind (tracefulP_registerIdentity ks.alice) fun idA _ =>
      TracefulP.bind (tracefulP_registerIdentity ks.bob) fun idB _ =>
        TracefulP.bind (tracefulP_genSignedPrekey ks.bob idB) fun _ _ =>
          TracefulP.bind (tracefulP_genPQPrekey ks.bob idB) fun _ _ =>
            TracefulP.bind (traceStatesP_genPrekeyPairs ks.bob idB ks.nB) fun _ _ =>
              TracefulP.bind (tracefulP_genSignedPrekey ks.alice idA) fun _ _ =>
                TracefulP.bind (tracefulP_genPQPrekey ks.alice idA) fun _ _ =>
                  traceStatesP_genPrekeyPairs ks.alice idA ks.nA
  unfold setupTraceN
  exact (hact DY.Trace.nil (traceStatesP_of_at? fun i _ hat => by
    have := lt_length_of_at?_some hat; rw [DY.Trace.length_eq_1] at this; omega)).1

theorem noTRStored_setupTraceN (ks : KeygenSetup) (p : Participant) (st : TRState) (i : Nat) :
    ((setupTraceN ks).at? i : Option TrStE) ≠ some ⟨⟨p, st⟩⟩ := fun hat =>
  traceStatesP_at?_st (traceStatesP_setupTraceN (P := fun _ => False) ks) hat

theorem mem_availableStatesKeygen_of_trStateStoredAt (ks : KeygenSetup) (ss : List Step)
    {p : Participant} {st : TRState} {i : Nat}
    (hat : ((runTraceN ks ss).at? i : Option TrStE) = some ⟨⟨p, st⟩⟩) :
    st ∈ availableStatesKeygen ks (runTraceN ks ss) := by
  have hlt : i < (runTraceN ks ss).length := lt_length_of_at?_some hat
  have hge : (setupTraceN ks).length ≤ i := by
    by_contra hlt0
    have hlt0' : i < (setupTraceN ks).length := Nat.lt_of_not_ge hlt0
    have hle : setupTraceN ks ≤ runTraceN ks ss := runSteps_le ss (setupTraceN ks)
    rw [at?_mono_of_le hle hlt0'] at hat
    exact noTRStored_setupTraceN ks p st i hat
  unfold availableStatesKeygen storedStatesN DY.Libsignal.Composed.Refinement.newIndices
  refine List.mem_map.mpr ⟨⟨p, st⟩, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩
  · rw [List.mem_range'_1]; omega
  · unfold DY.ExecTrace.getLocalStateAt; rw [hat]; rfl

theorem mem_availableStatesKeygen_of_getLocalState {ks : KeygenSetup} {ss : List Step}
    {p : Participant} {i : Nat} {st : TRState}
    (hget : ((DY.PersistentLocalState.getLocalState p i : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    st ∈ availableStatesKeygen ks (runTraceN ks ss) :=
  mem_availableStatesKeygen_of_trStateStoredAt ks ss
    (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hget)

/-! ## 3. Universal `Step ↔ Move` Bridge -/

/-- Maps every non-setup, non-corrupt, non-invert `Step` to the `Move` with identical `next`. -/
@[expose] def stepToMove? : Step → Option Move
  | .network msg => some (.attackerSend msg)
  | .aliceStart a b idIdx regB bh => some (.aliceStart a b idIdx regB bh 0)
  | .bobStart b a kh regA mh pqIdx spqrIdx => some (.bobStart b a kh regA mh pqIdx spqrIdx 0)
  | .messageEncrypt me stIdx cLen pqIdx => some (.encrypt me stIdx cLen pqIdx none)
  | .messageEncryptAbort me stIdx => some (.encryptAbort me stIdx)
  | .messageDecrypt me stIdx msgIdx pqIdx spqrIdx => some (.decrypt me stIdx msgIdx pqIdx spqrIdx false)
  | .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
      some (.decryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx false)
  | .exposeKey me stIdx k => some (.exposeKey me stIdx k)
  | .exposeSpqr me stIdx => some (.exposeSpqr me stIdx)
  | .exposeSkipped skIdx => some (.exposeSkipped skIdx)
  | .compromiseIK p stIdx => some (.compromiseIK p stIdx)
  | .compromiseSPK b stIdx => some (.compromiseSPK b stIdx)
  | .compromisePQSPK b stIdx => some (.compromisePQSPK b stIdx)
  | .compromiseOPK b stIdx => some (.compromiseOPK b stIdx)
  | .breakDH => some .brkDH
  | .breakKEM => some .brkKEM
  | _ => none

theorem step_next_eq_move_next {s : Step} {m : Move} (hm : stepToMove? s = some m)
    (tr : ExecTrace) : s.next tr = m.next tr := by
  cases s <;> simp only [stepToMove?, Option.some.injEq, reduceCtorEq] at hm
  all_goals
    subst hm
    unfold Step.next Step.toInput Move.next Move.act
  · exact (stepIn_next DY.Network.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.Composed.bobStart.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact (stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability _ tr).trans (run_bind_pure_snd _ tr).symm
  · exact stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr
  · exact stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr

/-- Universal step classification: every `Step` either equals some `Move.next`, leaves `tr`
unchanged, equals `(Move.attackerSend sk).next`, is a setup key-gen step, or is
`registerCorruptIdentity`. -/
theorem step_next_classify (s : Step) (tr : ExecTrace) :
    (∃ m : Move, s.next tr = m.next tr ∧ (∀ a b i r h sh, s ≠ .aliceStart a b i r h → m ≠ .aliceStart a b i r h sh)) ∨
    s.next tr = tr ∨
    (∃ p, s = .registerIdentity p) ∨
    (∃ b i, s = .genSignedPrekey b i) ∨
    (∃ b i, s = .genPQPrekey b i) ∨
    (∃ b, s = .genOneTimePrekey b) ∨
    (∃ p i, s = .registerCorruptIdentity p i) := by
  cases s with
  | registerIdentity p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  | registerCorruptIdentity p i => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, i, rfl⟩)))))
  | genSignedPrekey b i => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, i, rfl⟩)))
  | genPQPrekey b i => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, i, rfl⟩))))
  | genOneTimePrekey b => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))))
  | invertDH h =>
    have hstep : (Step.invertDH h).next tr = ((DY.Libsignal.PQXDH.invertDH h).run tr).2.val :=
      stepIn_next DY.Libsignal.PQXDH.invertDH.reachability h tr
    rcases invertDH_next_eq_self_or_sendMessage h tr with hself | ⟨sk, hsend⟩
    · exact Or.inr (Or.inl (hstep.trans hself))
    · exact Or.inl ⟨.attackerSend sk, hstep.trans (hsend.trans (run_bind_pure_snd _ tr).symm),
        fun _ _ _ _ _ _ _ hc => by cases hc⟩
  | invertKEM h =>
    have hstep : (Step.invertKEM h).next tr = ((DY.Libsignal.PQXDH.invertKEM h).run tr).2.val :=
      stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability h tr
    rcases invertKEM_next_eq_self_or_sendMessage h tr with hself | ⟨sk, hsend⟩
    · exact Or.inr (Or.inl (hstep.trans hself))
    · exact Or.inl ⟨.attackerSend sk, hstep.trans (hsend.trans (run_bind_pure_snd _ tr).symm),
        fun _ _ _ _ _ _ _ hc => by cases hc⟩
  | aliceStart a b i r h =>
    exact Or.inl ⟨.aliceStart a b i r h 0, step_next_eq_move_next rfl tr,
      fun _ _ _ _ _ _ hne hc => by cases hc; exact hne rfl⟩
  | _ =>
    exact Or.inl ⟨_, step_next_eq_move_next rfl tr, fun _ _ _ _ _ _ _ hc => by cases hc⟩

@[dylean_trace_simps]
theorem step_next_registerIdentity (p : Participant) (tr : ExecTrace) :
    (Step.registerIdentity p).next tr = ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val :=
  stepIn_next DY.Libsignal.PQXDH.registerIdentity.reachability p tr

@[dylean_trace_simps]
theorem step_next_genSignedPrekey (b : Participant) (i : Nat) (tr : ExecTrace) :
    (Step.genSignedPrekey b i).next tr = ((DY.Libsignal.PQXDH.genSignedPrekey b i).run tr).2.val :=
  stepIn_next DY.Libsignal.PQXDH.genSignedPrekey.reachability (b, i) tr

@[dylean_trace_simps]
theorem step_next_genPQPrekey (b : Participant) (i : Nat) (tr : ExecTrace) :
    (Step.genPQPrekey b i).next tr = ((DY.Libsignal.PQXDH.genPQPrekey b i).run tr).2.val :=
  stepIn_next DY.Libsignal.PQXDH.genPQPrekey.reachability (b, i) tr

@[dylean_trace_simps]
theorem step_next_genOneTimePrekey (b : Participant) (tr : ExecTrace) :
    (Step.genOneTimePrekey b).next tr = ((DY.Libsignal.PQXDH.genOneTimePrekey b).run tr).2.val :=
  stepIn_next DY.Libsignal.PQXDH.genOneTimePrekey.reachability b tr

@[dylean_trace_simps]
theorem step_next_registerCorruptIdentity (p : Participant) (i : Nat) (tr : ExecTrace) :
    (Step.registerCorruptIdentity p i).next tr =
      ((DY.Libsignal.PQXDH.registerCorruptIdentity p i).run tr).2.val :=
  stepIn_next DY.Libsignal.PQXDH.registerCorruptIdentity.reachability (p, i) tr

@[dylean_trace_simps]
theorem step_next_aliceStart (a b : Participant) (idIdx regB : Nat)
    (bh : DY.Libsignal.PQXDH.BundleHandles) (tr : ExecTrace) :
    (Step.aliceStart a b idIdx regB bh).next tr =
      ((DY.Libsignal.Composed.aliceStart a b idIdx regB bh).run tr).2.val :=
  stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idIdx, regB, bh) tr

@[dylean_trace_simps]
theorem step_next_bobStart (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrIdx : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr =
      ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrIdx).run tr).2.val :=
  stepIn_next DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrIdx) tr

/-! ## 4. Universal Lifters of `Swarm.CREF` Trace Invariants onto `runTraceN ks ss` -/

theorem noCorruptReg_of_matchesEventsAtKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx
  | _, _, _, _, _, _, .nil hinv, s, hs, p, skIdx => fun heq => by
    have hcls := hinv s hs; rw [heq] at hcls; cases hcls
  | _, _, _, _, _, _, .clear hrest, s, hs, p, skIdx =>
    noCorruptReg_of_matchesEventsAtKeygen hrest s hs p skIdx
  | _, _, _, _, _, _, .run0 hpre _ hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · intro heq; subst heq; have := hpre _ h1; cases this
    · exact noCorruptReg_of_matchesEventsAtKeygen hrest s h2 p skIdx
  | _, _, _, _, _, _, .run1 hpre hrm hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · intro heq; subst heq; have := hpre _ h1; cases this
    · rcases List.mem_cons.mp h2 with rfl | h3
      · intro heq; have hcls := hrm.1; rw [heq] at hcls; cases hcls
      · exact noCorruptReg_of_matchesEventsAtKeygen hrest s h3 p skIdx
  | _, _, _, _, _, _, .env (ev := ev) hpre hem hrest, s, hs, p, skIdx => by
    rcases List.mem_append.mp hs with h1 | h2
    · intro heq; subst heq; have := hpre _ h1; cases this
    · rcases List.mem_cons.mp h2 with rfl | h3
      · cases ev with
        | leak _ _ => intro heq; have hlk := hem.2.1; rw [heq] at hlk; cases hlk
        | breakDH => rw [hem.1]; intro h; cases h
        | breakKEM => rw [hem.1]; intro h; cases h
        | invertDH _ _ => obtain ⟨_, rfl, _⟩ := hem; intro h; cases h
        | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hem; intro h; cases h
        | registerCorrupt _ _ => exact False.elim hem
      · exact noCorruptReg_of_matchesEventsAtKeygen hrest s h3 p skIdx

private theorem skippedKeySrcLt_setup_act {α : Type} {x : Traceful α}
    (hno : ∀ tr (ev : TREvent) i, ((x.run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i)
    {tr : ExecTrace} (h : SkippedKeySrcLt tr) : SkippedKeySrcLt (x.run tr).2.val := fun s pk n seed rIdx src i hlog =>
  Nat.lt_of_lt_of_le (h s pk n seed rIdx src i (hno tr _ i hlog))
    (DY.Trace.length_le _ _ (x.run tr).2.property)

private theorem noNewTrEv_of_bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : ∀ tr (ev : TREvent) i, ((x.run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i)
    (hf : ∀ a tr (ev : TREvent) i, (((f a).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i) :
    ∀ tr (ev : TREvent) i, (((x >>= f).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  intro tr ev i hlog
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd] at hlog
  cases hx1 : (x.run tr).1 with
  | none => rw [hx1] at hlog; exact hx tr ev i hlog
  | some a => rw [hx1] at hlog; exact hx tr ev i (hf a _ ev i hlog)

private theorem noNewTrEv_genRand (n : Nat) :
    ∀ tr (ev : TREvent) i, (((DY.Random.genRand n).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  intro tr ev i hlog
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure, DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  rwa [at?_append_non_entry _ _ rfl] at hlog

private theorem noNewTrEv_sendMessage (m : DY.Bytes) :
    ∀ tr (ev : TREvent) i, (((DY.Network.sendMessage m).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  intro tr ev i hlog
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk,
    DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  rwa [at?_append_non_entry _ _ rfl] at hlog

private theorem noNewTrEv_logPQ (ev0 : PQXDHEvent) :
    ∀ tr (ev : TREvent) i, (((DY.ProtocolEvent.logEvent ev0).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  intro tr ev i hlog
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure, DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  rwa [at?_append_non_entry _ _ rfl] at hlog

private theorem noNewTrEv_storePQ (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    ∀ tr (ev : TREvent) i, (((DY.PersistentLocalState.storeLocalState p st).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  intro tr ev i hlog
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk,
    DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
  rwa [at?_append_non_entry _ _ rfl] at hlog

private theorem noNewTrEv_readOnly {α : Type} {x : Traceful α} (hx : ∀ tr, (x.run tr).2.val = tr) :
    ∀ tr (ev : TREvent) i, ((x.run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i :=
  fun tr _ _ h => by rwa [hx tr] at h

private theorem noNewTrEv_registerIdentity (p : Participant) :
    ∀ tr (ev : TREvent) i, (((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine noNewTrEv_of_bind (noNewTrEv_readOnly fun _ => by unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_genRand 32) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_logPQ _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ => noNewTrEv_storePQ p _

private theorem noNewTrEv_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    ∀ tr (ev : TREvent) i, (((DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  unfold DY.Libsignal.PQXDH.registerCorruptIdentity
  refine noNewTrEv_of_bind (noNewTrEv_readOnly fun _ => by unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_readOnly fun tr =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := (· = tr)) skIdx tr rfl) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_logPQ _) fun _ => noNewTrEv_logPQ _

private theorem noNewTrEv_genSignedPrekey (b : Participant) (idH : Nat) :
    ∀ tr (ev : TREvent) i, (((DY.Libsignal.PQXDH.genSignedPrekey b idH).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine noNewTrEv_of_bind (noNewTrEv_readOnly fun tr => by
      unfold DY.Libsignal.PQXDH.getKey
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Inv := (· = tr))
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq b idH) (fun st =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP (st.kind = .identity))
            fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure st.sk) tr rfl) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_genRand 32) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_genRand 64) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_logPQ _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_storePQ b _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ => noNewTrEv_readOnly fun _ => by rw [DY.Traceful.run_pure]

private theorem noNewTrEv_genPQPrekey (b : Participant) (idH : Nat) :
    ∀ tr (ev : TREvent) i, (((DY.Libsignal.PQXDH.genPQPrekey b idH).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine noNewTrEv_of_bind (noNewTrEv_readOnly fun tr => by
      unfold DY.Libsignal.PQXDH.getKey
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Inv := (· = tr))
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq b idH) (fun st =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP (st.kind = .identity))
            fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure st.sk) tr rfl) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_genRand 64) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_genRand 64) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_logPQ _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_storePQ b _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ => noNewTrEv_readOnly fun _ => by rw [DY.Traceful.run_pure]

private theorem noNewTrEv_genOneTimePrekey (b : Participant) :
    ∀ tr (ev : TREvent) i, (((DY.Libsignal.PQXDH.genOneTimePrekey b).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine noNewTrEv_of_bind (noNewTrEv_genRand 32) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_logPQ _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_storePQ b _) fun _ =>
    noNewTrEv_of_bind (noNewTrEv_sendMessage _) fun _ => noNewTrEv_readOnly fun _ => by rw [DY.Traceful.run_pure]

private theorem noNewTrEv_genPrekeyPairs (p : Participant) (idH : Nat) :
    ∀ n tr (ev : TREvent) i, (((genPrekeyPairs p idH n).run tr).2.val).EventLoggedAt ev i → tr.EventLoggedAt ev i
  | 0 => noNewTrEv_readOnly fun _ => by rw [genPrekeyPairs, DY.Traceful.run_pure]
  | n + 1 =>
    noNewTrEv_of_bind (noNewTrEv_genPrekeyPairs p idH n) fun _ =>
      noNewTrEv_of_bind (noNewTrEv_genOneTimePrekey p) fun _ =>
        noNewTrEv_of_bind (noNewTrEv_genPQPrekey p idH) fun _ => noNewTrEv_readOnly fun _ => by rw [DY.Traceful.run_pure]

theorem skippedKeySrcLt_setupTraceN (ks : KeygenSetup) : SkippedKeySrcLt (setupTraceN ks) := by
  have hnil : SkippedKeySrcLt (DY.Trace.nil : ExecTrace) := fun _ _ _ _ _ _ i h => by
    rw [DY.Trace.EventLoggedAt_eq_1] at h
    have := lt_length_of_at?_some h; rw [DY.Trace.length_eq_1] at this; omega
  unfold setupTraceN setupActN
  exact skippedKeySrcLt_setup_act
    (noNewTrEv_of_bind (noNewTrEv_registerIdentity ks.alice) fun idA =>
      noNewTrEv_of_bind (noNewTrEv_registerIdentity ks.bob) fun idB =>
      noNewTrEv_of_bind (noNewTrEv_genSignedPrekey ks.bob idB) fun _ =>
      noNewTrEv_of_bind (noNewTrEv_genPQPrekey ks.bob idB) fun _ =>
      noNewTrEv_of_bind (noNewTrEv_genPrekeyPairs ks.bob idB ks.nB) fun _ =>
      noNewTrEv_of_bind (noNewTrEv_genSignedPrekey ks.alice idA) fun _ =>
      noNewTrEv_of_bind (noNewTrEv_genPQPrekey ks.alice idA) fun _ =>
      noNewTrEv_genPrekeyPairs ks.alice idA ks.nA) hnil

theorem skippedKeySrcLt_step_next (s : Step) {tr : ExecTrace} (h : SkippedKeySrcLt tr) :
    SkippedKeySrcLt (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm]; exact skippedKeySrcLt_move_next m h
  · rw [hself]; exact h
  · rw [step_next_registerIdentity]; exact skippedKeySrcLt_setup_act (noNewTrEv_registerIdentity p) h
  · rw [step_next_genSignedPrekey]; exact skippedKeySrcLt_setup_act (noNewTrEv_genSignedPrekey b i) h
  · rw [step_next_genPQPrekey]; exact skippedKeySrcLt_setup_act (noNewTrEv_genPQPrekey b i) h
  · rw [step_next_genOneTimePrekey]; exact skippedKeySrcLt_setup_act (noNewTrEv_genOneTimePrekey b) h
  · rw [step_next_registerCorruptIdentity]; exact skippedKeySrcLt_setup_act (noNewTrEv_registerCorruptIdentity p i) h

theorem skippedKeySrcLt_runTraceN (ks : KeygenSetup) (ss : List Step) :
    SkippedKeySrcLt (runTraceN ks ss) := by
  have go : ∀ (l : List Step) (tr : ExecTrace), SkippedKeySrcLt tr → SkippedKeySrcLt (runSteps l tr) := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons s l ih => exact fun tr h => ih (s.next tr) (skippedKeySrcLt_step_next s h)
  exact go ss (setupTraceN ks) (skippedKeySrcLt_setupTraceN ks)

/-! ### `TraceOkRK`, `TraceOkR`, `TraceIkOk`, `TraceStatesStoredRkKnown`, `SpqrInitA2BKdf` -/

private theorem tracefulFK_genPrekeyPairs {T : ExecTrace} (p : Participant) (idH : Nat) :
    ∀ n, Symbolic.Swarm.CREF.TR.G1.Spine.TracefulFK T 0 (fun _ _ => True) (genPrekeyPairs p idH n)
  | 0 => .pure (fun _ _ => trivial)
  | n + 1 =>
    .bind (tracefulFK_genPrekeyPairs p idH n) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genOneTimePrekey p) fun _ _ _ _ =>
        .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genPQPrekey p idH) fun _ _ _ _ =>
          .pure (fun _ _ => trivial)

theorem traceOkRK_setupTraceN {T : ExecTrace} (ks : KeygenSetup) (hT : setupTraceN ks ≤ T) :
    TraceOkRK T (setupTraceN ks) := by
  unfold setupTraceN setupActN at hT ⊢
  rw [← run_bind_pure_snd] at hT ⊢
  exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_run_snd
    (.bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_registerIdentity ks.alice) fun idA _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_registerIdentity ks.bob) fun idB _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genSignedPrekey ks.bob idB) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genPQPrekey ks.bob idB) fun _ _ _ _ =>
      .bind (tracefulFK_genPrekeyPairs ks.bob idB ks.nB) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genSignedPrekey ks.alice idA) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genPQPrekey ks.alice idA) fun _ _ _ _ =>
      tracefulFK_genPrekeyPairs ks.alice idA ks.nA) hT (traceOkRK_nil T)

theorem traceOkRK_step_next {T tr : ExecTrace} {s : Step}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hT : s.next tr ≤ T) (htr : TraceOkRK T tr) : TraceOkRK T (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm] at hT ⊢; exact traceOkRK_move_next hT htr
  · rw [hself]; exact htr
  · rw [step_next_registerIdentity] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_registerIdentity p) hT htr
  · rw [step_next_genSignedPrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genSignedPrekey b i) hT htr
  · rw [step_next_genPQPrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genPQPrekey b i) hT htr
  · rw [step_next_genOneTimePrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulFK_genOneTimePrekey b) hT htr
  · exact False.elim (hnc p i rfl)

theorem traceOkRK_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceOkRK (runTraceN ks ss) (runTraceN ks ss) := by
  have go : ∀ (T : ExecTrace) (l : List Step) (tr : ExecTrace),
      (∀ s ∈ l, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      runSteps l tr ≤ T → TraceOkRK T tr → TraceOkRK T (runSteps l tr) := by
    intro T l; induction l with
    | nil => exact fun _ _ _ h => h
    | cons s l ih =>
      intro tr hl hT htr
      exact ih (s.next tr) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hT
        (traceOkRK_step_next (hl s List.mem_cons_self)
          (DY.Trace.le_trans _ _ _ (runSteps_le l _) hT) htr)
  exact go (runTraceN ks ss) ss (setupTraceN ks) hnc (DY.Trace.le_refl _)
    (traceOkRK_setupTraceN ks (runSteps_le ss (setupTraceN ks)))

private theorem tracefulF_genPrekeyPairs {T : ExecTrace} (p : Participant) (idH : Nat) :
    ∀ n, Symbolic.Swarm.CREF.TR.G1.Spine.TracefulF T 0 (fun _ _ => True) (genPrekeyPairs p idH n)
  | 0 => .pure (fun _ _ => trivial)
  | n + 1 =>
    .bind (tracefulF_genPrekeyPairs p idH n) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genOneTimePrekey p) fun _ _ _ _ =>
        .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey p idH) fun _ _ _ _ =>
          .pure (fun _ _ => trivial)

theorem traceOkR_setupTraceN {T : ExecTrace} (ks : KeygenSetup) (hT : setupTraceN ks ≤ T) :
    TraceOkR T (setupTraceN ks) := by
  unfold setupTraceN setupActN at hT ⊢
  rw [← run_bind_pure_snd] at hT ⊢
  exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd
    (.bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity ks.alice) fun idA _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity ks.bob) fun idB _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey ks.bob idB) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey ks.bob idB) fun _ _ _ _ =>
      .bind (tracefulF_genPrekeyPairs ks.bob idB ks.nB) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey ks.alice idA) fun _ _ _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey ks.alice idA) fun _ _ _ _ =>
      tracefulF_genPrekeyPairs ks.alice idA ks.nA) hT (traceOkR_nil T)

theorem traceOkR_step_next {T tr : ExecTrace} {s : Step}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hT : s.next tr ≤ T) (htr : TraceOkR T tr) : TraceOkR T (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm] at hT ⊢; exact traceOkR_move_next hT htr
  · rw [hself]; exact htr
  · rw [step_next_registerIdentity] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_registerIdentity p) hT htr
  · rw [step_next_genSignedPrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genSignedPrekey b i) hT htr
  · rw [step_next_genPQPrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genPQPrekey b i) hT htr
  · rw [step_next_genOneTimePrekey] at hT ⊢; rw [← run_bind_pure_snd] at hT ⊢
    exact Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Spine.tracefulF_genOneTimePrekey b) hT htr
  · exact False.elim (hnc p i rfl)

theorem traceOkR_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceOkR (runTraceN ks ss) (runTraceN ks ss) := by
  have go : ∀ (T : ExecTrace) (l : List Step) (tr : ExecTrace),
      (∀ s ∈ l, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      runSteps l tr ≤ T → TraceOkR T tr → TraceOkR T (runSteps l tr) := by
    intro T l; induction l with
    | nil => exact fun _ _ _ h => h
    | cons s l ih =>
      intro tr hl hT htr
      exact ih (s.next tr) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hT
        (traceOkR_step_next (hl s List.mem_cons_self)
          (DY.Trace.le_trans _ _ _ (runSteps_le l _) hT) htr)
  exact go (runTraceN ks ss) ss (setupTraceN ks) hnc (DY.Trace.le_refl _)
    (traceOkR_setupTraceN ks (runSteps_le ss (setupTraceN ks)))

private theorem tracefulIk_genPrekeyPairs (p : Participant) (idH : Nat) :
    ∀ n, Symbolic.Swarm.CREF.TR.G1.Ik.TracefulIk (fun _ => True) (genPrekeyPairs p idH n)
  | 0 => .pure trivial
  | n + 1 =>
    .bind (tracefulIk_genPrekeyPairs p idH n) fun _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genOneTimePrekey p) fun _ _ =>
        .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genPQPrekey p idH) fun _ _ => .pure trivial

theorem traceIkOk_setupTraceN (ks : KeygenSetup) : TraceIkOk (setupTraceN ks) := by
  unfold setupTraceN setupActN
  rw [← run_bind_pure_snd]
  exact Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_run_snd
    (.bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_registerIdentity ks.alice) fun idA _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_registerIdentity ks.bob) fun idB _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genSignedPrekey ks.bob idB) fun _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genPQPrekey ks.bob idB) fun _ _ =>
      .bind (tracefulIk_genPrekeyPairs ks.bob idB ks.nB) fun _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genSignedPrekey ks.alice idA) fun _ _ =>
      .bind (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genPQPrekey ks.alice idA) fun _ _ =>
      tracefulIk_genPrekeyPairs ks.alice idA ks.nA) traceIkOk_nil

theorem traceIkOk_step_next {tr : ExecTrace} {s : Step}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (htr : TraceIkOk tr) : TraceIkOk (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm]; exact traceIkOk_move_next htr
  · rw [hself]; exact htr
  · rw [step_next_registerIdentity, ← run_bind_pure_snd]
    exact Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_registerIdentity p) htr
  · rw [step_next_genSignedPrekey, ← run_bind_pure_snd]
    exact Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genSignedPrekey b i) htr
  · rw [step_next_genPQPrekey, ← run_bind_pure_snd]
    exact Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genPQPrekey b i) htr
  · rw [step_next_genOneTimePrekey, ← run_bind_pure_snd]
    exact Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_run_snd
      (Symbolic.Swarm.CREF.TR.G1.Ik.tracefulIk_genOneTimePrekey b) htr
  · exact False.elim (hnc p i rfl)

theorem traceIkOk_runTraceN (ks : KeygenSetup) (ss : List Step)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    TraceIkOk (runTraceN ks ss) := by
  have go : ∀ (l : List Step) (tr : ExecTrace),
      (∀ s ∈ l, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      TraceIkOk tr → TraceIkOk (runSteps l tr) := by
    intro l; induction l with
    | nil => exact fun _ _ h => h
    | cons s l ih =>
      exact fun tr hl htr => ih (s.next tr) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (traceIkOk_step_next (hl s List.mem_cons_self) htr)
  exact go ss (setupTraceN ks) hnc (traceIkOk_setupTraceN ks)

theorem traceStatesP_kdf_step_next (s : Step) {tr : ExecTrace}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (htr : TraceStatesP (fun st => SpqrInitA2BKdf st.spqr) tr) :
    TraceStatesP (fun st => SpqrInitA2BKdf st.spqr) (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm]; exact traceStatesP_kdf_move_next m tr htr
  · rw [hself]; exact htr
  · rw [step_next_registerIdentity]; exact (tracefulP_registerIdentity p tr htr).1
  · rw [step_next_genSignedPrekey]; exact (tracefulP_genSignedPrekey b i tr htr).1
  · rw [step_next_genPQPrekey]; exact (tracefulP_genPQPrekey b i tr htr).1
  · rw [step_next_genOneTimePrekey]; exact (tracefulP_genOneTimePrekey b tr htr).1
  · exact False.elim (hnc p i rfl)

theorem spqrInitA2BKdf_of_getLocalState_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    SpqrInitA2BKdf st.spqr := by
  have go : ∀ (l : List Step) (tr : ExecTrace),
      (∀ s ∈ l, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      TraceStatesP (fun st => SpqrInitA2BKdf st.spqr) tr →
      TraceStatesP (fun st => SpqrInitA2BKdf st.spqr) (runSteps l tr) := by
    intro l; induction l with
    | nil => exact fun _ _ h => h
    | cons s l ih =>
      exact fun tr hl htr => ih (s.next tr) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (traceStatesP_kdf_step_next s (hl s List.mem_cons_self) htr)
  exact traceStatesP_at?_st (go ss (setupTraceN ks) hnc (traceStatesP_setupTraceN ks))
    (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)

/-! ## 5. `NoAliceDone`, `AliceKemLen32`, Plaintext Randomness, & `spqrEmptyMsg` -/

private theorem noAliceDone_registerIdentity (p : Participant) :
    NoAliceDone (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  exact noAliceDone_bind (noAliceDone_of_quiet (xquiet_of_fix (Symbolic.Swarm.CREF.XplSteps.xfix_guardTrace _))) fun _ =>
    noAliceDone_bind (noAliceDone_of_quiet (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand 32)) fun _ =>
    noAliceDone_bind (noAliceDone_logEvent_pq _ rfl) fun _ =>
    noAliceDone_bind (noAliceDone_of_quiet (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
    noAliceDone_bind (noAliceDone_of_quiet (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage _)) fun _ =>
    noAliceDone_storePQ p _

private theorem noAliceDone_getKey (p : Participant) (h : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    NoAliceDone (DY.Libsignal.PQXDH.getKey p h k) :=
  noAliceDone_of_quiet (xquiet_of_fix fun tr => by
    unfold DY.Libsignal.PQXDH.getKey
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Inv := (· = tr))
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p h) (fun st =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP (st.kind = k))
          fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure st.sk) tr rfl)

private theorem noAliceDone_genRand (n : Nat) : NoAliceDone (DY.Random.genRand n) :=
  noAliceDone_of_quiet (Symbolic.Swarm.CREF.XplSteps.xquiet_genRand n)

private theorem noAliceDone_sendMessage (m : DY.Bytes) : NoAliceDone (DY.Network.sendMessage m) :=
  noAliceDone_of_quiet (Symbolic.Swarm.CREF.XplSteps.xquiet_sendMessage m)

private theorem noAliceDone_genSignedPrekey (b : Participant) (idH : Nat) :
    NoAliceDone (DY.Libsignal.PQXDH.genSignedPrekey b idH) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  exact noAliceDone_bind (noAliceDone_getKey b idH .identity) fun _ =>
    noAliceDone_bind (noAliceDone_genRand 32) fun _ =>
    noAliceDone_bind (noAliceDone_genRand 64) fun _ =>
    noAliceDone_bind (noAliceDone_logEvent_pq _ rfl) fun _ =>
    noAliceDone_bind (noAliceDone_storePQ b _) fun _ =>
    noAliceDone_bind (noAliceDone_sendMessage _) fun _ =>
    noAliceDone_bind (noAliceDone_sendMessage _) fun _ =>
    noAliceDone_of_quiet (xquiet_of_fix (xfix_pure _))

private theorem noAliceDone_genPQPrekey (b : Participant) (idH : Nat) :
    NoAliceDone (DY.Libsignal.PQXDH.genPQPrekey b idH) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact noAliceDone_bind (noAliceDone_getKey b idH .identity) fun _ =>
    noAliceDone_bind (noAliceDone_genRand 64) fun _ =>
    noAliceDone_bind (noAliceDone_genRand 64) fun _ =>
    noAliceDone_bind (noAliceDone_logEvent_pq _ rfl) fun _ =>
    noAliceDone_bind (noAliceDone_storePQ b _) fun _ =>
    noAliceDone_bind (noAliceDone_sendMessage _) fun _ =>
    noAliceDone_bind (noAliceDone_sendMessage _) fun _ =>
    noAliceDone_of_quiet (xquiet_of_fix (xfix_pure _))

private theorem noAliceDone_genOneTimePrekey (b : Participant) :
    NoAliceDone (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact noAliceDone_bind (noAliceDone_genRand 32) fun _ =>
    noAliceDone_bind (noAliceDone_logEvent_pq _ rfl) fun _ =>
    noAliceDone_bind (noAliceDone_storePQ b _) fun _ =>
    noAliceDone_bind (noAliceDone_sendMessage _) fun _ =>
    noAliceDone_of_quiet (xquiet_of_fix (xfix_pure _))

private theorem noAliceDone_genPrekeyPairs (p : Participant) (idH : Nat) :
    ∀ n, NoAliceDone (genPrekeyPairs p idH n)
  | 0 => noAliceDone_of_quiet (xquiet_of_fix (xfix_pure _))
  | n + 1 =>
    noAliceDone_bind (noAliceDone_genPrekeyPairs p idH n) fun _ =>
      noAliceDone_bind (noAliceDone_genOneTimePrekey p) fun _ =>
        noAliceDone_bind (noAliceDone_genPQPrekey p idH) fun _ =>
          noAliceDone_of_quiet (xquiet_of_fix (xfix_pure _))

theorem noAliceDone_setupTraceN (ks : KeygenSetup) : NoAliceDoneFrom 0 (setupTraceN ks) := by
  have hact : NoAliceDone (setupActN ks.alice ks.bob ks.nA ks.nB) := by
    unfold setupActN
    exact noAliceDone_bind (noAliceDone_registerIdentity ks.alice) fun idA =>
      noAliceDone_bind (noAliceDone_registerIdentity ks.bob) fun idB =>
      noAliceDone_bind (noAliceDone_genSignedPrekey ks.bob idB) fun _ =>
      noAliceDone_bind (noAliceDone_genPQPrekey ks.bob idB) fun _ =>
      noAliceDone_bind (noAliceDone_genPrekeyPairs ks.bob idB ks.nB) fun _ =>
      noAliceDone_bind (noAliceDone_genSignedPrekey ks.alice idA) fun _ =>
      noAliceDone_bind (noAliceDone_genPQPrekey ks.alice idA) fun _ =>
      noAliceDone_genPrekeyPairs ks.alice idA ks.nA
  simpa [setupTraceN, DY.Trace.length_eq_1] using hact DY.Trace.nil

theorem noAliceDone_step_nonAlice {s : Step}
    (hnotA : ∀ a b i r h, s ≠ .aliceStart a b i r h)
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (tr : ExecTrace) : NoAliceDoneFrom tr.length (s.next tr) := by
  rcases step_next_classify s tr with ⟨m, hm, hmNotA⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, i, rfl⟩
  · rw [hm]; exact noAliceDone_nonAlice (fun a b i r h sh => hmNotA a b i r h sh (hnotA a b i r h)) tr
  · rw [hself]; simpa only [DY.Traceful.run_pure] using noAliceDone_of_quiet (xquiet_of_fix (xfix_pure ())) tr
  · rw [step_next_registerIdentity]; exact noAliceDone_registerIdentity p tr
  · rw [step_next_genSignedPrekey]; exact noAliceDone_genSignedPrekey b i tr
  · rw [step_next_genPQPrekey]; exact noAliceDone_genPQPrekey b i tr
  · rw [step_next_genOneTimePrekey]; exact noAliceDone_genOneTimePrekey b tr
  · exact False.elim (hnc p i rfl)

theorem aliceStart_kyberCoin_mem_stepView
    (a b : Participant) (idH regB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (w : Bool)
    {tr : ExecTrace} {t : Nat} {ev : PQXDHEvent}
    (hok : (Step.aliceStart a b idH regB bh).ok tr = true)
    (hnot : ¬ tr.EventLoggedAt ev (t + 5))
    (hev : ((Step.aliceStart a b idH regB bh).next tr).EventLoggedAt ev (t + 5)) :
    (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      stepView (.aliceStart a b idH regB bh) tr w := by
  let s := Step.aliceStart a b idH regB bh
  have hnext : s.next tr = ((DY.Libsignal.Composed.aliceStart a b idH regB bh).run tr).2.val :=
    stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idH, regB, bh) tr
  let P : ExecTrace → Prop := fun tr' =>
    tr' = tr ∨ tr' = tr.append (Symbolic.Swarm.COMPOSED.CompInv.RndE 32) ∨
      ∃ (hs : DY.Libsignal.PQXDH.AliceHandshakeOut) (dhsA : DY.Bytes) (stA : TRState),
        tr' = ((((((((tr.append (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
          (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
          (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
          (Symbolic.Swarm.COMPOSED.CompInv.NetE hs.ek)).append
          (Symbolic.Swarm.COMPOSED.CompInv.NetE hs.ct)).append
          (Symbolic.Swarm.COMPOSED.CompInv.EvE
            (.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))).append
          (Symbolic.Swarm.COMPOSED.CompInv.TREvE
            (.InitSession a b (DY.DiffieHellman.dhPk dhsA) hs.spk))).append
          (Symbolic.Swarm.COMPOSED.CompInv.CEvE
            (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append
          (Symbolic.Swarm.COMPOSED.CompInv.TRStE a stA)
  have hInv : P (s.next tr) := by
    rw [hnext]; unfold DY.Libsignal.Composed.aliceStart
    refine Symbolic.Swarm.COMPOSED.CompPresPQXDH.bind_aliceHandshake_at (Inv := P) a b idH regB bh tr
      (Or.inl rfl) (Or.inr (Or.inl rfl))
      fun ikA ikBPk _ spkPk _ pqPk _ opk _ _ _ _ _ _ _ =>
        let hs := Symbolic.Swarm.COMPOSED.CompPresPQXDH.aliceOut tr ikA ikBPk spkPk pqPk opk
        let dhsA := randTerm (tr.length + 2) 32
        let stA : TRState :=
          { peer := b, myIk := DY.Libsignal.PQXDH.serializedIk hs.ikA,
            peerIk := DY.Libsignal.PQXDH.serializedIk hs.ikB,
            rk := (DY.Libsignal.TripleRatchet.createChain hs.keys.rk hs.spk dhsA).1, dhs := dhsA,
            cks := (DY.Libsignal.TripleRatchet.createChain hs.keys.rk hs.spk dhsA).2, ns := 0, pn := 0,
            sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) hs.keys.rk,
            initiator := true, rIdx := 1,
            recv := [{ ratchetKey := hs.spk, chainKey := hs.keys.ck, index := 0, rIdx := 1 }],
            spqr := DY.Spqr.spqrInit hs.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }
        Or.inr (Or.inr ⟨hs, dhsA, stA, by
          simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1,
            DY.Network.sendMessage_eq_1, DY.ProtocolEvent.logEvent_eq_1,
            DY.PersistentLocalState.storeLocalState_eq_1,
            DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1,
            DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_mk,
            DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]; rfl⟩)
  rcases hInv with hEq | hEq | ⟨hs, dhsA, stA, hEq⟩
  · exact absurd (hEq ▸ hev) hnot
  · exfalso; rw [hEq, DY.Trace.EventLoggedAt_eq_1] at hev
    rw [at?_append_non_entry _ _ rfl] at hev
    exact hnot (by rwa [DY.Trace.EventLoggedAt_eq_1])
  · have htEq : t + 5 = tr.length + 5 := by
      by_contra hne
      rw [hEq, DY.Trace.EventLoggedAt_eq_1] at hev
      rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
        at?_append_non_entry _ _ rfl] at hev
      by_cases hlt : t + 5 < tr.length + 5
      · rw [at?_append_of_lt _ _ (by simp only [append_length]; omega)] at hev
        rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl] at hev
        exact hnot (by rwa [DY.Trace.EventLoggedAt_eq_1])
      · have hge' : ((((((tr.append (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
            (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
            (Symbolic.Swarm.COMPOSED.CompInv.RndE 32)).append
            (Symbolic.Swarm.COMPOSED.CompInv.NetE hs.ek)).append
            (Symbolic.Swarm.COMPOSED.CompInv.NetE hs.ct)).append
            (Symbolic.Swarm.COMPOSED.CompInv.EvE
              (.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))).length ≤ t + 5 := by
          simp only [append_length]; omega
        have := lt_length_of_at?_some hev; omega
    have ht : t = tr.length := by omega
    subst ht
    have hnr : DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr) =
        [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32),
         (randTerm (tr.length + 2) 32, 32)] := by
      rw [hEq]
      rw [Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_of_proj (by simp only [append_length]; omega) _ rfl,
          Symbolic.Swarm.CREF.newRandoms_append_rnd (by simp only [append_length]; omega),
          Symbolic.Swarm.CREF.newRandoms_append_rnd (by simp only [append_length]; omega),
          Symbolic.Swarm.CREF.newRandoms_append_rnd (Nat.le_refl _),
          Symbolic.Swarm.CREF.newRandoms_self]
      simp only [append_length, List.nil_append, List.cons_append, Nat.add_assoc]
    unfold stepView; simp only [hok, ↓reduceIte]
    refine List.mem_append_left _ ?_
    unfold DY.Libsignal.Composed.Refinement.aliceVis
    change _ ∈ _ :: DY.Libsignal.Composed.Refinement.aliceDraws _
      ((DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr)).map Prod.fst)
    rw [hnr]; dsimp only [List.map, DY.Libsignal.Composed.Refinement.aliceDraws]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries
    exact List.mem_map.mpr ⟨0, by simp, rfl⟩

theorem aliceDone_kyberCoin_mem_vis_of_matches
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ {ev : PQXDHEvent} {t : Nat},
        DY.Libsignal.Composed.Refinement.isAliceDone ev = true →
        ¬ tr.EventLoggedAt ev (t + 5) →
        (runSteps ss tr).EventLoggedAt ev (t + 5) →
        (⟨.rng, [randTerm (t + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ vis := by
  have hstep_back : ∀ {s : Step} {tr₀ : ExecTrace} {ev : PQXDHEvent} {t : Nat},
      (∀ a b i r h, s ≠ .aliceStart a b i r h) →
      (∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      DY.Libsignal.Composed.Refinement.isAliceDone ev = true →
      (s.next tr₀).EventLoggedAt ev (t + 5) → tr₀.EventLoggedAt ev (t + 5) := by
    intro s tr₀ ev t hna hnc had hs
    by_cases hlt : t + 5 < tr₀.length
    · rw [DY.Trace.EventLoggedAt_eq_1] at hs ⊢
      rwa [at?_mono_of_le (step_le_next s tr₀) hlt] at hs
    · have hget : (s.next tr₀).getEventAt PQXDHEvent (t + 5) = some ev := by
        rw [DY.Trace.EventLoggedAt_eq_1] at hs; rw [DY.Trace.getEventAt_eq_1, hs]
      have hf := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
        (noAliceDone_step_nonAlice hna hnc tr₀) (Nat.le_of_not_lt hlt) hget
      rw [had] at hf; cases hf
  have hpre_pres : ∀ (pre : List Step) (tr₀ : ExecTrace), (∀ x ∈ pre, x.cls = .invisible) →
      ∀ {ev t}, DY.Libsignal.Composed.Refinement.isAliceDone ev = true →
        (runSteps pre tr₀).EventLoggedAt ev (t + 5) → tr₀.EventLoggedAt ev (t + 5) := by
    intro pre; induction pre with
    | nil => exact fun _ _ _ _ _ h => h
    | cons x pre ih =>
      intro tr₀ hpre ev t had h
      have hx := hpre x List.mem_cons_self
      exact hstep_back (fun _ _ _ _ _ heq => by rw [heq] at hx; cases hx)
        (fun _ _ heq => by rw [heq] at hx; cases hx) had
        (ih (x.next tr₀) (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) had h)
  intro initIds bobBk tr ss evs vis hM
  induction hM with
  | nil hinv => exact fun had hnot hev => False.elim (hnot (hpre_pres _ _ hinv had hev))
  | clear _ ih => exact ih
  | run0 hpre _ _ ih =>
    intro ev t had hnot hev; rw [runSteps_append] at hev
    exact ih had (fun h => hnot (hpre_pres _ _ hpre had h)) hev
  | @env _ _ tr₀ pre₀ s₀ _ ev₀ _ _ _ hpre hem _ ih =>
    intro ev t had hnot hev; rw [runSteps_append] at hev
    have hcls : s₀.cls = .env := by
      cases ev₀ with
      | leak _ _ => exact hem.1
      | breakDH | breakKEM => rw [hem.1]; rfl
      | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hem; rfl
      | registerCorrupt _ _ => exact False.elim hem
    have hnc : ∀ p skIdx, s₀ ≠ .registerCorruptIdentity p skIdx := by
      cases ev₀ with
      | leak _ _ => intro _ _ h; have hlk := hem.2.1; rw [h] at hlk; cases hlk
      | breakDH | breakKEM => rw [hem.1]; intro _ _ h; cases h
      | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hem; intro _ _ h; cases h
      | registerCorrupt _ _ => exact False.elim hem
    exact List.mem_append_right _ (ih had (fun hs => hnot (hpre_pres _ _ hpre had
      (hstep_back (fun _ _ _ _ _ h => by rw [h] at hcls; cases hcls) hnc had hs))) hev)
  | @run1 _ _ tr₀ pre₀ s₀ _ ev₀ _ _ _ hpre hrm _ ih =>
    intro ev t had hnot hev; rw [runSteps_append] at hev
    have hnot_pre : ¬ (runSteps pre₀ tr₀).EventLoggedAt ev (t + 5) :=
      fun h => hnot (hpre_pres _ _ hpre had h)
    by_cases hs : (s₀.next (runSteps pre₀ tr₀)).EventLoggedAt ev (t + 5)
    · by_cases hA : ∃ a0 b0 id0 reg0 bh, s₀ = .aliceStart a0 b0 id0 reg0 bh
      · rcases hA with ⟨a0, b0, id0, reg0, bh, rfl⟩
        have hmem := aliceStart_kyberCoin_mem_stepView a0 b0 id0 reg0 bh
          (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev₀) hrm.2.2.2.2.1 hnot_pre hs
        rw [← hrm.2.2.2.2.2.2.1] at hmem; exact List.mem_append_left _ hmem
      · exfalso; have hcls := hrm.1
        exact hnot_pre (hstep_back (fun a0 b0 id0 reg0 bh h => hA ⟨a0, b0, id0, reg0, bh, h⟩)
          (fun _ _ h => by rw [h] at hcls; cases hcls) had hs)
    · exact List.mem_append_right _ (ih had hs hev)

theorem aliceKemLen32_of_matchesEventsKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hgwf : GhostWFKeygen ks g vis)
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis) :
    AliceKemLen32 interp S g (runTraceN ks ss) := by
  intro t a b ikA ikB spk pqpk opk ek ct keys hev
  have hnot0 : ¬ (setupTraceN ks).EventLoggedAt
      (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) := fun h0 => by
    have hget : (setupTraceN ks).getEventAt PQXDHEvent (t + 5) =
        some (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) := by
      rw [DY.Trace.EventLoggedAt_eq_1] at h0; rw [DY.Trace.getEventAt_eq_1, h0]
    have hno := Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.NoAliceDoneFrom.elim
      (noAliceDone_setupTraceN ks) (Nat.zero_le _) hget
    simp [DY.Libsignal.Composed.Refinement.isAliceDone] at hno
  have hmem := aliceDone_kyberCoin_mem_vis_of_matches hM rfl hnot0 hev
  have hlen := hgwf.1 _ hmem rfl (t + 1) 32 (by decide) (List.mem_singleton.mpr rfl)
  rw [Symbolic.Swarm.CREF.SendWire.gamma_randTerm_ne_zero interp S g (t + 1) 32 (by decide)]
  exact hlen

private def Draws32First (tr tr' : ExecTrace) : Prop :=
  tr' = tr ∨ ∃ e : DY.Random.ExecEntryT, (tr'.at? tr.length : Option DY.Random.ExecEntryT) = some e ∧ e.length = 32

private theorem genRand_bind_draws32 {α : Type} (f : DY.Bytes → Traceful α) (tr : ExecTrace) :
    Draws32First tr ((DY.Random.genRand 32 >>= f).run tr).2.val := by
  right; rw [Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd]
  let tr₁ := tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)
  refine ⟨{ length := 32 }, ?_, rfl⟩
  rw [at?_mono_of_le ((f (Symbolic.Swarm.COMPOSED.CompTrace.mkRand tr.length 32)).run tr₁).2.property
      (by simp only [tr₁, append_length]; omega)]
  exact at?_append_length tr ({ length := 32 } : DY.Random.ExecEntryT)

private theorem readOnly_bind_draws32 {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (hx : (x.run tr).2.val = tr) (hf : ∀ a, Draws32First tr ((f a).run tr).2.val) :
    Draws32First tr ((x >>= f).run tr).2.val := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, hx]
  cases (x.run tr).1 with | none => exact Or.inl rfl | some a => exact hf a

private theorem newRandoms_head_32 {tr tr' : ExecTrace} (hd : Draws32First tr tr')
    {m : DY.Bytes} {k : Nat} {rest : List (DY.Bytes × Nat)}
    (h : DY.Libsignal.Composed.Refinement.newRandoms tr tr' = (m, k) :: rest) :
    m = randTerm tr.length 32 := by
  rcases hd with rfl | ⟨e, he, h32⟩
  · simp [DY.Libsignal.Composed.Refinement.newRandoms, DY.Libsignal.Composed.Refinement.newIndices] at h
  · have hlt := lt_length_of_at?_some he
    unfold DY.Libsignal.Composed.Refinement.newRandoms DY.Libsignal.Composed.Refinement.newIndices at h
    rw [show tr'.length - tr.length = (tr'.length - tr.length - 1) + 1 by omega,
      List.range'_succ, List.filterMap_cons, he] at h
    simp only [Option.map_some, List.cons.injEq, Prod.mk.injEq] at h
    rw [← h.1.1, h32]

theorem ptEntry_mem_vis_is_randTerm32
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      ∀ v ∈ vis, v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32] := by
  have hexp : ∀ tr tr' v, v ∈ DY.Libsignal.Composed.Refinement.exposures tr tr' → v.kind ≠ .pt := by
    intro tr tr' v hv
    rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hv
    · unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj; split at hj <;> (try cases hj) <;> (intro h; cases h)
    · unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj; split at hj <;> (try cases hj) <;> (intro h; cases h)
  have hstep_pt : ∀ s tr w v, v ∈ stepView s tr w → v.kind = .pt → ∃ ts, v.terms = [randTerm ts 32] := by
    intro s tr w v hv hpt
    unfold stepView at hv
    rcases List.mem_append.mp hv with hv | hv
    · have hv' : v ∈ (match s with
          | .aliceStart _ _ _ _ h => DY.Libsignal.Composed.Refinement.aliceVis tr (s.next tr) h
          | .bobStart b _ kh _ mh _ _ => DY.Libsignal.Composed.Refinement.bobVis tr (s.next tr) mh
              (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr)
          | .messageEncrypt _ stateIdx _ _ =>
            DY.Libsignal.Composed.Refinement.encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr)) ++
            DY.Libsignal.Composed.Refinement.encSendEntry tr (s.next tr) stateIdx w
          | .messageEncryptAbort _ _ =>
            DY.Libsignal.Composed.Refinement.encDraws (DY.Libsignal.Composed.Refinement.newRandoms tr (s.next tr))
          | .messageDecrypt _ stateIdx msgIdx _ _ | .messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
            DY.Libsignal.Composed.Refinement.decVis tr (s.next tr) stateIdx msgIdx w
          | _ => []) := by
        by_cases hok : s.ok tr = true
        · simp only [hok, ↓reduceIte] at hv; exact hv
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hv; exact hv.1
      cases s with
      | aliceStart _ _ _ _ h =>
        unfold DY.Libsignal.Composed.Refinement.aliceVis at hv'
        rcases List.mem_cons.mp hv' with rfl | hv'
        · cases hpt
        · generalize DY.Libsignal.Composed.Refinement.eventIdx _ _ _ = done at hv'
          generalize (DY.Libsignal.Composed.Refinement.newRandoms tr _).map Prod.fst = rs at hv'
          cases rs with
          | nil => cases hv'
          | cons _ rest =>
            cases rest with
            | nil => simp only [DY.Libsignal.Composed.Refinement.aliceDraws, List.mem_singleton] at hv'; subst hv'; cases hpt
            | cons _ _ =>
              simp only [DY.Libsignal.Composed.Refinement.aliceDraws, List.mem_cons, List.mem_append,
                DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_map] at hv'
              rcases hv' with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | bobStart _ _ _ _ _ _ _ =>
        unfold DY.Libsignal.Composed.Refinement.bobVis at hv'
        simp only [List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at hv'
        rcases hv' with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | messageEncrypt me stateIdx cl pq =>
        dsimp only at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr ((Step.messageEncrypt me stateIdx cl pq).next tr) with
          | nil => rw [hnr] at hv'; cases hv'
          | cons hd tl =>
            rw [hnr] at hv'
            rcases List.mem_cons.mp hv' with rfl | hv'
            · have hd32 : Draws32First tr ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
                unfold Step.next Step.toInput
                rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, cl, pq) tr]
                dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability, DY.ReachabilityConfig.make]
                unfold DY.Libsignal.TripleRatchet.messageEncrypt
                refine readOnly_bind_draws32
                  (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr (Inv := (· = tr)) me stateIdx tr rfl) fun _ =>
                  readOnly_bind_draws32
                    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP (Inv := (· = tr)) _ tr rfl) fun _ =>
                  genRand_bind_draws32 _ tr
              exact ⟨tr.length, by rw [newRandoms_head_32 hd32 hnr]⟩
            · simp only [List.mem_map] at hv'; obtain ⟨_, _, rfl⟩ := hv'; cases hpt
        · unfold DY.Libsignal.Composed.Refinement.encSendEntry at hv'
          cases hls : DY.Libsignal.Composed.Refinement.lastSent tr ((Step.messageEncrypt me stateIdx cl pq).next tr) with
          | none => rw [hls] at hv'; cases hv'
          | some _ =>
            rw [hls] at hv'; dsimp only at hv'
            split at hv'
            · simp only [List.mem_singleton] at hv'; subst hv'; cases hpt
            · simp only [List.mem_singleton] at hv'; subst hv'; cases hpt
            · cases hv'
      | messageEncryptAbort me stateIdx =>
        dsimp only at hv'
        cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr ((Step.messageEncryptAbort me stateIdx).next tr) with
        | nil => rw [hnr] at hv'; cases hv'
        | cons hd tl =>
          rw [hnr] at hv'
          rcases List.mem_cons.mp hv' with rfl | hv'
          · have hd32 : Draws32First tr ((Step.messageEncryptAbort me stateIdx).next tr) := by
              unfold Step.next Step.toInput
              rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr]
              dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, DY.ReachabilityConfig.make]
              unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
              exact readOnly_bind_draws32
                (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr (Inv := (· = tr)) me stateIdx tr rfl) fun _ =>
                genRand_bind_draws32 _ tr
            exact ⟨tr.length, by rw [newRandoms_head_32 hd32 hnr]⟩
          · simp only [List.mem_map] at hv'; obtain ⟨_, _, rfl⟩ := hv'; cases hpt
      | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
        unfold DY.Libsignal.Composed.Refinement.decVis at hv'
        simp only [List.mem_append, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at hv'
        rcases hv' with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hpt
      | _ => cases hv'
    · exact False.elim (hexp tr (s.next tr) v hv hpt)
  intro initIds bobBk tr ss evs vis hM
  induction hM with
  | nil _ => intro _ hv; cases hv
  | clear _ ih | run0 _ _ _ ih => exact ih
  | @run1 _ _ tr₀ pre₀ s₀ _ _ _ _ _ _ hrm _ ih =>
    intro v hv hpt
    rcases List.mem_append.mp hv with hv | hv
    · rw [hrm.2.2.2.2.2.2.1] at hv; exact hstep_pt s₀ (runSteps pre₀ tr₀) _ v hv hpt
    · exact ih v hv hpt
  | @env _ _ _ _ _ _ ev₀ _ _ _ _ hem _ ih =>
    intro v hv hpt
    rcases List.mem_append.mp hv with hv | hv
    · cases ev₀ with
      | leak _ _ =>
        obtain ⟨_, _, _, _, v', rfl, hbm⟩ := hem
        simp only [List.mem_singleton] at hv; subst hv; have := hbm.1; rw [hpt] at this; cases this
      | breakDH | breakKEM => rw [hem.2] at hv; cases hv
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, _, v', rfl, hbm⟩ := hem
        simp only [List.mem_singleton] at hv; subst hv; have := hbm.1; rw [hpt] at this; cases this
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih v hv hpt

theorem plaintextTermsKg_is_randTerm
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds bobBk tr ss evs vis}
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ u ∈ plaintextTermsKg vis, ∃ ts n, u = randTerm ts n := by
  intro u hu
  obtain ⟨v, hv, hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨hv_mem, hv_pt⟩ := List.mem_filter.mp hv
  obtain ⟨ts, hts⟩ := ptEntry_mem_vis_is_randTerm32 hM v hv_mem (beq_iff_eq.mp hv_pt)
  rw [hts, List.mem_singleton] at hu'
  exact ⟨ts, 32, hu'⟩

theorem trunc8_not_mem_plaintextTermsKg
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds bobBk tr ss evs vis}
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (x : DY.Bytes) :
    DY.Trunc.trunc8 x ∉ plaintextTermsKg vis := by
  intro hmem
  obtain ⟨ts, n, heq⟩ := plaintextTermsKg_is_randTerm hM _ hmem
  have hv := congrArg (fun b => b.view? DY.Trunc.Trunc8.SubF) heq
  change (({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF =
    (({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack).view? DY.Trunc.Trunc8.SubF at hv
  rw [DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF),
    DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF _] at hv
  cases hv

private theorem macKdfSafeTRPq_trunc8_inv {T : ExecTrace} {inp : DY.Bytes}
    (hs : Symbolic.Swarm.CREF.TR.G1.MacKdfSafeTRPq T (DY.Trunc.trunc8 inp)) :
    Symbolic.Swarm.CREF.TR.G1.TruncInputValidTRPq T inp :=
  (Symbolic.Swarm.CREF.TR.G1.macKdfSafeTRPq_trunc8_iff inp).mp hs

/-- One-step reuse of `MacKdfSafeTRPq.macKdfSafeTRPq_of_attackerKnows_reachable` to prove any
honestly constructed `trunc8` MAC carries a non-empty `Spqr.SendMsg` payload (`spqrEmptyMsg = false`). -/
theorem spqrEmptyMsg_false_of_honest_trunc8
    {T : ExecTrace} (hreach : T.Reachable reachability)
    {pqSalt' seed' myIk' peerIk' a' m' pqMsg' : DY.Bytes} {ns' pn' : UInt32}
    (htrunc_ak : (DY.Trunc.trunc8 (DY.Libsignal.TripleRatchet.hmac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').macKey
      (DY.Concat.concat myIk' (DY.Concat.concat peerIk'
        (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
          (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').cipherKey
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').iv m')
          pqMsg'))))).AttackerKnows T)
    (hnot_inp : ¬ (DY.Libsignal.TripleRatchet.hmac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').macKey
      (DY.Concat.concat myIk' (DY.Concat.concat peerIk'
        (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
          (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').cipherKey
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').iv m')
          pqMsg')))).AttackerKnows T) :
    DY.Spqr.spqrEmptyMsg pqMsg' = false := by
  have hvalid := macKdfSafeTRPq_trunc8_inv
    (Symbolic.Swarm.CREF.TR.G1.macKdfSafeTRPq_of_attackerKnows_reachable hreach htrunc_ak)
  unfold Symbolic.Swarm.CREF.TR.G1.TruncInputValidTRPq at hvalid
  rcases hvalid with hinp | ⟨pqSalt₂, seed₂, myIk₂, peerIk₂, a₂, ns₂, pn₂, m₂, st₂, coins₂, heq⟩
  · exact False.elim (hnot_inp hinp)
  · have hconcat := (Symbolic.Swarm.CREF.TR.G1.kdfExtract_injective heq).2
    have hwire := (Symbolic.Swarm.CREF.TR.concat_inj_parts
      (Symbolic.Swarm.CREF.TR.concat_inj_parts hconcat).2).2
    have hv1 : DY.Bytes.view? (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn'
        (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').cipherKey
          (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').iv m') pqMsg')
        DY.TrWire.TrWireMsg.SubF = some
          { version := DY.Libsignal.TripleRatchet.messageVersion, senderRatchetKey := DY.DiffieHellman.dhPk a',
            counter := ns', previousCounter := pn',
            ciphertext := DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').cipherKey
              (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt' seed').iv m',
            pqRatchet := pqMsg', encodingVariation := DY.TrWire.canonicalVariation } :=
      DY.BytesView.view_pack _
    have hv2 : DY.Bytes.view? (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a₂) ns₂ pn₂
        (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₂ seed₂).cipherKey
          (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₂ seed₂).iv m₂)
        ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
        DY.TrWire.TrWireMsg.SubF = some
          { version := DY.Libsignal.TripleRatchet.messageVersion, senderRatchetKey := DY.DiffieHellman.dhPk a₂,
            counter := ns₂, previousCounter := pn₂,
            ciphertext := DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₂ seed₂).cipherKey
              (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₂ seed₂).iv m₂,
            pqRatchet := ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes).pack,
            encodingVariation := DY.TrWire.canonicalVariation } :=
      DY.BytesView.view_pack _
    rw [hwire, hv2] at hv1; injection hv1 with hv1
    have hpq_eq : pqMsg' = ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
      (congrArg DY.TrWire.TrWireMsg.SubF.pqRatchet hv1).symm
    rw [hpq_eq]
    dsimp only [DY.Spqr.spqrEmptyMsg, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
    rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ st := st₂, coins := coins₂ } : DY.Spqr.SendMsg.SubF DY.Bytes)]

/-! ## 6. Receiver-Counter Freshness (`rfs_RF` / `TRRecvFreshAllKg`) via `FreshStepInit` + `By2SupplyA` -/

abbrev RkNodupP (st : TRState) : Prop :=
  (st.recv.map RecvChain.ratchetKey).Nodup

theorem rfs_RF_and_rkNodup_of_appendsOnlyEnv {ks : KeygenSetup} {t t' : ExecTrace}
    (h : AppendsOnlyEnv t t')
    (hf : rfs_RF (dummySetupOfKg ks) t)
    (hnd : TraceStatesP RkNodupP t) :
    rfs_RF (dummySetupOfKg ks) t' ∧ TraceStatesP RkNodupP t' := by
  have hst_eq : ∀ i, (t'.at? i : Option TrStE) = (t.at? i : Option TrStE) := fun i => by
    by_cases hlt : i < t.length
    · exact at?_mono_of_le h.1 hlt
    · by_cases hlt' : i < t'.length
      · have h1 : (t'.at? i : Option TrStE) = none := by
          simp only [DY.Trace.at?, hlt', ↓reduceDIte]; exact (h.2 i hlt' (Nat.le_of_not_lt hlt)).1
        rw [h1, Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le t (Nat.le_of_not_lt hlt)]
      · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le t' (Nat.le_of_not_lt hlt'),
          Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le t (Nat.le_of_not_lt hlt)]
  have htr_imp : ∀ (ev : TREvent) i, ¬ Symbolic.Proofs.Keygen.SlotEnv.IsTrExposureEvKg ev →
      t'.EventLoggedAt ev i → t.EventLoggedAt ev i := fun ev i hne hlog => by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
    have hlt' := lt_length_of_at?_some hlog
    by_cases hlt : i < t.length
    · rwa [at?_mono_of_le h.1 hlt] at hlog
    · simp only [DY.Trace.at?, hlt', ↓reduceDIte] at hlog
      exact False.elim (hne ((h.2 i hlt' (Nat.le_of_not_lt hlt)).2.1 _ hlog))
  refine ⟨fun q stateIdx st hq hget hcur => ?_, ?_⟩
  · have hget0 : ((DY.PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run t).1 = some st := by
      rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst] at hget ⊢; rwa [hst_eq stateIdx] at hget
    have hcur0 : isCurrentSnapshot t stateIdx = true :=
      Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_le_rfb1 h.1
        (lt_length_of_at?_some (Symbolic.Swarm.CREF.TR.at?_of_getLocalState_rfb1 hget0)) hcur
    obtain ⟨hcf, hsr⟩ := hf q stateIdx st hq hget0 hcur0
    exact ⟨Symbolic.Swarm.CREF.TR.trRecvCountersFresh_of_imp
        (fun _ _ _ _ _ _ => htr_imp _ _ (fun h => by cases h))
        (fun _ _ _ _ _ _ => htr_imp _ _ (fun h => by cases h)) hcf,
      Symbolic.Swarm.CREF.TR.trSkippedRIdxChainRel_of_imp
        (fun _ _ _ _ _ _ => htr_imp _ _ (fun h => by cases h)) hsr⟩
  · exact traceStatesP_of_at? fun i e hat => traceStatesP_at?_st hnd (by rwa [← hst_eq i])

private theorem bobHandshake_run_keys_pqsk {T : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA ekIdx ctIdx : Nat}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (ho : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o) :
    DY.X25519.isCanonicalKey o.ek = true ∧
    T.getMessageSentAt ekIdx = some o.ek ∧
    T.getMessageSentAt ctIdx = some o.ct ∧
    ∃ (sB sS sQ dh1 : DY.Bytes) (dh4 : Option DY.Bytes),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt T b { kind := .pqPrekey, sk := sQ } kh.pqspk ∧
      o.keys = DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm dh1
        (DY.X25519.agree o.ek sB) (DY.X25519.agree o.ek sS) dh4
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sQ o.ct)).getD
          (DY.PQKem.kemRejKey sQ o.ct))) := by
  classical
  let Goal : Prop :=
    DY.X25519.isCanonicalKey o.ek = true ∧ T.getMessageSentAt ekIdx = some o.ek ∧
    T.getMessageSentAt ctIdx = some o.ct ∧
    ∃ (sB sS sQ dh1 : DY.Bytes) (dh4 : Option DY.Bytes),
      Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStoredAt T b { kind := .pqPrekey, sk := sQ } kh.pqspk ∧
      o.keys = DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm dh1
        (DY.X25519.agree o.ek sB) (DY.X25519.agree o.ek sS) dh4
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sQ o.ct)).getD (DY.PQKem.kemRejKey sQ o.ct)))
  let Inv (t : ExecTrace) : Prop := t = T ∨ Goal
  let f (o' : DY.Libsignal.PQXDH.BobHandshakeOut) : Traceful Unit :=
    if o' = o then DY.Random.genRand 32 >>= fun _ => pure () else pure ()
  have hstep : Inv (((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run T).2.val) := by
    refine Symbolic.Swarm.COMPOSED.CompTrace.bind_bobHandshake_at b a kh regIdxA ekIdx ctIdx T
      (Or.inl rfl) fun ikB spkSk pqsk opkSk ikA _ ek ct _ keys _ _ hpq _ _ hek hct hcan hagree => ?_
    dsimp only [f]; split
    · rename_i heq; subst heq; refine Or.inr ⟨hcan, ?_, ?_, ikB, spkSk, pqsk, DY.X25519.agree ikA spkSk,
        opkSk.map (DY.X25519.agree ek ·), hpq, ?_⟩
      · rw [DY.Trace.getMessageSentAt_eq_1, hek]
      · rw [DY.Trace.getMessageSentAt_eq_1, hct]
      · unfold DY.Libsignal.PQXDH.bobAgreement at hagree; exact (Option.some.inj hagree).symm
    · exact Or.inl (by rw [DY.Traceful.run_eq_1]; rfl)
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, ho] at hstep; dsimp only at hstep
  rw [Symbolic.Swarm.CREF.TR.bobHandshake_run_snd] at hstep; dsimp only [f] at hstep
  rw [ite_eq_left_iff.mpr fun h => absurd rfl h] at hstep
  have htr_eq : (((DY.Random.genRand 32 >>= fun _ => pure () : Traceful Unit).run T).2.val) =
      T.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32) := by
    simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]; rfl
  rw [htr_eq] at hstep
  rcases hstep with heq | hgoal
  · have hlen := congrArg DY.Trace.length heq; simp [append_length] at hlen
  · exact hgoal

private theorem bobStart_sid_fresh_of_runMatches
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ev : DY.Libsignal.HwEvents.RunEvent} {v : List VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    (hreach : T.Reachable reachability)
    (hrm : RunMatchesKeygen interp kemKeyGen ks S g T (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)
      ev v initIds bobBk)
    {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (ho : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA mh.ek mh.ct).run T).1 = some o)
    (rkey : DY.Bytes) :
    let s : DY.Libsignal.TripleRatchet.SessionInfo :=
      ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
    ((∀ seed pqSalt n r pIdx i, ¬ T.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i) ∧
      (∀ pk n seed r srcIdx i, ¬ T.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i)) ∧
    (∀ q j st, ((DY.PersistentLocalState.getLocalState q j : Traceful TRState).run T).1 = some st →
      st.sessionInfo q ≠ s) := by
  intro s
  have hno : ∀ d, ¬ T.EventLogged (DY.Libsignal.Composed.ComposedEvent.HandshakeSession s d) := by
    intro d hhs
    obtain ⟨pk₁, a₁, ikB₁, ikA₁, spk₁, pqpk₁, ek₁, ct₁, opk₁, keys₁, hbd₁, hsid₁⟩ :=
      Symbolic.Swarm.CREF.TR.bobSessionSidInv_of_reachable hreach s d hhs rfl
    have hrk_eq : o.keys.rk = keys₁.rk := (Symbolic.Swarm.CREF.TR.concat_inj_parts hsid₁).2
    obtain ⟨hcan₂, hek₂_at, hct₂_at, sB₂, sS₂, sQ₂, dh1₂, dh4₂, hpq₂_at, hkeys₂⟩ :=
      bobHandshake_run_keys_pqsk ho
    have hfacts₁ := (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach).bobDone
      _ _ _ _ _ _ _ _ _ _ _ hbd₁
    have hek_eq : ek₁ = o.ek :=
      Symbolic.Swarm.CREF.TR.bobDone_ek_eq_of_rk_eq_out hfacts₁ hcan₂ hkeys₂ hrk_eq.symm
    obtain ⟨sB₁, sS₁, sQ₁, o₁, e₁, _, _, _, _, _, hpqpk₁_eq, _, _, _, he₁_eq, hkeys₁, _, _⟩ := hfacts₁
    have hrk_kdf : (DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm dh1₂
        (DY.X25519.agree o.ek sB₂) (DY.X25519.agree o.ek sS₂) dh4₂
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sQ₂ o.ct)).getD
          (DY.PQKem.kemRejKey sQ₂ o.ct)))).rk =
      (DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm (DY.X25519.agree ikA₁ sS₁)
        (DY.X25519.agree ek₁ sB₁) (DY.X25519.agree ek₁ sS₁)
        (o₁.map (DY.X25519.agree ek₁ ·)) e₁)).rk := by
      rw [← hkeys₂, ← hkeys₁]; exact hrk_eq
    have hikm_eq := Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_rk_inj hrk_kdf
    have hncat : ∀ (sk ct : DY.Bytes),
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sk ct)).getD
          (DY.PQKem.kemRejKey sk ct)).view? DY.Concat.Concat.SubF = none := fun sk ct => by
      cases hdec : DY.PQKem.kemDecap sk ct with
      | some ss =>
        obtain ⟨e, _, hss⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp hdec
        simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_some, hss]
        exact Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_kemEncap_snd _ _
      | none =>
        simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_none]
        exact Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_kemRejKey _ _
    have hss_eq := (Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj
      (hncat sQ₂ o.ct) (he₁_eq ▸ hncat sQ₁ ct₁) hikm_eq).2.2.2.2
    rw [he₁_eq] at hss_eq
    have hpqpk_eq : pqpk₁ = DY.PQKem.kemPk sQ₂ := by
      rw [hpqpk₁_eq]
      cases h2 : DY.PQKem.kemDecap sQ₂ o.ct with
      | some ss₂ =>
        obtain ⟨_, _, hss₂⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp h2
        cases h1 : DY.PQKem.kemDecap sQ₁ ct₁ with
        | some ss₁ =>
          obtain ⟨_, _, hss₁⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp h1
          simp only [h2, h1, DY.Libsignal.PQXDH.errToOption, Option.getD_some, hss₂, hss₁] at hss_eq
          exact (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemEncap_snd_inj hss_eq).1.symm
        | none =>
          simp only [h2, h1, DY.Libsignal.PQXDH.errToOption, Option.getD_some, Option.getD_none, hss₂] at hss_eq
          exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ hss_eq.symm)
      | none =>
        cases h1 : DY.PQKem.kemDecap sQ₁ ct₁ with
        | some ss₁ =>
          obtain ⟨_, _, hss₁⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp h1
          simp only [h2, h1, DY.Libsignal.PQXDH.errToOption, Option.getD_some, Option.getD_none, hss₁] at hss_eq
          exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ hss_eq)
        | none =>
          simp only [h2, h1, DY.Libsignal.PQXDH.errToOption, Option.getD_none] at hss_eq
          rw [(Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_inj.mp hss_eq).1]
    have ⟨_, _, hfits, _, hok, _, hv_eq, inp, _, _, hv_cons, hinp_bm, _, _, _, hpath⟩ := hrm
    obtain ⟨peer, hcmd⟩ : ∃ peer, ev.cmd = .recv peer := by
      cases hc : ev.cmd <;> rw [hc] at hfits <;> first | exact ⟨_, rfl⟩ | exact False.elim hfits
    have hinp_eq : inp = ⟨.recv,
        DY.Libsignal.Composed.Refinement.received T [mh.ek, mh.ct, mh.msg] ++
          (DY.Libsignal.Composed.Refinement.bobOpkPk b kh T).toList, .preKeyRecv, none⟩ := by
      rw [hv_cons] at hv_eq
      unfold stepView DY.Libsignal.Composed.Refinement.bobVis at hv_eq
      simp only [hok, ↓reduceIte] at hv_eq; exact (List.cons.inj hv_eq).1
    have ⟨msg_t, hrec_list⟩ : ∃ msg_t, DY.Libsignal.Composed.Refinement.received T [mh.ek, mh.ct, mh.msg] = [o.ek, o.ct, msg_t] := by
      unfold DY.Libsignal.Composed.Refinement.received
      simp only [List.filterMap_cons, List.filterMap_nil, hek₂_at, hct₂_at]
      cases hm_at : T.getMessageSentAt mh.msg with
      | some msg_t => exact ⟨msg_t, rfl⟩
      | none =>
        exfalso
        have hok' := (stepIn_ok DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) T).symm.trans hok
        dsimp only [DY.Libsignal.Composed.bobStart.reachability, DY.ReachabilityConfig.make] at hok'
        rw [DY.Libsignal.Composed.bobStart_eq_inline, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, ho] at hok'
        dsimp only at hok'
        rw [Symbolic.Swarm.CREF.TR.bobHandshake_run_snd, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hok'
        have hm_at' : (T.at? mh.msg : Option DY.Network.ExecEntryT) = none := by
          rw [DY.Trace.getMessageSentAt_eq_1] at hm_at
          cases hat : (T.at? mh.msg : Option DY.Network.ExecEntryT) with
          | none => rfl | some _ => rw [hat] at hm_at; cases hm_at
        have hnone : ((DY.Libsignal.TripleRatchet.receiveSignalMsg mh.msg).run T).1 = none := by
          unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
          rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.Network.receiveMessage_eq_1,
            Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.getEntry_eq_1, DY.Traceful.run_mk, hm_at']
        rw [hnone] at hok'; cases hok'
    have hbm_pr : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvMatchesKeygen interp ks S g ev.input [o.ek, o.ct, msg_t] := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.BytesMatchEntryKeygen
        DY.Libsignal.Composed.Refinement.Keygen.inputKindKg at hinp_bm
      rw [hcmd, hinp_eq, hrec_list] at hinp_bm
      cases hbo : DY.Libsignal.Composed.Refinement.bobOpkPk b kh T <;> rw [hbo] at hinp_bm <;> exact hinp_bm.2.1
    obtain ⟨p, hp_parse, hp_bk, _⟩ := hbm_pr
    obtain ⟨_, hfresh, hpq_key, _⟩ := hpath p hp_parse
    have hget_eq_pq : ∀ pqskTerm,
        ((DY.Libsignal.PQXDH.getKey ks.bob kh.pqspk .pqPrekey).run T).1 = some pqskTerm → sQ₂ = pqskTerm := fun pqskTerm hget => by
      unfold DY.Libsignal.PQXDH.getKey at hget
      rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_pq_fst, hpq₂_at] at hget
      dsimp only at hget
      by_cases hbq : b = ks.bob
      · simp only [hbq, ↓reduceIte] at hget
        rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hget
        simp only [_root_.guard, ↓reduceIte, DY.Traceful.run_pure, Option.some.injEq] at hget; exact hget
      · simp only [hbq, ↓reduceIte] at hget; cases hget
    unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg at hfresh
    cases hkid : p.kyberPreKeyId with
    | none => rw [hkid] at hfresh; exact hfresh
    | some kid =>
      rw [hkid] at hfresh
      have hd_lt : d < T.length := by rw [DY.Trace.EventLoggedAt_eq_1] at hbd₁; exact lt_length_of_at?_some hbd₁
      have hget_bd : T.getEventAt PQXDHEvent d = some (.BobDone b a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁) := by
        rw [DY.Trace.getEventAt_eq_1]; rw [DY.Trace.EventLoggedAt_eq_1] at hbd₁; rw [hbd₁]
      by_cases h1 : kid = 1#32
      · subst h1; simp only [↓reduceIte] at hfresh
        have hsQ₂_eq := hget_eq_pq _ (hpq_key 1#32 (randTerm 16 64) hkid (by simp [DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm?]))
        have hek₁_lr : ek₁ ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg T := by
          unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
          refine List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, ?_⟩
          rw [hget_bd, hpqpk_eq, hsQ₂_eq]; simp
        exact hfresh ek₁ hek₁_lr (hp_bk.trans (by rw [hek_eq]))
      · simp only [h1, ↓reduceIte] at hfresh
        cases hpqt : DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks kid with
        | none => rw [hpqt] at hfresh; exact hfresh
        | some pqskTerm =>
          rw [hpqt] at hfresh
          have hsQ₂_eq := hget_eq_pq pqskTerm (hpq_key kid pqskTerm hkid hpqt)
          have hpq_mem : DY.PQKem.kemPk pqskTerm ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg T := by
            unfold DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
            refine List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, ?_⟩
            rw [hget_bd, hpqpk_eq, hsQ₂_eq]
          exact hfresh hpq_mem
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  refine ⟨⟨fun _ _ _ _ _ i hev => ?_, fun _ _ _ _ _ i hev => ?_⟩, fun q j st hst hs => ?_⟩
  · obtain ⟨d, _, hd, _⟩ := horig.mkSession _ _ _ _ _ _ _ ⟨i, hev⟩; exact hno d hd
  · obtain ⟨d, _, hd, _⟩ := (horig.skippedOK _ _ _ _ _ _ ⟨i, hev⟩).2; exact hno d hd
  · obtain ⟨d, _, hd, _⟩ := (horig.storedOK q st j
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)).2.2.1
    exact hno d (hs ▸ hd)

theorem trRecvFreshAllKg_of_matchesEventsAtKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds bobBk tr ss evs vis},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      tr.Reachable reachability → StepsWF ss tr →
      rfs_RF (dummySetupOfKg ks) tr → TraceStatesP RkNodupP tr →
      rfs_RF (dummySetupOfKg ks) (runSteps ss tr) ∧ TraceStatesP RkNodupP (runSteps ss tr)
  | _, _, tr, ss, _, _, .nil hinv, _, _, hf, hnd =>
    rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible ss tr hinv) hf hnd
  | _, _, _, _, _, _, .clear hrest, hreach, hwf, hf, hnd =>
    trRecvFreshAllKg_of_matchesEventsAtKeygen hrest hreach hwf hf hnd
  | _, _, tr, _, _, _, .run0 hpre _ hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible _ tr hpre) hf hnd
    simpa only [runSteps_append] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest (runSteps_reachable _ hreach hwf.1) hwf.2 hf1 hnd1
  | _, _, tr, _, _, _, .env (s := s) hpre hem hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible _ tr hpre) hf hnd
    have hreach1 := runSteps_reachable _ hreach hwf.1
    obtain ⟨hs_pre, _, hs_rest⟩ := hwf.2
    obtain ⟨hf2, hnd2⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_envMatchesKeygen hem) hf1 hnd1
    simpa only [runSteps_append, runSteps] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest (DY.Trace.Reachable.Step s.toInput hs_pre hreach1) hs_rest hf2 hnd2
  | _, _, tr, _, _, _, .run1 (pre := pre) (s := s) hpre hrm hrest, hreach, hwf, hf, hnd => by
    rw [stepsWF_append_iff] at hwf
    obtain ⟨hf1, hnd1⟩ := rfs_RF_and_rkNodup_of_appendsOnlyEnv (appendsOnlyEnv_of_all_invisible pre tr hpre) hf hnd
    have hreach1 := runSteps_reachable pre hreach hwf.1
    obtain ⟨hs_pre, _, hs_rest⟩ := hwf.2
    let tr1 := runSteps pre tr
    have hreach2 : (s.next tr1).Reachable reachability := DY.Trace.Reachable.Step s.toInput hs_pre hreach1
    have hstep : rfs_RF (dummySetupOfKg ks) (s.next tr1) ∧ TraceStatesP RkNodupP (s.next tr1) := by
      cases s with
      | aliceStart a b idIdx regB bh =>
        have hA : ∀ L, tr1.length ≤ L → ∀ (rk : DY.Bytes) (s : DY.Libsignal.TripleRatchet.SessionInfo),
            s.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (Symbolic.Swarm.COMPOSED.CompTrace.mkRand L 32)) rk →
            Symbolic.Swarm.CREF.TR.rfs_NoRecvEv tr1 s := fun L hL rk s hs =>
          Symbolic.Swarm.CREF.TR.trRecvSid_fresh_of_not_stampsLt interp S g hreach1 hL
            (hs ▸ Symbolic.Swarm.CREF.TR.rfsi_not_stampsLt_aliceSid interp S g L rk)
        refine ⟨?_, ?_⟩
        · rw [step_next_aliceStart]
          exact Symbolic.Swarm.CREF.TR.rfs_RF_aliceStart (dummySetupOfKg ks) tr1 a b idIdx regB bh hf1 hA
        · rw [step_next_eq_move_next rfl tr1]; exact traceStatesP_rk_move_next _ tr1 hnd1
      | bobStart b a kh regA mh pqIdx spqrIdx =>
        refine ⟨?_, ?_⟩
        · rw [step_next_bobStart]
          exact rfs_RF_bobStart (dummySetupOfKg ks) tr1 b a kh regA mh pqIdx spqrIdx hf1
            (fun o ho rkey => bobStart_sid_fresh_of_runMatches hreach1 hrm ho rkey)
        · rw [step_next_eq_move_next rfl tr1]; exact traceStatesP_rk_move_next _ tr1 hnd1
      | messageEncrypt me stIdx cLen pqIdx =>
        have hm := step_next_eq_move_next (s := .messageEncrypt me stIdx cLen pqIdx) rfl tr1
        rw [hm] at hreach2 ⊢
        exact ⟨trRecvFreshAllAt_encrypt_next me stIdx cLen pqIdx none hreach2 hf1,
          traceStatesP_rk_move_next _ tr1 hnd1⟩
      | messageEncryptAbort me stIdx =>
        rw [step_next_eq_move_next (s := .messageEncryptAbort me stIdx) rfl tr1]
        exact ⟨trRecvFreshAllAt_encryptAbort_next me stIdx hf1, traceStatesP_rk_move_next _ tr1 hnd1⟩
      | messageDecrypt me stIdx msgIdx pqIdx spqrIdx =>
        have hm := step_next_eq_move_next (s := .messageDecrypt me stIdx msgIdx pqIdx spqrIdx) rfl tr1
        rw [hm] at hreach2 ⊢
        exact ⟨trRecvFreshAllAt_decrypt_next
            (fun st hst => traceStatesP_at?_st hnd1 (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst))
            hreach2 hf1,
          traceStatesP_rk_move_next _ tr1 hnd1⟩
      | messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
        have hm := step_next_eq_move_next (s := .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx) rfl tr1
        rw [hm] at hreach2 ⊢
        exact ⟨trRecvFreshAllAt_decryptSkipped_next hreach2 hf1, traceStatesP_rk_move_next _ tr1 hnd1⟩
      | _ => exact False.elim (by have hcls := hrm.1; simp [Step.cls] at hcls)
    simpa only [runSteps_append, runSteps] using
      trRecvFreshAllKg_of_matchesEventsAtKeygen hrest hreach2 hs_rest hstep.1 hstep.2

theorem trRecvFreshAllKg_of_explains
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    rfs_RF (dummySetupOfKg ks) (runTraceN ks ss) := by
  have hf0 : rfs_RF (dummySetupOfKg ks) (setupTraceN ks) := fun q idx st _ hget _ =>
    False.elim (noTRStored_setupTraceN ks q st idx
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hget))
  have hnd0 : TraceStatesP RkNodupP (setupTraceN ks) := traceStatesP_setupTraceN ks
  exact (trRecvFreshAllKg_of_matchesEventsAtKeygen hE.2.2.2.2 hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1 hf0 hnd0).1

/-! ## 12. `SpqrInitDirOK`, `SerIkRand32Ok`, `SpineRkK`, `HonestSkelUniq`, & KDF Inversion on `runTraceN` -/

theorem trStateStoredAt_of_mem_availableStatesKeygen {ks : KeygenSetup} {tr : ExecTrace}
    {st : TRState} (hst : st ∈ availableStatesKeygen ks tr) :
    ∃ p idx, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st idx tr := by
  unfold availableStatesKeygen DY.Libsignal.Composed.Refinement.Keygen.storedStatesN
    DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨⟨⟨p, st'⟩⟩, hat, heq⟩ := he; subst heq
  exact ⟨p, j, hat⟩

theorem traceStatesP_dir_runTraceN (ks : KeygenSetup) (ss : List Step) :
    TraceStatesP (fun st => Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr)
      (runTraceN ks ss) := by
  have hstep : ∀ (s : Step) (tr : ExecTrace),
      TraceStatesP (fun st => Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr) tr →
      TraceStatesP (fun st => Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr) (s.next tr) := by
    intro s tr htr
    rcases step_next_classify s tr with ⟨m, hm, _⟩ | hself | ⟨p, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, i, rfl⟩ | ⟨b, rfl⟩ | ⟨p, sk, rfl⟩
    · rw [hm]; exact Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.traceStatesP_dir_move_next m tr htr
    · rw [hself]; exact htr
    · rw [step_next_registerIdentity]; exact (tracefulP_registerIdentity p tr htr).1
    · rw [step_next_genSignedPrekey]; exact (tracefulP_genSignedPrekey b i tr htr).1
    · rw [step_next_genPQPrekey]; exact (tracefulP_genPQPrekey b i tr htr).1
    · rw [step_next_genOneTimePrekey]; exact (tracefulP_genOneTimePrekey b tr htr).1
    · rw [step_next_registerCorruptIdentity]
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact ((TracefulP.bind (TracefulP.requireTracePredicate _) fun _ _ =>
        TracefulP.bind (TracefulP.receiveMessage _) fun _ _ =>
        TracefulP.bind (TracefulP.logEventPQ _) fun _ _ =>
        TracefulP.logEventPQ _) tr htr).1
  have hrun : ∀ (xs : List Step) (tr : ExecTrace),
      TraceStatesP (fun st => Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr) tr →
      TraceStatesP (fun st => Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr) (runSteps xs tr) := by
    intro xs; induction xs with
    | nil => intro _ h; exact h
    | cons s xs ih => intro tr h; exact ih (s.next tr) (hstep s tr h)
  exact hrun ss (setupTraceN ks) (traceStatesP_setupTraceN ks)

theorem spqrInitDirOK_of_getLocalState_runTraceN (ks : KeygenSetup) (ss : List Step)
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceN ks ss)).1 = some st) :
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.SpqrInitDirOK st.spqr :=
  traceStatesP_at?_st (traceStatesP_dir_runTraceN ks ss)
    (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)

private def NoCorruptIdReg (tr : ExecTrace) : Prop :=
  ∀ p ikPk vk j, ¬ tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p ikPk vk false) j

private theorem noCorruptIdReg_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {e : E} (hne : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none)
    (h : NoCorruptIdReg tr) : NoCorruptIdReg (tr.append e) := fun p ikPk vk j hj =>
  h p ikPk vk j (Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other hne hj)

private theorem noCorruptIdReg_preserves_pqEv {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hne : ∀ p ikPk vk, ev ≠ .IdentityRegistered p ikPk vk false) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.ProtocolEvent.logEvent ev) := fun tr h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  intro p ikPk vk j hj
  rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same hj with h0 | ⟨_, heq⟩
  · exact h p ikPk vk j h0.2
  · exact hne p ikPk vk heq

private theorem noCorruptIdReg_preserves_trEv (ev : DY.Libsignal.TripleRatchet.TREvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.ProtocolEvent.logEvent ev) := fun tr h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_compEv (ev : DY.Libsignal.Composed.ComposedEvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.ProtocolEvent.logEvent ev) := fun tr h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1, DY.Traceful.run_eq_1]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_send (m : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Network.sendMessage m) := fun tr h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_genRand (sz : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Random.genRand sz) := fun tr h => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_storePQ (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.PersistentLocalState.storeLocalState p st) := fun tr h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_storeTR (p : Participant) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.PersistentLocalState.storeLocalState p st) := fun tr h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact noCorruptIdReg_append_other rfl h

private theorem noCorruptIdReg_preserves_logSkipped (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat),
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | _, _, k + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
      noCorruptIdReg_preserves_logSkipped s pk rIdx src _ _ k

private theorem noCorruptIdReg_preserves_logMkAndStore (me : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (dir : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (ctr : UInt32) (rIdx stIdx : Nat) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt ctr rIdx stIdx st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
    noCorruptIdReg_preserves_storeTR _ _

private theorem noCorruptIdReg_preserves_getKey (p : Participant) (i : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.getKey p i k) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i)
    fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _)
      fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem noCorruptIdReg_preserves_lookupId (p : Participant) (i : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.lookupIdentity p i) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun ⟨ev⟩ => ?_
  cases ev with
  | IdentityRegistered _ _ _ _ =>
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _)
      fun _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure

private theorem noCorruptIdReg_preserves_registerIdentity (p : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_pqEv (by intro _ _ _ h; cases h)) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    noCorruptIdReg_preserves_storePQ _ _

private theorem noCorruptIdReg_preserves_genSignedPrekey (b : Participant) (idH : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.genSignedPrekey b idH) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_pqEv (by intro _ _ _ h; cases h)) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_storePQ _ _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.pure _

private theorem noCorruptIdReg_preserves_genPQPrekey (b : Participant) (idH : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.genPQPrekey b idH) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_pqEv (by intro _ _ _ h; cases h)) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_storePQ _ _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.pure _

private theorem noCorruptIdReg_preserves_genOneTimePrekey (b : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  exact Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_pqEv (by intro _ _ _ h; cases h)) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_storePQ _ _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
    Preserves.pure _

private theorem noCorruptIdReg_preserves_genPrekeyPairs (p : Participant) (idH : Nat) :
    ∀ n, Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p idH n)
  | 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | k + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_genPrekeyPairs p idH k) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_genOneTimePrekey p) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_genPQPrekey p idH) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()

private theorem noCorruptIdReg_preserves_ensureRecvChain (st : TRState) (pk : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
  cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
  | some _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | none =>
    refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind ?_ fun ⟨_, _⟩ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with
    | none => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure
    | some _ =>
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem noCorruptIdReg_preserves_decryptInMemory (st : TRState)
    (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.TripleRatchet.decryptInMemory st msg pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.decryptInMemory
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  refine Preserves.bind (noCorruptIdReg_preserves_ensureRecvChain st msg.ratchetKey) fun x => ?_
  rcases x with ⟨st1, c, didR⟩; dsimp only
  cases DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with
  | none => exact Preserves.failure
  | some sc =>
    rcases sc with ⟨seed, c'⟩; dsimp only
    cases DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => exact Preserves.failure
    | some sk =>
      rcases sk with ⟨spqr', key⟩; dsimp only
      exact Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
        Preserves.bind (Preserves.receiveMessage pqIdx) fun _ =>
        Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
        Preserves.pure _

private theorem noCorruptIdReg_preserves_aliceHandshake (a b : Participant) (idIdx regB : Nat)
    (bh : DY.Libsignal.PQXDH.BundleHandles) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.PQXDH.aliceHandshake a b idIdx regB bh) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  refine Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun ikA =>
    Preserves.bind (noCorruptIdReg_preserves_lookupId _ _) fun ⟨ikB, vkB⟩ =>
    Preserves.bind (Preserves.receiveMessage _) fun spk =>
    Preserves.bind (Preserves.receiveMessage _) fun spkSig =>
    Preserves.bind (Preserves.receiveMessage _) fun pqpk =>
    Preserves.bind (Preserves.receiveMessage _) fun pqSig =>
    Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => ?_
  have hjp : ∀ opk : Option DY.Bytes, Preserves NoCorruptIdReg (do
      let ek ← DY.Random.genRand 32
      guard ((!DY.X25519.x25519LowOrder spk) = true)
      guard (Option.all (fun o => !DY.X25519.x25519LowOrder o) opk = true)
      let entropy ← DY.Random.genRand 32
      match DY.Libsignal.PQXDH.aliceAgreement ikA ek ikB spk pqpk opk entropy with
      | (ct, keys) => pure ({
          ikA := DY.DiffieHellman.dhPk ikA, ikB := ikB, spk := spk, pqpk := pqpk, opk := opk,
          ek := DY.DiffieHellman.dhPk ek, ct := ct, keys := keys } : DY.Libsignal.PQXDH.AliceHandshakeOut)) := fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
    Preserves.pure _
  cases bh.opk with
  | none => exact Preserves.bind (Preserves.pure none) hjp
  | some i => exact Preserves.bind (Preserves.receiveMessage i) fun _ => Preserves.bind (Preserves.pure _) hjp

private theorem noCorruptIdReg_preserves_bobHandshake (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA ekIdx ctIdx : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves NoCorruptIdReg
      (DY.Libsignal.PQXDH.bobHandshake b a kh regA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  refine Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun ikB =>
    Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun spkSk =>
    Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun pqSk => ?_
  have hjp : ∀ opkSk : Option DY.Bytes, Preserves NoCorruptIdReg (do
      let x ← DY.Libsignal.PQXDH.lookupIdentity a regA
      match x with
      | (ikA, _) => do
        let ek ← DY.Network.receiveMessage ekIdx
        let ct ← DY.Network.receiveMessage ctIdx
        guard (DY.X25519.isCanonicalKey ek = true)
        match DY.Libsignal.PQXDH.bobAgreement ikB spkSk pqSk opkSk ikA ek ct with
        | some keys => pure ({
            ikB := DY.DiffieHellman.dhPk ikB, ikA := ikA, spk := DY.DiffieHellman.dhPk spkSk,
            pqpk := DY.PQKem.kemPk pqSk, opk := Option.map DY.DiffieHellman.dhPk opkSk,
            ek := ek, ct := ct, spkSk := spkSk, keys := keys } : DY.Libsignal.PQXDH.BobHandshakeOut)
        | none => failure) := fun _ =>
    Preserves.bind (noCorruptIdReg_preserves_lookupId _ _) fun ⟨_, _⟩ =>
    Preserves.bind (Preserves.receiveMessage _) fun _ =>
    Preserves.bind (Preserves.receiveMessage _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => by
      cases DY.Libsignal.PQXDH.bobAgreement _ _ _ _ _ _ _ with
      | none => exact Preserves.failure
      | some _ => exact Preserves.pure _
  cases kh.opk with
  | none => exact Preserves.bind (Preserves.pure none) hjp
  | some i => exact Preserves.bind (noCorruptIdReg_preserves_getKey _ i _) fun _ => Preserves.bind (Preserves.pure _) hjp

private theorem noCorruptIdReg_step_next {s : Step} {tr : ExecTrace}
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) (h : NoCorruptIdReg tr) :
    NoCorruptIdReg (s.next tr) := by
  open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
  have hmove : ∀ {m : Move}, stepToMove? s = some m →
      NoCorruptIdReg ((m.act.run tr).2.val) → NoCorruptIdReg (s.next tr) := fun hm hact => by
    rw [step_next_eq_move_next hm]; exact hact
  have hbindP : ∀ {α : Type} {x : Traceful α},
      Preserves NoCorruptIdReg x → NoCorruptIdReg (((x >>= fun _ => pure ()) : Traceful Unit).run tr).2.val :=
    fun hx => (Preserves.bind hx fun _ => Preserves.pure ()) tr h
  cases s with
  | network m =>
    exact hmove rfl (hbindP (noCorruptIdReg_preserves_send m))
  | registerIdentity p => rw [step_next_registerIdentity]; exact noCorruptIdReg_preserves_registerIdentity p tr h
  | registerCorruptIdentity p skIdx => exact absurd rfl (hnc p skIdx)
  | genSignedPrekey b i => rw [step_next_genSignedPrekey]; exact noCorruptIdReg_preserves_genSignedPrekey b i tr h
  | genPQPrekey b i => rw [step_next_genPQPrekey]; exact noCorruptIdReg_preserves_genPQPrekey b i tr h
  | genOneTimePrekey b => rw [step_next_genOneTimePrekey]; exact noCorruptIdReg_preserves_genOneTimePrekey b tr h
  | aliceStart a b idIdx regB bh =>
    rw [step_next_aliceStart]; unfold DY.Libsignal.Composed.aliceStart
    exact (Preserves.bind (noCorruptIdReg_preserves_aliceHandshake a b idIdx regB bh) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
      Preserves.bind Preserves.traceLength fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_pqEv (by intro _ _ _ h'; cases h')) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_compEv _) fun _ =>
      noCorruptIdReg_preserves_storeTR _ _) tr h
  | bobStart b a kh regA mh pqIdx spqrIdx =>
    rw [step_next_bobStart]; unfold DY.Libsignal.Composed.bobStart
    refine (Preserves.bind (noCorruptIdReg_preserves_bobHandshake b a kh regA mh.ek mh.ct) fun o =>
      Preserves.bind (Preserves.receiveSignalMsg _) fun msg =>
      Preserves.bind (noCorruptIdReg_preserves_decryptInMemory _ msg pqIdx spqrIdx) fun pd => ?_) tr h
    have htail : ∀ opkOpt, Preserves NoCorruptIdReg (do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk
          opkOpt o.ek o.ct o.keys)
        DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet pd b
        DY.ProtocolEvent.logEvent (DY.Libsignal.Composed.ComposedEvent.HandshakeSession (pd.st.sessionInfo b) doneIdx)
        DY.Libsignal.TripleRatchet.PendingDecrypt.commit pd b) := fun _ => by
      refine Preserves.bind Preserves.traceLength fun _ =>
        Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ =>
        Preserves.bind ?_ fun _ =>
        Preserves.bind (noCorruptIdReg_preserves_compEv _) fun _ => ?_
      · unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
        cases pd.ratcheted with
        | false => exact Preserves.pure ()
        | true => exact Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_trEv _
      · unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
        exact Preserves.bind Preserves.traceLength fun _ =>
          Preserves.bind (noCorruptIdReg_preserves_logSkipped _ _ _ _ _ _ _) fun _ =>
          Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
          noCorruptIdReg_preserves_logMkAndStore _ _ _ _ _ _ _ _ _
    cases o.opk with
    | none => exact htail none
    | some opk =>
      exact Preserves.bind (Preserves.guardTrace _) fun _ =>
        Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ => htail (some opk)
  | messageEncrypt me stIdx cLen pqIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.messageEncrypt
    exact Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
      Preserves.bind (Preserves.receiveMessage _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_logMkAndStore _ _ _ _ _ _ _ _ _) fun _ =>
      noCorruptIdReg_preserves_send _
  | messageEncryptAbort me stIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
    exact Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genRand _) fun _ => Preserves.failure
  | messageDecrypt me stIdx msgIdx pqIdx spqrIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.messageDecrypt
    refine Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
      Preserves.bind (Preserves.receiveSignalMsg _) fun msg =>
      Preserves.bind (noCorruptIdReg_preserves_decryptInMemory _ msg pqIdx spqrIdx) fun pd =>
      Preserves.bind ?_ fun _ => ?_
    · unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
      cases pd.ratcheted with
      | false => exact Preserves.pure ()
      | true => exact Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_trEv _
    · unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
      exact Preserves.bind (noCorruptIdReg_preserves_logSkipped _ _ _ _ _ _ _) fun _ =>
        Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
        noCorruptIdReg_preserves_logMkAndStore _ _ _ _ _ _ _ _ _
  | messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
    refine Preserves.bind (Preserves.getLocalState_tr _ _) fun st =>
      Preserves.bind (Preserves.receiveSignalMsg _) fun msg =>
      Preserves.bind (Preserves.getEntry skIdx) fun ⟨ev⟩ => ?_
    cases ev with
    | SkippedKeyStored _ _ _ _ _ _ =>
      refine Preserves.bind (Preserves.guardP _) fun _ =>
        Preserves.bind (Preserves.guardTrace _) fun _ => ?_
      cases DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrIdx with
      | none => exact Preserves.failure
      | some _ =>
        exact Preserves.bind (noCorruptIdReg_preserves_send _) fun _ =>
          Preserves.bind (Preserves.receiveMessage _) fun _ =>
          Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
          Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
          Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ =>
          noCorruptIdReg_preserves_logMkAndStore _ _ _ _ _ _ _ _ _
    | _ => exact Preserves.failure
  | exposeKey me stIdx k =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.exposeKey
    refine Preserves.bind (Preserves.getLocalState_tr _ _) fun st => ?_
    cases k with
    | rk | dhs | cks => exact Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_send _
    | ckr pk =>
      dsimp only
      cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
      | none => exact Preserves.failure
      | some _ => exact Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_send _
  | exposeSpqr me stIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.exposeSpqr
    exact Preserves.bind (Preserves.getLocalState_tr _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_send _
  | exposeSkipped skIdx =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.TripleRatchet.exposeSkipped
    refine Preserves.bind (Preserves.getEntry skIdx) fun ⟨ev⟩ => ?_
    cases ev with
    | SkippedKeyStored _ _ _ _ _ _ =>
      exact Preserves.bind (Preserves.guardTrace _) fun _ =>
        Preserves.bind (noCorruptIdReg_preserves_trEv _) fun _ => noCorruptIdReg_preserves_send _
    | _ => exact Preserves.failure
  | compromiseIK p i =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.PQXDH.compromiseIK
    exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ =>
      noCorruptIdReg_preserves_send _
  | compromiseSPK p i =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.PQXDH.compromiseSPK
    exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ =>
      noCorruptIdReg_preserves_send _
  | compromisePQSPK p i =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.PQXDH.compromisePQSPK
    exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ =>
      noCorruptIdReg_preserves_send _
  | compromiseOPK p i =>
    refine hmove rfl (hbindP ?_); unfold DY.Libsignal.PQXDH.compromiseOPK
    exact Preserves.bind (noCorruptIdReg_preserves_getKey _ _ _) fun _ =>
      Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩)) fun _ =>
      noCorruptIdReg_preserves_send _
  | breakDH =>
    refine hmove rfl ?_; unfold Move.act DY.Libsignal.PQXDH.breakDH
    exact noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩) tr h
  | breakKEM =>
    refine hmove rfl ?_; unfold Move.act DY.Libsignal.PQXDH.breakKEM
    exact noCorruptIdReg_preserves_pqEv (by rintro _ _ _ ⟨⟩) tr h
  | invertDH i =>
    have hstep : (Step.invertDH i).next tr = ((DY.Libsignal.PQXDH.invertDH i).run tr).2.val :=
      stepIn_next DY.Libsignal.PQXDH.invertDH.reachability i tr
    rw [hstep]
    rcases invertDH_next_eq_self_or_sendMessage i tr with h0 | ⟨m, h0⟩
    · rw [h0]; exact h
    · rw [h0]; exact noCorruptIdReg_preserves_send m tr h
  | invertKEM i =>
    have hstep : (Step.invertKEM i).next tr = ((DY.Libsignal.PQXDH.invertKEM i).run tr).2.val :=
      stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability i tr
    rw [hstep]
    rcases invertKEM_next_eq_self_or_sendMessage i tr with h0 | ⟨m, h0⟩
    · rw [h0]; exact h
    · rw [h0]; exact noCorruptIdReg_preserves_send m tr h

private theorem noCorruptIdReg_runTraceN (ks : KeygenSetup) {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) :
    NoCorruptIdReg (runTraceN ks ss) := by
  have hsetup : NoCorruptIdReg (setupTraceN ks) := by
    unfold setupTraceN DY.Libsignal.Composed.Refinement.Keygen.setupActN
    have h0 : NoCorruptIdReg (DY.Trace.nil : ExecTrace) := fun _ _ _ _ hj =>
      Symbolic.Swarm.COMPOSED.CompInv.eventLoggedAt_nil hj
    open Symbolic.Swarm.COMPOSED.CompTrace (Preserves) in
    exact (Preserves.bind (noCorruptIdReg_preserves_registerIdentity _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_registerIdentity _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genSignedPrekey _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genPQPrekey _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genPrekeyPairs _ _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genSignedPrekey _ _) fun _ =>
      Preserves.bind (noCorruptIdReg_preserves_genPQPrekey _ _) fun _ =>
      noCorruptIdReg_preserves_genPrekeyPairs _ _ _) DY.Trace.nil h0
  have hrun : ∀ (xs : List Step) (tr : ExecTrace),
      (∀ s ∈ xs, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      NoCorruptIdReg tr → NoCorruptIdReg (runSteps xs tr) := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons s xs ih =>
      intro tr hnc' h
      exact ih (s.next tr) (fun x hx => hnc' x (List.mem_cons_of_mem _ hx))
        (noCorruptIdReg_step_next (hnc' s List.mem_cons_self) h)
  exact hrun ss (setupTraceN ks) hnc hsetup

theorem serIkRand32Ok_of_mem_availableStatesKeygen {ks : KeygenSetup} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    (∃ t₁, st.myIk = DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm t₁ 32))) ∧
    (∃ t₂, st.peerIk = DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm t₂ 32))) ∧
    st.myIk.AttackerKnows (runTraceN ks ss) ∧ st.peerIk.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨p, idx, hstored⟩ := trStateStoredAt_of_mem_availableStatesKeygen hst
  obtain ⟨hPeerK, hMyK, ⟨ikMe, vkM, honM, jM, hMe, hmy⟩, ⟨ikPeer, vkP, honP, jP, hPeer, hpeer⟩⟩ :=
    Symbolic.Swarm.CREF.TR.RecvDecStep.trState_ik_of_reachable hreach hstored
  have hno := noCorruptIdReg_runTraceN ks hnc
  have hInv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach
  cases honM with
  | false => exact absurd hMe (hno _ _ _ _)
  | true =>
    cases honP with
    | false => exact absurd hPeer (hno _ _ _ _)
    | true =>
      obtain ⟨s₁, ⟨t₁, hs₁, _, _⟩, hik₁, _⟩ := hInv.irHonest _ _ _ _ hMe
      obtain ⟨s₂, ⟨t₂, hs₂, _, _⟩, hik₂, _⟩ := hInv.irHonest _ _ _ _ hPeer
      exact ⟨⟨t₁, by rw [hmy, hik₁, hs₁]; rfl⟩, ⟨t₂, by rw [hpeer, hik₂, hs₂]; rfl⟩, hMyK, hPeerK⟩

theorem macKdfSafe_kg_trunc8_inv_strong (ks : KeygenSetup) (ss : List Step) (inp₀ : DY.Bytes)
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hknows : (DY.Trunc.trunc8 inp₀).AttackerKnows (runTraceN ks ss)) :
    inp₀.AttackerKnows (runTraceN ks ss) ∨
    ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m pqMsg : DY.Bytes)
      (t_s : Nat) (st_s : TRState),
      inp₀ = DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey
        (DY.Concat.concat myIk (DY.Concat.concat peerIk
          (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
            (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
              (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv m) pqMsg))) ∧
      pqSalt.AttackerKnows (runTraceN ks ss) ∧
      (DY.Concat.concat
        (DY.Libsignal.TripleRatchet.trHonestWireMsg (DY.DiffieHellman.dhPk a) ns pn
          (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).cipherKey
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).iv m) pqMsg)
        (DY.Trunc.trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a = randTerm t_s 32 ∧
      st_s ∈ availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk ∧ st_s.peerIk = peerIk ∧ (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = seed := by
  have hsafe := Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_of_attackerKnows_reachable hreach hknows
  rcases (Symbolic.Swarm.CREF.TR.G1.truncSafeStrong_trunc8_iff inp₀).mp hsafe with
    hinp_ak | ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, _, _, st_s,
      hinp_eq, hpq_ak, ht'_ak, ha_eq, hst_at, hmyIk, hpeerIk, hseed⟩
  · exact Or.inl hinp_ak
  · exact Or.inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, pqMsg, t_s, st_s,
      hinp_eq, hpq_ak, ht'_ak, ha_eq, mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_at,
      hmyIk, hpeerIk, hseed⟩

private theorem macKdfSafe_kg_kdfExtract_inv {tr : ExecTrace} (s i : DY.Bytes)
    (hreach : tr.Reachable reachability) (hknows : (DY.KdfExtract.kdfExtract s i).AttackerKnows tr) :
    Symbolic.Swarm.CREF.TR.G1.KdfInputValidC tr s i := by
  rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidTR_of_attackerKnows_reachable hreach hknows with
    h1 | ⟨h2, _⟩ | h3 | h4 | h5
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr h5)))

theorem hmac_wire_attackerKnows_inv_memo_of_kdf {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    (hreach : T.Reachable reachability)
    {t₀ : DY.Bytes} {msg₀ : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hparse₀ : DY.Libsignal.TripleRatchet.parseTrSignalMsg t₀ = some msg₀)
    {salt₁ seed₁ peerIk myIk inp₀ : DY.Bytes}
    (hseed_kdf : ∃ ck₁ : DY.Bytes, seed₁ = DY.KdfExtract.kdfExtract ck₁ (DY.Libsignal.TripleRatchet.litByte 0x01))
    (hinp_ak : inp₀.AttackerKnows T)
    (hsh : (DY.Libsignal.Composed.Refinement.gamma' interp S g inp₀).shape =
      (DY.Libsignal.Composed.Refinement.gamma' interp S g
        (DY.Libsignal.TripleRatchet.hmac (DY.Libsignal.TripleRatchet.trMsgKeys salt₁ seed₁).macKey
          (DY.Concat.concat peerIk (DY.Concat.concat myIk msg₀.wire)))).shape) :
    ∃ salt₀ seed₀ : DY.Bytes,
      salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T ∧
      (DY.Libsignal.Composed.Refinement.gamma' interp S g salt₀).shape =
        (DY.Libsignal.Composed.Refinement.gamma' interp S g salt₁).shape ∧
      (DY.Libsignal.Composed.Refinement.gamma' interp S g seed₀).shape =
        (DY.Libsignal.Composed.Refinement.gamma' interp S g seed₁).shape ∧
      (∀ e ∈ (DY.Libsignal.Composed.Refinement.gamma' interp S g seed₀).memo,
        e ∈ (DY.Libsignal.Composed.Refinement.gamma' interp S g inp₀).memo) := by
  obtain ⟨x₀, _, _, hpack, _, _, _⟩ := Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_unpack_c hparse₀
  have hpack_wire : msg₀.wire = DY.TrWire.trWireMsg x₀.version x₀.senderRatchetKey
      x₀.counter x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation := hpack
  obtain ⟨s₀, i₀, hs₀_sh, hi₀_sh, hinp_eq⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hsh
  rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
  have hs₀_ak : s₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv s₀ i₀ hreach (hinp_eq ▸ hinp_ak) with
      ⟨h, _⟩ | h01 | h02 | hwr1 | ⟨_, hwr2⟩
    · exact h
    · rw [h01] at hi₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hi₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hi₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hi₀_sh)
    · rw [h02] at hi₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hi₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hi₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hi₀_sh)
    · rw [hwr1, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
      have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective hi₀_sh).2
      unfold DY.Libsignal.TripleRatchet.litByte at h2; rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ h2)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;> {
        rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hi₀_sh
        have h3 := (Symbolic.Swarm.CREF.TR.G1.concat_injective (Symbolic.Swarm.CREF.TR.G1.concat_injective hi₀_sh).2).2
        unfold DY.Libsignal.TripleRatchet.litByte at h3
        rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes, hpack_wire, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_trWireMsg_tr] at h3
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_trWireMsg _ _ _ _ _ _ _ _ h3) }
  obtain ⟨prk₀, info₂₀, hprk₀_sh, hinfo₂₀_sh, hs₀_eq⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hs₀_sh
  rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
  have hprk₀_ak : prk₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv prk₀ info₂₀ hreach (hs₀_eq ▸ hs₀_ak) with
      ⟨h, _⟩ | h01 | h02 | hwr1 | ⟨_, hwr2⟩
    · exact h
    · rw [h01] at hinfo₂₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hinfo₂₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hinfo₂₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hinfo₂₀_sh)
    · rw [h02] at hinfo₂₀_sh; unfold DY.Libsignal.TripleRatchet.litByte at hinfo₂₀_sh
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hinfo₂₀_sh
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ hinfo₂₀_sh)
    · rw [hwr1, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
      have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2
      unfold DY.Libsignal.TripleRatchet.litByte at h2; rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_concat _ _ _ h2)
    · rcases hwr2 with hwr2 | hwr2 | hwr2
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        unfold DY.Libsignal.TripleRatchet.lit at h2
        rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes, Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.lit_whisperRatchet_ne_whisperMessageKeys h2)
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        unfold DY.Libsignal.PQXDH.pqxdhLabel DY.Libsignal.TripleRatchet.lit at h2
        rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes, Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.pqxdhLabel_ne_whisperMessageKeys h2)
      · rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hinfo₂₀_sh
        have h2 := (Symbolic.Swarm.CREF.TR.G1.concat_injective (Symbolic.Swarm.CREF.TR.G1.concat_injective hinfo₂₀_sh).2).1
        unfold DY.Libsignal.PQXDH.pqxdhLabel DY.Libsignal.TripleRatchet.lit at h2
        rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes, Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at h2
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.pqxdhLabel_ne_whisperMessageKeys h2)
  obtain ⟨salt₀, seed₀, hsalt₀_sh, hseed₀_sh, hprk₀_eq⟩ := Symbolic.Swarm.CREF.TR.G1.kdfExtract_shape_eq_inv_c interp S g hprk₀_sh
  obtain ⟨ck₁, hseed₁_eq⟩ := hseed_kdf
  have hseed₀_sh_kdf : (DY.Libsignal.Composed.Refinement.gamma' interp S g seed₀).shape =
      DY.KdfExtract.kdfExtract (DY.Libsignal.Composed.Refinement.gamma' interp S g ck₁).shape
        (DY.Libsignal.Composed.Refinement.gamma' interp S g (DY.Libsignal.TripleRatchet.litByte 0x01)).shape := by
    rw [hseed₀_sh, hseed₁_eq, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_kdfExtract_tr]
  have hsalt_seed_ak : salt₀.AttackerKnows T ∧ seed₀.AttackerKnows T := by
    rcases macKdfSafe_kg_kdfExtract_inv salt₀ seed₀ hreach (hprk₀_eq ▸ hprk₀_ak) with
      hboth | h01 | h02 | hwr1 | ⟨_, hwr2⟩
    · exact hboth
    · rw [h01] at hseed₀_sh_kdf; unfold DY.Libsignal.TripleRatchet.litByte at hseed₀_sh_kdf
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hseed₀_sh_kdf
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_kdfExtract _ _ _ hseed₀_sh_kdf)
    · rw [h02] at hseed₀_sh_kdf; unfold DY.Libsignal.TripleRatchet.litByte at hseed₀_sh_kdf
      rw [Symbolic.Swarm.CREF.TR.G1.shape_literalToBytes] at hseed₀_sh_kdf
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.literal_ne_kdfExtract _ _ _ hseed₀_sh_kdf)
    · rw [hwr1, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hseed₀_sh_kdf
      exact False.elim (Symbolic.Swarm.CREF.TR.G1.concat_ne_kdfExtract _ _ _ _ hseed₀_sh_kdf)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;> {
        rw [hwr2, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr] at hseed₀_sh_kdf
        exact False.elim (Symbolic.Swarm.CREF.TR.G1.concat_ne_kdfExtract _ _ _ _ hseed₀_sh_kdf) }
  refine ⟨salt₀, seed₀, hsalt_seed_ak.1, hsalt_seed_ak.2, hsalt₀_sh, hseed₀_sh, fun e he => ?_⟩
  rw [hinp_eq, hs₀_eq]
  exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
    (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
      (hprk₀_eq ▸ Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_right interp S g _ _ he))

theorem spStateRkK_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpStateRkK (·.AttackerKnows (runTraceN ks ss))
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) (runTraceN ks ss).length st :=
  Symbolic.Swarm.CREF.TR.G1.Spine.spStateRkK_of_mem_availableStates (r₀ := dummySetupOfKg ks)
    (traceOkRK_runTraceN ks ss hnc) (mem_availableStates_dummy_of_kg hst)

theorem spineRkK_recvSeed_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    {st : TRState} {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {seed : DY.Bytes}
    (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hpk : msg.ratchetKey.AttackerKnows (runTraceN ks ss))
    (hseed : DY.Libsignal.Composed.Refinement.recvSeed st msg = some seed) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpineRkK (·.AttackerKnows (runTraceN ks ss))
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) false seed :=
  Symbolic.Swarm.CREF.TR.G1.Spine.spineRkK_of_recvSeed (spStateRkK_runTraceN hnc hst)
    (Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hpk) hseed

theorem spineRkK_of_skippedKeyStored_runTraceN {ks : KeygenSetup} {ss : List Step}
    (hnc : ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (hreach : (runTraceN ks ss).Reachable reachability)
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk mkSeed : DY.Bytes}
    {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : (runTraceN ks ss).EventLoggedAt
      (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n mkSeed rIdx srcIdx) skIdx) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpineRkK (·.AttackerKnows (runTraceN ks ss))
      (Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmRk (runTraceN ks ss)) false mkSeed := by
  have hprov := Symbolic.Swarm.CREF.TR.RecvDecStep.provEvTR_reachable hreach s pk n mkSeed rIdx srcIdx skIdx hlog
  rcases hprov.2.2 with ⟨p_src, st_src, c₀, bc, c₁, hst_src, _, hrc, hcmk⟩ |
      ⟨p_src, st_src, c₀, hst_src, hsinf, hinit, hc₀_mem, hrk₀, hrIdx₀, hlt⟩
  · have hc₀_sp := Symbolic.Swarm.CREF.TR.G1.Spine.spineRkK_recvChainFor
      (spStateRkK_runTraceN hnc (mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_src))
      (Symbolic.Swarm.CREF.TR.G1.Spine.attackerKnows_x25519Key hprov.1) hrc
    rw [(Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcmk).1]
    exact .ckStep2 (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_chainKeyAt _ hc₀_sp)
  · have hrIdx2 := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rIdx_eq_two_of_provB hreach hlog hst_src hc₀_mem hrk₀ hlt
    have hInv := Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach
    obtain ⟨_, _, _, ⟨_, ikm₁, dh₁₁, hses₁, _, _, hrecv₁⟩, _⟩ := hInv.stateOK p_src st_src srcIdx hst_src
    obtain ⟨_, _, _, ck₀₁, hroot₁, hck₁⟩ := hrecv₁ c₀ hc₀_mem
    obtain ⟨_, _, _, ikm₂, dh₁₂, ck₀₂, hses₂, hroot₂, hmk⟩ := hInv.eventOK _ ⟨skIdx, hlog⟩
    obtain ⟨hikm_eq, hdh_eq⟩ := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_compSessionAt_resp_ikm_dh_eq
      (hsinf ▸ hses₁) hses₂ (by rw [← hsinf]; exact hinit)
    have hck₀_eq : ck₀₂ = ck₀₁ := by
      rw [hrIdx₀, hrIdx2] at hroot₁; rw [hrIdx2] at hroot₂
      dsimp only [Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1] at hroot₁ hroot₂
      rw [hroot₁, hroot₂, hikm_eq, hdh_eq]
    have hc₀_sp := (spStateRkK_runTraceN hnc (mem_availableStatesKeygen_of_trStateStoredAt ks ss hst_src)).recv c₀ hc₀_mem
    rw [hck₁] at hc₀_sp
    have hck₀_sp := Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_chainKeyAt c₀.index.toNat hc₀_sp
    rw [hmk, hck₀_eq]
    exact .ckStep2 (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_chainKeyAt _ hck₀_sp)

theorem honestSkelUniq_of_good_runTraceN (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {ks : KeygenSetup} {ss : List Step}
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hKem32 : Symbolic.Swarm.CREF.TR.G1.Spine.AliceKemLen32 interp S g (runTraceN ks ss))
    {st_s : TRState} {mkSeed : DY.Bytes}
    (hst_s : st_s ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hgood : Symbolic.Swarm.CREF.TR.G1.Spine.Good (runTraceN ks ss) mkSeed)
    (hsh : (DY.Libsignal.Composed.Refinement.gamma' interp S g (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2).shape =
      (DY.Libsignal.Composed.Refinement.gamma' interp S g mkSeed).shape) :
    (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 = mkSeed := by
  let T := runTraceN ks ss
  obtain ⟨p_s, i_s, hst_s_at⟩ := trStateStoredAt_of_mem_availableStatesKeygen hst_s
  obtain ⟨rk1, k, j, hcks, hrk⟩ := Symbolic.Swarm.CREF.TR.G1.stCksIsCreateChain_of_stored hreach hst_s_at
  have hX : Symbolic.Swarm.CREF.TR.G1.Spine.RootX T (DY.Libsignal.TripleRatchet.createChain rk1 k st_s.dhs).2 :=
    .inl ⟨p_s, st_s, i_s, j, hst_s_at, hcks, rk1, k, rfl, hrk⟩
  have hckOut : Symbolic.Swarm.CREF.TR.G1.Spine.ckOut true
      (DY.Libsignal.TripleRatchet.chainKeyAt (DY.Libsignal.TripleRatchet.createChain rk1 k st_s.dhs).2 j) =
      (DY.Libsignal.TripleRatchet.kdfCk st_s.cks).2 := by rw [← hcks]; rfl
  have hRkTwin : Symbolic.Swarm.CREF.TR.G1.Spine.RkTwinStmt interp S g T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rkTwin interp S g hreach
      (Symbolic.Swarm.CREF.TR.G1.Spine.aliceBobTwin_of_reachable interp S g hreach hKem32)
  have hRootTwin : Symbolic.Swarm.CREF.TR.G1.Spine.RootTwinStmt interp S g T :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rootTwin interp S g hreach hKem32 hRkTwin
  have heq := Symbolic.Swarm.CREF.TR.G1.Spine.twin_root interp S g hreach hRootTwin hX j true
    hgood (fun _ he => he) (fun _ he => he) (by rw [hckOut]; exact hsh)
  rw [← hckOut]; exact heq

end Symbolic.Proofs.DyWP.TraceWP
