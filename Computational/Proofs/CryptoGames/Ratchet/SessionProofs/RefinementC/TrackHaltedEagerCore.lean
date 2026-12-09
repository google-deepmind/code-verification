/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.TrackHaltedBase
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Eager
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling

/-!
# Tracker-halted non-eager runner and hook bridges

Defines `stepSimCTrackNone` and `runSimCTrackNone` together with per-step eager-coin equivalence
lemmas for `deliver`, `inject`, and `corrupt`.
-/

set_option autoImplicit false

public section

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open scoped ENNReal BigOperators
open OracleComp OracleSpec ENNReal MeasureTheory
open Computational.Proofs.SpecLemmas.Session
open CryptoGames
open CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.CKA CryptoGames.Ratchet
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst
open CryptoGames.Ratchet.LibsignalSim CryptoGames.Ratchet.LibsignalSimC
open CryptoGames.LibsignalSM CryptoGames.LibsignalSM.Proofs
open CryptoGames.CBC
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes)
open CryptoVerification.SpqrV1Sync.InSync (Seed)
open CryptoVerification.SpqrV1Sync.Braid (EncRand)
open CryptoVerification.E2E (liftStateT)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section EagerCore

variable {Pt PQ : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ] {ℓ : ℕ}

def stepSimCTrackNone (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    ProbComp ((SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q ×
      (JointC PQ Pt ℓ × KemFailTrackState P.C.F)) :=
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  (((simImplCTrackHalted P K encT decT qep fig fs (probeHook fig (qep + 1)) Dh (.inr q)).run
      (x.1, tr)).run x.2) >>=
    fun r => pure (r.1.1, ((r.1.2.1, r.2), r.1.2.2))

@[expose] def simStepImplCTrackNone (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) :
    QueryImpl (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
      (StateT (JointC PQ Pt ℓ × KemFailTrackState P.C.F) ProbComp) :=
  fun q => StateT.mk fun ⟨x, tr⟩ =>
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep q x tr

@[expose] def runSimCTrackNone {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    ProbComp (α × (JointC PQ Pt ℓ × KemFailTrackState P.C.F)) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (JointC PQ Pt ℓ × KemFailTrackState P.C.F) ProbComp) +
    simStepImplCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
  (simulateQ impl oa).run (x, tr)

theorem runSimCTrackNone_pure {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (a : α) (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (pure a) x tr = pure (a, (x, tr)) := by
  simp [runSimCTrackNone]

theorem runSimCTrackNone_inl_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inl u)) >>= cont) x tr =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (cont y) x tr := by
  simp only [runSimCTrackNone, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  have h1 :
      (liftM ((QueryImpl.liftTarget (StateT (JointC PQ Pt ℓ × KemFailTrackState P.C.F) ProbComp)
        (QueryImpl.ofLift unifSpec ProbComp) +
        simStepImplCTrackNone P K ℓ Dh encPt encT decT idOf lam qep) (.inl u)) :
        StateT _ ProbComp (unifSpec.Range u)).run (x, tr) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        pure (y, (x, tr))) := rfl
  rw [h1]
  simp only [bind_assoc, pure_bind]

theorem runSimCTrackNone_inr_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inr q)) >>= cont) x tr =
      stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep q x tr >>= fun r =>
        runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (cont r.1) r.2.1 r.2.2 := by
  simp only [runSimCTrackNone, simStepImplCTrackNone, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  rfl

private theorem tb_simImplCTrackHalted_probeHook_inl_run
    (P : Params PQ (BitVec 512)) (K : MlKem) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (fs : FSAEADScheme (BitVec 256) (FSAEAD.RatchetSenderState (BitVec 256))
      (FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (qepF : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (u : unifSpec.Domain) (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    (((simImplCTrackHalted P K encT decT qep fig fs (probeHook fig qepF) Dh (.inl u)).run
        (x.1, tr)).run x.2) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
        fun y => pure ((y, (x.1, tr)), x.2)) := by
  change (((StateT.lift ((probeHook fig qepF).lift
    (liftM (OracleSpec.query (spec := unifSpec) u : ProbComp _) : Fig8Comp Pt ℓ _)) :
      StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F)
        (ProbeM Pt ℓ) _).run (x.1, tr)).run x.2) = _
  simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, StateT.run_bind,
    probeHook_lift_run, bind_assoc, pure_bind, StateT.run_pure]
  have h1 : (simulateQ (fig8ImplH1 fig qepF)
      (liftM (OracleSpec.query (spec := unifSpec) u : ProbComp _) : Fig8Comp Pt ℓ _)).run x.2.1 =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
        fun y => pure (y, x.2.1)) := by
    unfold fig8ImplH1
    rw [Construction.AuthL11.simulateQ_liftM_run]
  rw [h1]
  simp only [bind_assoc, pure_bind]

private theorem tb_simulateQ_probeHook_eq_runSimCTrackNone {α : Type}
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    (((simulateQ (simImplCTrackHalted P K encT decT qep fig fs (probeHook fig (qep + 1)) Dh)
        oa).run (x.1, tr)).run x.2 >>=
      fun r => pure (r.1.1, ((r.1.2.1, r.2), r.1.2.2))) =
      runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep oa x tr := by
  intro fig fs
  induction oa using OracleComp.inductionOn generalizing x tr with
  | pure a =>
    simp [runSimCTrackNone_pure]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        simulateQ_query_bind, StateT.run_bind, bind_assoc, runSimCTrackNone_inl_bind]
      have h1 := tb_simImplCTrackHalted_probeHook_inl_run P K encT decT qep fig fs (qep + 1) Dh u x tr
      change (((simImplCTrackHalted P K encT decT qep fig fs (probeHook fig (qep + 1)) Dh
        (.inl u)).run (x.1, tr)).run x.2 >>= _) = _
      rw [h1]
      simp only [bind_assoc, pure_bind]
      congr 1; funext y
      exact ih y x tr
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        simulateQ_query_bind, StateT.run_bind, bind_assoc, runSimCTrackNone_inr_bind]
      unfold stepSimCTrackNone
      simp only [bind_assoc, pure_bind]
      congr 1; funext r
      exact ih r.1.1 (r.1.2.1, r.2) r.1.2.2

theorem tb_hiddenSaltGameTrackHalted_eq_runSimCTrackNone
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : LibAdv PQ (BitVec 512) ℓ) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    hiddenSaltGameTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
          ($ᵗ BitVec 256 : ProbComp _) >>= fun pqrKey =>
            runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep A
              (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k b, false)
              (initKemFailTrack P.C.F pqrKey) >>= fun z =>
              pure z.2.1.2.2) := by
  intro sm
  unfold hiddenSaltGameTrackHalted simRunCTrackHaltedWith
  congr 1; funext b
  congr 1; funext k
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply,
    StateT.run_bind, StateT.run_pure, probeHook_lift_run, bind_assoc, pure_bind]
  have h1 : (simulateQ (fig8ImplH1 sm (qep + 1))
      (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))).run
      (SM.initState sm k b) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pqrKey =>
        pure (pqrKey, SM.initState sm k b)) := by
    unfold fig8ImplH1
    rw [Construction.AuthL11.simulateQ_liftM_run]
  change (do
      let p ← (simulateQ (fig8ImplH1 sm (qep + 1)) (liftM ($ᵗ BitVec 256))).run (SM.initState sm k b)
      let x ← (((simulateQ (simImplCTrackHalted P K encT decT qep sm
        (lFS P.C P.codec ℓ encT idOf 25000) (probeHook sm (qep + 1)) Dh) A).run
        (initSimC (P.spqr.init .a2b p.1) (P.spqr.init .b2a p.1),
         initKemFailTrack P.C.F p.1)).run (p.2, false))
      pure x.2.2) = _
  rw [h1]
  simp only [bind_assoc, pure_bind]
  congr 1; funext pqrKey
  rw [← tb_simulateQ_probeHook_eq_runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep A
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm k b, false)
    (initKemFailTrack P.C.F pqrKey)]
  simp only [bind_assoc, pure_bind]
  rfl

private theorem tb_stRel_simSendCTrackHalted (P : Params PQ (BitVec 512)) (K : MlKem) (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (qepF : ℕ) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    probeRel fig qepF
      (simSendCTrackHalted P K qep fig idHook Q m₀ chal r)
      (simSendCTrackHalted P K qep fig (probeHook fig qepF) Q m₀ chal r) := by
  unfold simSendCTrackHalted
  refine probeRel_bind (probeRel_get fig qepF) fun ⟨sC, tr⟩ => ?_
  dsimp only
  refine probeRel_ite (probeRel_pure fig qepF none) ?_
  cases sC.base.mir.epMgmt 3 qep Q r.isSome with
  | none => exact probeRel_pure fig qepF none
  | some s₁ =>
    dsimp only
    refine probeRel_ite (probeRel_pure fig qepF none) ?_
    refine probeRel_bind (probeRel_lift_hook fig qepF _) fun rq => ?_
    refine probeRel_ite
      (probeRel_bind (probeRel_set fig qepF _) fun _ => probeRel_pure fig qepF none) ?_
    refine probeRel_bind (probeRel_lift_hook fig qepF _) fun rc => ?_
    cases mkPub (P := P) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
         else sC.base.pn Q) with
    | none =>
      exact probeRel_bind (probeRel_set fig qepF _) fun _ => probeRel_pure fig qepF none
    | some pp =>
      rcases pp with ⟨pq', pub⟩
      dsimp only
      refine probeRel_bind (probeRel_lift_hook fig qepF _) fun res => ?_
      cases res with
      | none =>
        exact probeRel_bind (probeRel_set fig qepF _) fun _ => probeRel_pure fig qepF none
      | some c =>
        exact probeRel_bind (probeRel_set fig qepF _) fun _ => probeRel_pure fig qepF _

private theorem tb_stRel_simImplCTrackHalted (P : Params PQ (BitVec 512)) (K : MlKem)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (fs : FSAEADScheme (BitVec 256) (FSAEAD.RatchetSenderState (BitVec 256))
      (FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (qepF : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (t : (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain) :
    probeRel fig qepF
      (simImplCTrackHalted P K encT decT qep fig fs idHook Dh t)
      (simImplCTrackHalted P K encT decT qep fig fs (probeHook fig qepF) Dh t) := by
  rcases t with u | ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact probeRel_lift_hook fig qepF _
  · exact tb_stRel_simSendCTrackHalted P K qep fig qepF Q m₀ none r'
  · exact tb_stRel_simSendCTrackHalted P K qep fig qepF Q m₀ (some m₁) r'
  · dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add]
    refine probeRel_bind (probeRel_get fig qepF) fun ⟨sC, _⟩ => ?_
    refine probeRel_bind
      (probeRel_liftS (probeRel_guardC (probeRel_simRecvC P encT decT qep fig fs qepF Q w true)))
      fun res => ?_
    dsimp only
    split
    · exact probeRel_bind (probeRel_modify fig qepF _) fun _ => probeRel_pure fig qepF _
    · exact probeRel_bind (probeRel_pure fig qepF ()) fun _ => probeRel_pure fig qepF _
  · exact probeRel_liftS (probeRel_guardC (probeRel_simRecvC P encT decT qep fig fs qepF Q w false))
  · exact probeRel_liftS (probeRel_guardC (probeRel_simCorrC P encT fig qepF Dh Q))

private theorem tb_stRel_simulateQ {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (fs : FSAEADScheme (BitVec 256) (FSAEAD.RatchetSenderState (BitVec 256))
      (FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (qepF : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α) :
    probeRel fig qepF
      (simulateQ (simImplCTrackHalted P K encT decT qep fig fs idHook Dh) oa)
      (simulateQ (simImplCTrackHalted P K encT decT qep fig fs (probeHook fig qepF) Dh) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    exact probeRel_pure fig qepF a
  | query_bind t cont ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    exact probeRel_bind (tb_stRel_simImplCTrackHalted P K encT decT qep fig fs qepF Dh t) ih

theorem tb_simRunCTrackHalted_eq_runSimCTrackNone
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : LibAdv PQ (BitVec 512) ℓ)
    (post : Bool → Bool → SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) → Bool) :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      SM.run sm 3 (qep + 1) SM.Config.h1 b
        (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A) >>= fun r =>
      pure (post b r.1 r.2)) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
          ($ᵗ BitVec 256 : ProbComp _) >>= fun pqrKey =>
            runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep A
              (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k b, false)
              (initKemFailTrack P.C.F pqrKey) >>= fun z =>
              pure (post b z.1 z.2.1.2.1)) := by
  intro sm
  unfold runLibsignalToModularSchemeSimTrackHalted simRunCTrackHaltedWith
  congr 1; funext b
  rw [run_h1_eq]
  simp only [bind_assoc]
  congr 1; funext k
  simp only [idHook_lift, StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  have h1 : (simulateQ (fig8ImplH1 sm (qep + 1))
      (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))).run
      (SM.initState sm k b) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pqrKey =>
        pure (pqrKey, SM.initState sm k b)) := by
    unfold fig8ImplH1
    rw [Construction.AuthL11.simulateQ_liftM_run]
  change (do
      let x ← (simulateQ (fig8ImplH1 sm (qep + 1)) (liftM ($ᵗ BitVec 256))).run (SM.initState sm k b)
      let x ← (simulateQ (fig8ImplH1 sm (qep + 1))
        ((simulateQ (simImplCTrackHalted P K encT decT qep sm
          (lFS P.C P.codec ℓ encT idOf 25000) idHook Dh) A).run
          (initSimC (P.spqr.init .a2b x.1) (P.spqr.init .b2a x.1),
           initKemFailTrack P.C.F x.1))).run x.2
      pure (post b x.1.1 x.2)) = _
  rw [h1]
  simp only [bind_assoc, pure_bind]
  congr 1; funext pqrKey
  have hrel := tb_stRel_simulateQ P K encT decT qep sm (lFS P.C P.codec ℓ encT idOf 25000)
    (qep + 1) Dh A
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
     initKemFailTrack P.C.F pqrKey)
    (SM.initState sm k b, false)
  rw [← tb_simulateQ_probeHook_eq_runSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep A
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm k b, false)
    (initKemFailTrack P.C.F pqrKey)]
  change (simulateQ (fig8ImplH1 sm (qep + 1))
      ((simulateQ (simImplCTrackHalted P K encT decT qep sm
        (lFS P.C P.codec ℓ encT idOf 25000) idHook Dh) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
         initKemFailTrack P.C.F pqrKey))).run
      (SM.initState sm k b, false).1 >>= _ = _
  rw [hrel]
  simp only [bind_assoc, pure_bind]
  rfl

@[expose] def stepSimCTrackNoneSend (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    ProbComp (Option (List (BitVec 8)) × (JointC PQ Pt ℓ × KemFailTrackState P.C.F)) :=
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  ((simulateQ (fig8ImplH1 fig (qep + 1))
      ((simSendCTrackHalted P K qep fig idHook Q m₀ chal r).run (x.1, tr))).run x.2.1) >>=
    fun z => pure (z.1.1, ((z.1.2.1, z.2, x.2.2), z.1.2.2))

abbrev Fig8Sch (Pt : Type) (ℓ : ℕ) :=
  SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (BitVec 256) (Fig8C Pt)

def tb_noProbe {S α : Type} (fig : Fig8Sch Pt ℓ) (qepF : ℕ)
    (mId : StateT S (Fig8Comp Pt ℓ) α) (mPr : StateT S (ProbeM Pt ℓ) α) : Prop :=
  ∀ (st : S)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool),
    (mPr.run st).run gh =
      ((simulateQ (fig8ImplH1 fig qepF) (mId.run st)).run gh.1 >>=
        fun r => pure (r.1, (r.2, gh.2)))

private theorem tb_noProbe_pure {S α : Type} (fig : Fig8Sch Pt ℓ) (qepF : ℕ) (a : α) :
    tb_noProbe (S := S) fig qepF (pure a) (pure a) := fun _ _ => by simp

private theorem tb_noProbe_get {S : Type} (fig : Fig8Sch Pt ℓ) (qepF : ℕ) :
    tb_noProbe (S := S) fig qepF get get := fun _ _ => by simp

private theorem tb_noProbe_set {S : Type} (fig : Fig8Sch Pt ℓ) (qepF : ℕ) (st' : S) :
    tb_noProbe (S := S) fig qepF (set st') (set st') := fun _ _ => by simp

private theorem tb_noProbe_ite {S α : Type} {fig : Fig8Sch Pt ℓ} {qepF : ℕ}
    {P_cond : Prop} [Decidable P_cond]
    {tId eId : StateT S (Fig8Comp Pt ℓ) α} {tPr ePr : StateT S (ProbeM Pt ℓ) α}
    (ht : tb_noProbe fig qepF tId tPr) (he : tb_noProbe fig qepF eId ePr) :
    tb_noProbe fig qepF (if P_cond then tId else eId) (if P_cond then tPr else ePr) := by
  by_cases h : P_cond <;> simp only [h, ↓reduceIte]
  · exact ht
  · exact he

private theorem tb_noProbe_bind {S α β : Type} {fig : Fig8Sch Pt ℓ} {qepF : ℕ}
    {mId : StateT S (Fig8Comp Pt ℓ) α} {mPr : StateT S (ProbeM Pt ℓ) α}
    {kId : α → StateT S (Fig8Comp Pt ℓ) β} {kPr : α → StateT S (ProbeM Pt ℓ) β}
    (hm : tb_noProbe fig qepF mId mPr) (hk : ∀ a, tb_noProbe fig qepF (kId a) (kPr a)) :
    tb_noProbe fig qepF (mId >>= kId) (mPr >>= kPr) := by
  intro st gh
  simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
  rw [hm st gh]
  simp only [bind_assoc, pure_bind]
  congr 1; funext r
  exact hk r.1.1 r.1.2 (r.2, gh.2)

private theorem tb_noProbe_lift_hook {S α : Type} (fig : Fig8Sch Pt ℓ) (qepF : ℕ)
    (x : Fig8Comp Pt ℓ α) :
    tb_noProbe (S := S) fig qepF
      (StateT.lift (idHook.lift x)) (StateT.lift ((probeHook fig qepF).lift x)) := by
  intro st gh
  simp only [StateT.run_lift, idHook_lift, map_eq_bind_pure_comp, Function.comp_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, probeHook_lift_run,
    bind_assoc, pure_bind]

theorem tb_noProbe_simSendCTrackHalted (P : Params PQ (BitVec 512)) (K : MlKem) (qep : ℕ)
    (fig : Fig8Sch Pt ℓ) (qepF : ℕ) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    tb_noProbe fig qepF
      (simSendCTrackHalted P K qep fig idHook Q m₀ chal r)
      (simSendCTrackHalted P K qep fig (probeHook fig qepF) Q m₀ chal r) := by
  unfold simSendCTrackHalted
  refine tb_noProbe_bind (tb_noProbe_get fig qepF) fun ⟨sC, tr⟩ => ?_
  dsimp only
  refine tb_noProbe_ite (tb_noProbe_pure fig qepF none) ?_
  cases sC.base.mir.epMgmt 3 qep Q r.isSome with
  | none => exact tb_noProbe_pure fig qepF none
  | some s₁ =>
    dsimp only
    refine tb_noProbe_ite (tb_noProbe_pure fig qepF none) ?_
    refine tb_noProbe_bind (tb_noProbe_lift_hook fig qepF _) fun rq => ?_
    refine tb_noProbe_ite
      (tb_noProbe_bind (tb_noProbe_set fig qepF _) fun _ => tb_noProbe_pure fig qepF none) ?_
    refine tb_noProbe_bind (tb_noProbe_lift_hook fig qepF _) fun rc => ?_
    cases mkPub (P := P) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
         else sC.base.pn Q) with
    | none =>
      exact tb_noProbe_bind (tb_noProbe_set fig qepF _) fun _ => tb_noProbe_pure fig qepF none
    | some pp =>
      rcases pp with ⟨pq', pub⟩
      dsimp only
      refine tb_noProbe_bind (tb_noProbe_lift_hook fig qepF _) fun res => ?_
      cases res with
      | none =>
        exact tb_noProbe_bind (tb_noProbe_set fig qepF _) fun _ => tb_noProbe_pure fig qepF none
      | some c =>
        exact tb_noProbe_bind (tb_noProbe_set fig qepF _) fun _ => tb_noProbe_pure fig qepF _

theorem tb_stepSimCTrackNone_transmit_eq (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (m₀ : Plain ℓ) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (.inl (.inl (.inl (.inl (Q, m₀, r))))) x tr =
      stepSimCTrackNoneSend P K ℓ Dh encPt encT idOf lam qep Q m₀ none r x tr := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  have hrel := tb_noProbe_simSendCTrackHalted P K qep fig (qep + 1) Q m₀ none r (x.1, tr) x.2
  unfold stepSimCTrackNone stepSimCTrackNoneSend
  dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add]
  change (((simSendCTrackHalted P K qep fig (probeHook fig (qep + 1)) Q m₀ none r).run
      (x.1, tr)).run x.2 >>= _) =
    ((simulateQ (fig8ImplH1 fig (qep + 1))
      ((simSendCTrackHalted P K qep fig idHook Q m₀ none r).run (x.1, tr))).run x.2.1 >>= _)
  rw [hrel]
  simp only [bind_assoc, pure_bind]

theorem tb_stepSimCTrackNone_chall_eq (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (m₀ m₁ : Plain ℓ) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) x tr =
      stepSimCTrackNoneSend P K ℓ Dh encPt encT idOf lam qep Q m₀ (some m₁) r x tr := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  have hrel := tb_noProbe_simSendCTrackHalted P K qep fig (qep + 1) Q m₀ (some m₁) r (x.1, tr) x.2
  unfold stepSimCTrackNone stepSimCTrackNoneSend
  dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add]
  change (((simSendCTrackHalted P K qep fig (probeHook fig (qep + 1)) Q m₀ (some m₁) r).run
      (x.1, tr)).run x.2 >>= _) =
    ((simulateQ (fig8ImplH1 fig (qep + 1))
      ((simSendCTrackHalted P K qep fig idHook Q m₀ (some m₁) r).run (x.1, tr))).run x.2.1 >>= _)
  rw [hrel]
  simp only [bind_assoc, pure_bind]

theorem tb_stepSimCTrackNone_deliver_eq (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (.inl (.inl (.inr (Q, w)))) x tr =
      let j? := x.1.base.honest.reverse.findIdx?
        (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
      stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x >>= fun res =>
        let tr' := match res.1, j? with
          | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
          | _, _ => tr
        pure (res.1, (res.2, tr')) := by
  unfold stepSimCTrackNone stepSimCNone
  dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_modify,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  congr 1; funext r
  rcases r with ⟨⟨res, sC'⟩, gh'⟩
  cases res with
  | none => simp
  | some rr =>
    cases rr <;> cases x.1.base.honest.reverse.findIdx?
      (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;> simp

theorem tb_stepSimCTrackNone_inject_eq (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep
        (.inl (.inr (Q, w))) x tr =
      stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q, w))) x >>= fun res =>
        pure (res.1, (res.2, tr)) := by
  unfold stepSimCTrackNone stepSimCNone
  dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  rfl

theorem tb_stepSimCTrackNone_corr_eq (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) :
    stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (.inr Q) x tr =
      stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inr Q) x >>= fun res =>
        pure (res.1, (res.2, tr)) := by
  unfold stepSimCTrackNone stepSimCNone
  dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  rfl

theorem tb_evalDist_stepSimCEagerDeliverTrack_none (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (G : Option (SM.RecvResult (Plain ℓ)) → JointC PQ Pt ℓ × KemFailTrackState P.C.F →
      (Party → BitVec 256) → ProbComp Bool) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        stepSimCEagerDeliverTrack P K ℓ Dh encPt encT decT idOf lam qep none Q w x tr ec >>= fun r =>
        G r.1 r.2.1 r.2.2)] =
      𝒟[stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x tr >>= fun r =>
        withEagerCoins r.2.1.1.base.mir (G r.1 r.2)] := by
  rw [tb_stepSimCTrackNone_deliver_eq]
  simp only [stepSimCEagerDeliverTrack, stepSimCEagerDeliver, simRecvUsesCoin_none,
    Bool.false_and, Bool.false_eq_true, ite_false, evictStopsC_none, stepSimC_none_eq,
    bind_assoc, pure_bind]
  refine (evalDist_withEagerCoins_step_unused x.1.base.mir
    (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x)
    (fun res => res.2.1.base.mir) _).trans ?_
  congr 2; funext r
  cases r.1 with
  | none => rfl
  | some rr =>
    cases rr <;> cases x.1.base.honest.reverse.findIdx?
      (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;> rfl

theorem tb_evalDist_stepSimCEagerInjectTrack_none (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (G : Option (SM.RecvResult (Plain ℓ)) → JointC PQ Pt ℓ × KemFailTrackState P.C.F →
      (Party → BitVec 256) → ProbComp Bool) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (.inl (.inr (Q, w))) x tr ec >>= fun r =>
        G r.1 r.2.1 r.2.2)] =
      𝒟[stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q, w))) x tr >>= fun r =>
        withEagerCoins r.2.1.1.base.mir (G r.1 r.2)] := by
  rw [tb_stepSimCTrackNone_inject_eq]
  simp only [stepSimCEagerTrack, stepSimCEagerInject, simRecvUsesCoin_none,
    Bool.false_and, Bool.false_eq_true, ite_false, evictStopsC_none, stepSimC_none_eq,
    bind_assoc, pure_bind]
  exact evalDist_withEagerCoins_step_unused x.1.base.mir
    (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q, w))) x)
    (fun res => res.2.1.base.mir) (fun res => G res.1 (res.2, tr))

theorem tb_evalDist_stepSimCEagerCorrTrack_none (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (G : Option (GhostState PQ) → JointC PQ Pt ℓ × KemFailTrackState P.C.F →
      (Party → BitVec 256) → ProbComp Bool) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (.inr Q) x tr ec >>= fun r =>
        G r.1 r.2.1 r.2.2)] =
      𝒟[stepSimCTrackNone P K ℓ Dh encPt encT decT idOf lam qep (.inr Q) x tr >>= fun r =>
        withEagerCoins r.2.1.1.base.mir (G r.1 r.2)] := by
  rw [tb_stepSimCTrackNone_corr_eq]
  simp only [stepSimCEagerTrack, stepSimCEagerCorr, stepSimC_none_eq, bind_assoc, pure_bind]
  exact evalDist_withEagerCoins_step_unused x.1.base.mir
    (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inr Q) x)
    (fun res => res.2.1.base.mir) (fun res => G res.1 (res.2, tr))

end EagerCore

end CryptoGames.LibsignalSM.Proofs.Refinement
