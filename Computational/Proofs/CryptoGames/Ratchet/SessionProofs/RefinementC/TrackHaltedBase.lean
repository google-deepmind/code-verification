/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.CorrSend
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Deliver.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Eager
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.EvictedMismatch.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.HiddenSaltBound -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs

/-!
# Tracker-halted base definitions and combinators

Defines the tracker state isomorphism, the post-latch send-dropping adversary `dropSendsAdv`, the
eager tracker-halted simulator runners and joint invariant `SimInvCXTrack`, and step combinators for
`CloseByStateCTrack`.
-/

set_option autoImplicit false

public section

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open scoped ENNReal
open OracleComp OracleSpec
open Computational.Proofs.SpecLemmas.Session
open CryptoGames
open CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.CKA CryptoGames.Ratchet
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst
open CryptoGames.Ratchet.LibsignalSim CryptoGames.Ratchet.LibsignalSimC
open CryptoGames.LibsignalSM.Proofs CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoGames.CBC
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes)
open CryptoVerification.SpqrV1Sync.InSync (Seed)
open CryptoVerification.SpqrV1Sync.Braid (EncRand)
open CryptoVerification.E2E (liftStateT)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ## Tracker state isomorphism -/

@[expose] def toRefTrack {F : ShaCompress}
    (tr : KemFailTrackBridge.KemFailTrackState F) : KemFailTrackState F :=
  { e := tr.e, auth := tr.auth, c := tr.c, st := tr.st,
    sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

@[expose] def ofRefTrack {F : ShaCompress}
    (tr : KemFailTrackState F) : KemFailTrackBridge.KemFailTrackState F :=
  { e := tr.e, auth := tr.auth, c := tr.c, st := tr.st,
    sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

@[simp] theorem toRefTrack_ofRefTrack {F : ShaCompress} (tr : KemFailTrackState F) :
    toRefTrack (ofRefTrack tr) = tr := by
  cases tr; rfl

@[simp] theorem ofRefTrack_toRefTrack {F : ShaCompress}
    (tr : KemFailTrackBridge.KemFailTrackState F) :
    ofRefTrack (toRefTrack tr) = tr := by
  cases tr; rfl

@[simp] theorem ofRefTrack_cand {F : ShaCompress} (tr : KemFailTrackState F) :
    (ofRefTrack tr).cand = tr.cand := rfl

@[simp] theorem toRefTrack_cand {F : ShaCompress}
    (tr : KemFailTrackBridge.KemFailTrackState F) :
    (toRefTrack tr).cand = tr.cand := rfl

theorem ofRefTrack_init (F : ShaCompress) (k : BitVec 256) :
    ofRefTrack (initKemFailTrack F k) = KemFailTrackBridge.initKemFailTrack F k := rfl

theorem ofRefTrack_stepSend (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F)
    (Q : Party) (r : BitVec 512) :
    ofRefTrack (stepKemFailSend F K tr Q r) =
      KemFailTrackBridge.stepKemFailSend F K (ofRefTrack tr) Q r := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailSend KemFailTrackBridge.stepKemFailSend ofRefTrack
  dsimp only
  have hbp : kemBraidParty Q = KemFailTrackBridge.kemBraidParty Q := by cases Q <;> rfl
  rw [hbp]
  cases (st Q).send K (coinBytes r) with
  | error _ => rfl
  | ok p => rcases p with ⟨out, _⟩; rfl

theorem ofRefTrack_stepDeliver (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F)
    (Q : Party) (j : ℕ) :
    ofRefTrack (stepKemFailDeliver F K tr Q j) =
      KemFailTrackBridge.stepKemFailDeliver F K (ofRefTrack tr) Q j := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailDeliver KemFailTrackBridge.stepKemFailDeliver ofRefTrack
  dsimp only
  cases h : sentB[j]? with
  | none => rfl
  | some mb =>
    rcases mb with ⟨m, _⟩
    dsimp only
    cases (st Q).recv K m with
    | error _ => rfl
    | ok out =>
      dsimp only
      split
      · cases c <;> rfl
      · rfl

theorem bridge_stepKemFailSend_cand_sticky {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackBridge.KemFailTrackState F) (Q : Party) (rq : BitVec 512)
    {p : Seed × EncRand} (hc : tr.cand = some p) :
    (KemFailTrackBridge.stepKemFailSend F K tr Q rq).cand = some p := by
  have h1 := stepKemFailSend_cand_sticky K (toRefTrack tr) Q rq (by simpa using hc)
  have h2 := congrArg (·.cand) (ofRefTrack_stepSend F K (toRefTrack tr) Q rq)
  simpa [ofRefTrack_toRefTrack] using h2.symm.trans h1

theorem bridge_stepKemFailDeliver_cand {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackBridge.KemFailTrackState F) (Q : Party) (j : ℕ) :
    (KemFailTrackBridge.stepKemFailDeliver F K tr Q j).cand = tr.cand := by
  have h1 := stepKemFailDeliver_cand K (toRefTrack tr) Q j
  have h2 := congrArg (·.cand) (ofRefTrack_stepDeliver F K (toRefTrack tr) Q j)
  simpa [ofRefTrack_toRefTrack] using h2.symm.trans h1

/-! ## Honest wires and post-latch adversary -/

theorem honestWires_reverse_findIdx_eq {α β : Type}
    (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).reverse.findIdx? p = xs.reverse.findIdx? (fun x => p (f x)) := by
  rw [← List.map_reverse, List.findIdx?_map]
  rfl

@[expose] def honestWiresOf {Pt : Type} (honest : List (List (BitVec 8) × Fig8C Pt)) :
    List (List (BitVec 8) × Party) :=
  honest.map fun wc => (wc.1, Party.senderOf wc.2.1.1)

theorem honestWiresOf_reverse_findIdx_eq {Pt : Type}
    (honest : List (List (BitVec 8) × Fig8C Pt)) (Q : Party) (w : List (BitVec 8)) :
    (honestWiresOf honest).reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) =
      honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) :=
  honestWires_reverse_findIdx_eq
    (fun (wc : List (BitVec 8) × Fig8C Pt) => (wc.1, Party.senderOf wc.2.1.1))
    (fun wp => wp.1 == w && wp.2 == Q.other) honest

@[expose] def dropSendsImpl (PQ PQC : Type) (ℓ : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) :=
  fun t => match t with
  | .inl u =>
    liftM (OracleSpec.query
      (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) (.inl u))
  | .inr (.inl (.inl (.inl (.inl _)))) => pure none
  | .inr (.inl (.inl (.inl (.inr _)))) => pure none
  | .inr (.inl (.inl (.inr qw))) =>
    liftM (OracleSpec.query
      (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (.inr (.inl (.inl (.inr qw)))))
  | .inr (.inl (.inr qw)) =>
    liftM (OracleSpec.query
      (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (.inr (.inl (.inr qw))))
  | .inr (.inr Q) =>
    liftM (OracleSpec.query
      (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (.inr (.inr Q)))

@[expose] def dropSendsAdv {PQ PQC α : Type} {ℓ : ℕ}
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α) :
    SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α :=
  simulateQ (dropSendsImpl PQ PQC ℓ) oa

theorem isQueryBoundP_dropSendsAdv {PQ PQC α : Type} {ℓ r : ℕ}
    {p : (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain → Prop}
    [DecidablePred p]
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (hq : oa.IsQueryBoundP p r) :
    (dropSendsAdv oa).IsQueryBoundP p r := by
  induction oa using OracleComp.inductionOn generalizing r with
  | pure a =>
    simp only [dropSendsAdv, simulateQ_pure]
    exact hq
  | query_bind t cont ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    have hlift {β : Type}
        (m : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) β) :
        (liftM m : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) β) = m := rfl
    rcases t with u | (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q <;>
      simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl,
        OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM_pure, hlift]
    · rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [pure_bind]
      exact (ih none (hq.2 none)).mono (by split <;> omega)
    · rw [pure_bind]
      exact (ih none (hq.2 none)).mono (by split <;> omega)
    · rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩

/-! ## Tracker-halted runners and `CloseByStateCTrack` -/

@[expose] def eps0EventTrackHalted {PQ Pt : Type} [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (encPt : Pt → List (BitVec 8)) (lam : Pt) (onImage : List (BitVec 8) → Bool) (qep : ℕ)
    (A : LibAdv PQ (BitVec 512) ℓ) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ← KemFailTrackBridge.runRTrackHalted
    KemFailTrackBridge.libsignalSessionPqrOf P.C.F K
    (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

@[expose] def simCNoneWinEventTrackHalted {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (lam : Pt) (qep : ℕ)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let (_, s) ← SM.run sm 3 (qep + 1) SM.Config.h1 b
    (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A)
  return s.win

@[expose] def stepRTrack {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain) (s : GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ProbComp (((SM.spec St Msg (BitVec 512) C).Range q × GameState St Msg C) ×
      KemFailTrackBridge.KemFailSessionTrack F C) :=
  ((KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg q).run s).run stTr

@[expose] def runRContTrack {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (oa : SM.AdversaryComp St Msg (BitVec 512) C α) (s : GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ProbComp ((α × GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailTrackBridge.KemFailSessionTrack F C) ProbComp)) +
    KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg
  ((simulateQ impl oa).run s).run stTr

@[expose] def stepSimCEagerSendTrack {PQ Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (_decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (_k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    ProbComp (Option (List (BitVec 8)) ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256))) :=
  if !x.2.1.win && inReceiveOnlyEpoch x.1.base.mir Q &&
      !(x.1.base.stopped || x.1.base.mir.win || !(SM.noBobSendInEpoch0 x.1.base.mir Q)) then
    match x.1.base.mir.epMgmt 3 qep Q r.isSome with
    | some s₁ =>
      if chal.isSome && !(s₁.safeCh 3 Q) then
        pure (none, ((x, tr), ec))
      else
        (match r with | some rq => pure rq | none => ($ᵗ BitVec 512 : ProbComp (BitVec 512))) >>= fun rq =>
        let tr' := stepKemFailSend P.C.F K tr Q rq
        if tr'.cand.isSome then
          pure (none, ((x, { tr with cand := tr'.cand }), ec))
        else
          let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r.isSome s₁ rq (ec Q) x.sim
          let tr'' := if res.1.isSome then tr' else { tr with cand := tr'.cand }
          updateAllEagerCoins x.1.base.mir res.2.1.mir (· == Q) ec >>= fun ec' =>
          pure (res.1, (((cxSend P Dh encPt encT idOf lam Q x.1 res.2.1 res.1, res.2.2, x.2.2), tr''), ec'))
    | none =>
      pure (none, ((x, tr), ec))
  else
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    ((simulateQ (fig8ImplH1 fig (qep + 1))
        ((simSendCTrackHalted P K qep fig idHook Q m₀ chal r).run (x.1, tr))).run x.2.1) >>= fun z =>
    let x' : JointC PQ Pt ℓ := (z.1.2.1, z.2, x.2.2)
    let tr' := z.1.2.2
    if z.1.1.isNone then
      pure (z.1.1, ((x', tr'), ec))
    else
      updateAllEagerCoins x.1.base.mir x'.1.base.mir (fun _ => false) ec >>= fun ec' =>
      pure (z.1.1, ((x', tr'), ec'))

@[expose] def stepSimCEagerDeliverTrack {PQ Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    ProbComp (Option (RecvResult (Plain ℓ)) ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256))) :=
  let j? := x.1.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
  stepSimCEagerDeliver P ℓ Dh encPt encT decT idOf lam qep k Q w x ec >>= fun res =>
    let tr' := match res.1, j? with
      | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
      | _, _ => tr
    pure (res.1, ((res.2.1, tr'), res.2.2))

@[expose] def stepSimCEagerTrack {PQ Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    ProbComp ((SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256))) :=
  match q with
  | .inl (.inl (.inl (.inl (Q, m₀, r)))) =>
    stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ none r x tr ec
  | .inl (.inl (.inl (.inr (Q, m₀, m₁, r)))) =>
    stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ (some m₁) r x tr ec
  | .inl (.inl (.inr (Q, w))) =>
    stepSimCEagerDeliverTrack P K ℓ Dh encPt encT decT idOf lam qep k Q w x tr ec
  | .inl (.inr (Q, w)) =>
    stepSimCEagerInject P ℓ Dh encPt encT decT idOf lam qep k Q w x ec >>= fun res =>
      pure (res.1, ((res.2.1, tr), res.2.2))
  | .inr Q =>
    stepSimCEagerCorr P ℓ Dh encPt encT decT idOf lam qep k Q x ec >>= fun res =>
      pure (res.1, ((res.2.1, tr), res.2.2))

@[expose] def simEagerImplCTrack {PQ Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ) :
    QueryImpl (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
      (StateT ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)) ProbComp) :=
  fun q => StateT.mk fun ⟨⟨x, tr⟩, ec⟩ =>
    stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k q x tr ec

@[expose] def runSimCEagerTrack {PQ Pt α : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    ProbComp (α × ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256))) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)) ProbComp) +
    simEagerImplCTrack P K ℓ Dh encPt encT decT idOf lam qep k
  (simulateQ impl oa).run ((x, tr), ec)

@[expose] def runWinAtCTrack {PQ Pt α : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (winBefore : ℕ → Bool) (idx : ℕ) : ProbComp Bool :=
  match idx with
  | 0 =>
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none oa x tr ec >>=
      fun r => pure r.2.1.1.2.1.win
  | j + 1 =>
    if j < x.1.base.amb then
      pure (winBefore j)
    else
      runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some j) oa x tr ec >>=
        fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)

@[expose] def runHidCTrack {PQ Pt α : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    ProbComp Bool :=
  runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none oa x tr ec >>=
    fun r => pure r.2.1.1.2.2

structure SimInvCXTrack {PQ Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256) : Prop where
  hcx : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp
  htr : stTrR.1 = ofRefTrack trC
  hhw : stTrR.2 = honestWiresOf sC.base.honest

@[expose] def CloseByStateCTrack {PQ Pt α : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
    [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (δ : ℝ≥0∞) (post : α → Bool)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool) : Prop :=
  CloseByRefinesH (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir))
    (runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) oa s_R stTrR >>=
      fun z => pure (post z.1.1 || z.1.2.win))
    (runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none oa (sC, s_fig8, fl) trC ec >>=
      fun z => pure (post z.1 || z.2.1.1.2.1.win))
    (runWinAtCTrack P K ℓ Dh encPt encT decT idOf lam qep oa (sC, s_fig8, fl) trC ec winBefore)
    (runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) oa s_R stTrR >>=
      fun z => pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0))))
    (runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep oa (sC, s_fig8, fl) trC ec)

/-! ## Step combinators -/

section Combinators

variable {Pt PQ : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ] {ℓ : ℕ}

theorem simulateQ_fig8ImplH1_liftM_bind {α β : Type}
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (c0 : ProbComp α) (k : α → Fig8Comp Pt ℓ β)
    (s_f : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    (simulateQ (fig8ImplH1 fig (qep + 1)) ((liftM c0 : Fig8Comp Pt ℓ α) >>= k)).run s_f =
      (c0 >>= fun a => (simulateQ (fig8ImplH1 fig (qep + 1)) (k a)).run s_f) := by
  induction c0 using OracleComp.inductionOn with
  | pure a =>
    change (simulateQ (fig8ImplH1 fig (qep + 1)) (pure a >>= k)).run s_f = _
    rw [pure_bind, pure_bind]
  | query_bind u cont ih =>
    have hq : (liftM (liftM (OracleSpec.query (spec := unifSpec) u) >>= cont) : Fig8Comp Pt ℓ α) =
        liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
          (Sum.inl u)) >>= fun y => liftM (cont y) := rfl
    rw [hq, bind_assoc]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      id_eq, StateT.run_bind]
    have h1 :
        (liftM ((fig8ImplH1 fig (qep + 1)) (Sum.inl u)) :
          StateT _ ProbComp (unifSpec.Range u)).run s_f =
        ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
          pure (y, s_f)) := rfl
    rw [h1]
    simp only [bind_assoc, pure_bind]
    congr 1; funext y
    exact ih y

theorem runRContTrack_pure {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (a : α) (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg (pure a) s stTr = pure ((a, s), stTr) := by
  simp [runRContTrack]

theorem runRContTrack_inl_bind {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u → SM.AdversaryComp St Msg (BitVec 512) C α)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg
        (liftM (OracleSpec.query (spec := unifSpec + SM.spec St Msg (BitVec 512) C) (.inl u)) >>= cont)
        s stTr =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runRContTrack F K sm Δ qep cfg (cont y) s stTr := by
  simp only [runRContTrack, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]
  have h1 :
      ((liftM (((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState St Msg C) (StateT (KemFailTrackBridge.KemFailSessionTrack F C) ProbComp)) +
        KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg) (.inl u)) :
        StateT _ (StateT _ ProbComp) (unifSpec.Range u)).run s).run stTr =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        pure ((y, s), stTr)) := by
    simp [StateT.run_lift, bind_assoc]
  rw [h1]
  simp only [bind_assoc, pure_bind]

theorem runRContTrack_inr_bind {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain)
    (cont : (SM.spec St Msg (BitVec 512) C).Range q → SM.AdversaryComp St Msg (BitVec 512) C α)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg
        (liftM (OracleSpec.query (spec := unifSpec + SM.spec St Msg (BitVec 512) C) (.inr q)) >>= cont)
        s stTr =
      stepRTrack F K sm Δ qep cfg q s stTr >>= fun r =>
        runRContTrack F K sm Δ qep cfg (cont r.1.1) r.1.2 r.2 := by
  simp only [runRContTrack, stepRTrack, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  rfl

theorem runSimCEagerTrack_pure {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (a : α) (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k (pure a) x tr ec =
      pure (a, ((x, tr), ec)) := by
  simp [runSimCEagerTrack]

theorem runSimCEagerTrack_inl_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inl u)) >>= cont) x tr ec =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k (cont y) x tr ec := by
  simp only [runSimCEagerTrack, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  have h1 :
      (liftM ((QueryImpl.liftTarget
        (StateT ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)) ProbComp)
        (QueryImpl.ofLift unifSpec ProbComp) +
        simEagerImplCTrack P K ℓ Dh encPt encT decT idOf lam qep k) (.inl u)) :
        StateT _ ProbComp (unifSpec.Range u)).run ((x, tr), ec) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        pure (y, ((x, tr), ec))) := rfl
  rw [h1]
  simp only [bind_assoc, pure_bind]

theorem runSimCEagerTrack_inr_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inr q)) >>= cont) x tr ec =
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k q x tr ec >>= fun r =>
        runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k (cont r.1) r.2.1.1 r.2.1.2 r.2.2 := by
  simp only [runSimCEagerTrack, simEagerImplCTrack, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  rfl

theorem stepSimCEagerTrack_some_eq_none_of_not_div (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep idx : ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hidx : idx ≠ x.1.base.amb) :
    stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) q x tr ec =
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q x tr ec := by
  have hbase := stepSimCEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx q x ec hidx
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · change stepSimCEagerDeliverTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) Q w x tr ec =
      stepSimCEagerDeliverTrack P K ℓ Dh encPt encT decT idOf lam qep none Q w x tr ec
    unfold stepSimCEagerDeliverTrack
    change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some idx) (.inl (.inl (.inr (Q, w)))) x ec >>= _) =
      (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inl (.inl (.inr (Q, w)))) x ec >>= _)
    rw [hbase]
  · change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some idx) (.inl (.inr (Q, w))) x ec >>= _) =
      (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inl (.inr (Q, w))) x ec >>= _)
    rw [hbase]
  · change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some idx) (.inr Q) x ec >>= _) =
      (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inr Q) x ec >>= _)
    rw [hbase]

theorem evalDist_runWinAtCTrack_inl_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (winBefore : ℕ → Bool) (idx : ℕ) :
    𝒟[runWinAtCTrack P K ℓ Dh encPt encT decT idOf lam qep
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inl u)) >>= cont) x tr ec winBefore idx] =
      𝒟[(liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runWinAtCTrack P K ℓ Dh encPt encT decT idOf lam qep (cont y) x tr ec winBefore idx] := by
  unfold runWinAtCTrack
  cases idx with
  | zero =>
    simp only [runSimCEagerTrack_inl_bind, bind_assoc]
  | succ j =>
    dsimp only
    split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · simp only [runSimCEagerTrack_inl_bind, bind_assoc]

theorem runHidCTrack_inl_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inl u)) >>= cont) x tr ec =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep (cont y) x tr ec := by
  unfold runHidCTrack
  simp only [runSimCEagerTrack_inl_bind, bind_assoc]

theorem evalDist_runWinAtCTrack_inr_same_amb_bind {α γ : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (lam : Pt) (qep : ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (N : ProbComp γ)
    (f : γ → (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)))
    (hamb : ∀ y, (f y).2.1.1.1.base.amb = x.1.base.amb)
    (hstep : ∀ idx, ¬ idx < x.1.base.amb →
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) q x tr ec =
        N >>= fun y => pure (f y))
    (winBefore : ℕ → Bool) (idx : ℕ) :
    𝒟[runWinAtCTrack P K ℓ Dh encPt encT decT idOf lam qep
        (liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
          (.inr q)) >>= cont) x tr ec winBefore idx] =
      𝒟[N >>= fun y =>
        runWinAtCTrack P K ℓ Dh encPt encT decT idOf lam qep (cont (f y).1)
          (f y).2.1.1 (f y).2.1.2 (f y).2.2 winBefore idx] := by
  unfold runWinAtCTrack
  cases idx with
  | zero =>
    have hstep_none : stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q x tr ec =
        N >>= fun y => pure (f y) := by
      rw [← stepSimCEagerTrack_some_eq_none_of_not_div P K ℓ Dh encPt encT decT idOf lam qep
            (x.1.base.amb + 1) q x tr ec (by omega)]
      exact hstep (x.1.base.amb + 1) (by omega)
    rw [runSimCEagerTrack_inr_bind, hstep_none]
    simp only [bind_assoc, pure_bind]
  | succ j =>
    dsimp only
    simp only [hamb]
    split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · rename_i hnot
      rw [runSimCEagerTrack_inr_bind, hstep j hnot]
      simp only [bind_assoc, pure_bind]

theorem stepSimCEagerSendTrack_preserve_fl (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hfl : x.2.2 = true) :
    ∀ z ∈ support (stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal r x tr ec),
      z.2.1.1.2.2 = true := by
  intro z hz
  unfold stepSimCEagerSendTrack at hz
  split at hz
  · cases hep : x.1.base.mir.epMgmt 3 qep Q r.isSome with
    | none =>
      rw [hep] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hfl
    | some s₁ =>
      rw [hep] at hz
      dsimp only at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hfl
      · simp only [MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨rq, _, hz⟩
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hfl
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩
          exact hfl
  · simp only [MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨z₀, _, hz⟩
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact hfl

theorem stepSimCEagerTrack_preserve_fl (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (q : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hfl : x.2.2 = true) :
    ∀ z ∈ support (stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k q x tr ec),
      z.2.1.1.2.2 = true := by
  intro z hz
  rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact stepSimCEagerSendTrack_preserve_fl P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ none r'
      x tr ec hfl z hz
  · exact stepSimCEagerSendTrack_preserve_fl P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ (some m₁) r'
      x tr ec hfl z hz
  · simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl P ℓ Dh encPt encT decT idOf lam qep k
      (.inl (.inl (.inr (Q, w)))) x ec hfl res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl P ℓ Dh encPt encT decT idOf lam qep k
      (.inl (.inr (Q, w))) x ec hfl res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl P ℓ Dh encPt encT decT idOf lam qep k
      (.inr Q) x ec hfl res hres

theorem evalDist_runHidCTrack_of_fl_true {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hfl : x.2.2 = true) :
    𝒟[runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep oa x tr ec] {true} = 1 := by
  unfold runHidCTrack runSimCEagerTrack
  refine Construction.AuthL11.evalDist_bind_eq_one _ _ fun z hz => ?_
  have h := simulateQ_run_preserve (simEagerImplCTrack P K ℓ Dh encPt encT decT idOf lam qep none)
    (fun s => s.1.1.2.2 = true)
    (fun q s hs z hz => stepSimCEagerTrack_preserve_fl P K ℓ Dh encPt encT decT idOf lam qep none
      q s.1.1 s.1.2 s.2 hs z hz) oa ((x, tr), ec) hfl z hz
  simp [h]

theorem closeByStateCTrack_of_fl_true {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post oa s_R stTrR sC trC s_fig8
      true ec winBefore :=
  closeByRefinesH_of_hid_eq_one
    (evalDist_runHidCTrack_of_fl_true P K ℓ Dh encPt encT decT idOf lam qep oa _ trC ec rfl)

theorem closeByStateCTrack_inr_of_fl_step {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (hset : ∀ z ∈ support (stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm
      (sC, s_fig8, fl) trC ec), z.2.1.1.2.2 = true) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  refine closeByRefinesH_of_hid_eq_one ?_
  unfold runHidCTrack
  rw [runSimCEagerTrack_inr_bind, bind_assoc]
  refine Construction.AuthL11.evalDist_bind_eq_one _ _ fun z hz => ?_
  have h := evalDist_runHidCTrack_of_fl_true P K ℓ Dh encPt encT decT idOf lam qep (cont z.1)
    z.2.1.1 z.2.1.2 z.2.2 (hset z hz)
  simpa [runHidCTrack] using h

theorem stepRTrack_deliver_eq {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (w : C)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    stepRTrack F K sm Δ qep cfg (.inl (.inl (.inr (Q, w)))) s stTr =
      stepR sm Δ qep cfg (.inl (.inl (.inr (Q, w)))) s >>= fun res_s =>
        let j? := stTr.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
        let tr' := match res_s.1, j? with
          | some (.accepted _ _ _), some j =>
            KemFailTrackBridge.stepKemFailDeliver F K stTr.1 Q j
          | _, _ => stTr.1
        pure (res_s, (tr', stTr.2)) := by
  change ((KemFailTrackBridge.deliverRTrackHalted F K sm cfg (Q, w)).run s).run stTr = _
  unfold KemFailTrackBridge.deliverRTrackHalted
  rcases stTr with ⟨tr, hw⟩
  have hls : ∀ {σ τ α : Type} (x : StateT σ ProbComp α) (s₀ : σ) (t₀ : τ),
      ((liftStateT (n := StateT τ ProbComp) x).run s₀).run t₀ =
        (x.run s₀ >>= fun a => pure (a, t₀)) := fun _ _ _ => rfl
  have hmod : ∀ {σ : Type} (f : σ → σ) (t₀ : σ),
      (modify f : StateT σ ProbComp PUnit).run t₀ = pure ((), f t₀) := fun _ _ => rfl
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, hls, hmod,
    StateT.run_pure, pure_bind, bind_assoc]
  congr 1; funext res_s
  rcases res_s with ⟨res, s'⟩
  cases res with
  | none => simp [StateT.run_bind, StateT.run_pure]
  | some rr =>
    cases rr with
    | rejected => simp [StateT.run_bind, StateT.run_pure]
    | accepted _ _ _ =>
      cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
        simp [StateT.run_bind, StateT.run_lift, hmod, StateT.run_pure]

theorem stepRTrack_inject_eq {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (w : C)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    stepRTrack F K sm Δ qep cfg (.inl (.inr (Q, w))) s stTr =
      stepR sm Δ qep cfg (.inl (.inr (Q, w))) s >>= fun res_s => pure (res_s, stTr) := rfl

theorem stepRTrack_corr_eq {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    stepRTrack F K sm Δ qep cfg (.inr Q) s stTr =
      stepR sm Δ qep cfg (.inr Q) s >>= fun res_s => pure (res_s, stTr) := rfl

theorem stepRTrack_D0_eq_of_simInvC (P : Params PQ (BitVec 512)) (K : MlKem) (Inv : PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hq : ∀ Qw, q_sm ≠ .inl (.inr Qw)) :
    stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR := by
  have hbase := stepR_D0_eq_of_simInvC P Inv ℓ Dh encPt encT decT lam qep q r x₀ q_sm s_R s s_fig8
    ec winBefore epExp hinv hq
  rcases q_sm with ((((⟨Q, m₀, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · rw [stepRTrack_deliver_eq, stepRTrack_deliver_eq, hbase]
  · exact False.elim (hq (Q, w) rfl)
  · rw [stepRTrack_corr_eq, stepRTrack_corr_eq, hbase]

theorem closeByStateCTrack_pure {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (a : α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (hwin_R : s_R.win = false) (hwin_fig8 : s_fig8.win = false) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post (pure a) s_R stTrR sC trC
      s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  rw [runRContTrack_pure, runSimCEagerTrack_pure]
  simp only [pure_bind, hwin_R, hwin_fig8]
  exact closeByRefinesH_of_eq (q + 1) rfl

theorem closeByStateCTrack_inl_bind {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (u : unifSpec.Domain)
    (cont : unifSpec.Range u →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (h : ∀ y, CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post (cont y) s_R stTrR
      sC trC s_fig8 fl ec winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inl u)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir))
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) h)
  · simp only [runRContTrack_inl_bind, bind_assoc]
  · simp only [runSimCEagerTrack_inl_bind, bind_assoc]
  · intro idx _
    exact evalDist_runWinAtCTrack_inl_bind P K ℓ Dh encPt encT decT idOf lam qep u cont
      (sC, s_fig8, fl) trC ec winBefore idx
  · simp only [runRContTrack_inl_bind, bind_assoc]
  · rw [runHidCTrack_inl_bind]

theorem closeByStateCTrack_inr_same_amb_bind {α γ : Type} (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (N : ProbComp γ)
    (fR : γ → ((SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm ×
      SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) ×
      KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (fS : γ → (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)))
    (hans : ∀ y, (fR y).1.1 = (fS y).1)
    (hD0 : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR)
    (hstepR : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      N >>= fun y => pure (fR y))
    (hstepSim : stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm
        (sC, s_fig8, fl) trC ec =
      N >>= fun y => pure (fS y))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) q_sm
        (sC, s_fig8, fl) trC ec =
        N >>= fun y => pure (fS y))
    (hamb : ∀ y, (fS y).2.1.1.1.base.amb = sC.base.amb)
    (hrem : ∀ y, remWin qep (fS y).2.1.1.1.base.mir ≤ remWin qep sC.base.mir)
    (hcont : ∀ y, CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (cont (fS y).1) (fR y).1.2 (fR y).2 (fS y).2.1.1.1 (fS y).2.1.2 (fS y).2.1.1.2.1
      (fS y).2.1.1.2.2 (fS y).2.2 winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir)) N
      (fun y => closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem y)) (hcont y)))
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runSimCEagerTrack_inr_bind, hstepSim, bind_assoc, pure_bind]
  · intro idx _
    exact evalDist_runWinAtCTrack_inr_same_amb_bind P K ℓ Dh encPt encT decT idOf lam qep
      q_sm cont (sC, s_fig8, fl) trC ec N fS hamb hstepWin winBefore idx
  · simp only [runRContTrack_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, hstepSim, bind_assoc, pure_bind]

theorem closeByStateCTrack_inr_same_amb_pure {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR stTrR' : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC sC' : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC trC' : KemFailTrackState P.C.F)
    (s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (fl fl' : Bool) (ec ec' : Party → BitVec 256) (winBefore : ℕ → Bool)
    (ans : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm)
    (hD0 : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR)
    (hstepR : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      pure ((ans, s_R'), stTrR'))
    (hstepSim : stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm
        (sC, s_fig8, fl) trC ec =
      pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) q_sm
        (sC, s_fig8, fl) trC ec =
        pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans)
      s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore :=
  closeByStateCTrack_inr_same_amb_bind P K ℓ Dh encPt encT decT idOf lam qep q δ post q_sm cont
    s_R stTrR sC trC s_fig8 fl ec winBefore (pure ())
    (fun _ => ((ans, s_R'), stTrR')) (fun _ => (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (fun _ => rfl) hD0 (by rw [hstepR]; simp) (by rw [hstepSim]; simp)
    (fun idx h => by rw [hstepWin idx h]; simp) (fun _ => hamb) (fun _ => hrem) (fun _ => hcont)

theorem closeByStateCTrack_inr_same_amb_bind_const_R {α γ : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR stTrR' : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC sC' : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (trC trC' : KemFailTrackState P.C.F)
    (s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (fl fl' : Bool) (ec ec' : Party → BitVec 256) (winBefore : ℕ → Bool)
    (N : ProbComp γ)
    (ans : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm)
    (hD0 : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR)
    (hstepR : stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
        (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) q_sm s_R stTrR =
      N >>= fun _ => pure ((ans, s_R'), stTrR'))
    (hstepSim : stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm
        (sC, s_fig8, fl) trC ec =
      pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some idx) q_sm
        (sC, s_fig8, fl) trC ec =
        pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (cont ans) s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ hrem) hcont)
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind]
    exact OracleComp.evalDist_bind_const _ _
  · simp only [runSimCEagerTrack_inr_bind, hstepSim, pure_bind]
  · intro idx _
    have h := evalDist_runWinAtCTrack_inr_same_amb_bind P K ℓ Dh encPt encT decT idOf lam qep
      q_sm cont (sC, s_fig8, fl) trC ec (pure ())
      (fun _ => (ans, (((sC', s_fig8', fl'), trC'), ec')))
      (fun _ => hamb) (fun j hj => by rw [hstepWin j hj, pure_bind]) winBefore idx
    simpa only [pure_bind] using h
  · simp only [runRContTrack_inr_bind, hD0, hstepR, bind_assoc, pure_bind]
    exact OracleComp.evalDist_bind_const _ _
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, hstepSim, pure_bind]

end Combinators

/-! ## `StepEnvC` bridge for `deliver`, `inject`, and `corr` -/

section StepEnvBridge

variable {Pt PQ : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ] {ℓ : ℕ}

/-- Updates the real-game `KemFailSessionTrack` on a `deliver (Q, w)` answer. -/
@[expose] def stepDeliverTrR (F : ShaCompress) (K : MlKem)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack F (List (BitVec 8)))
    (Q : Party) (w : List (BitVec 8)) (ans : Option (RecvResult (Plain ℓ))) :
    KemFailTrackBridge.KemFailSessionTrack F (List (BitVec 8)) :=
  let j? := stTrR.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
  let tr' := match ans, j? with
    | some (.accepted _ _ _), some j => KemFailTrackBridge.stepKemFailDeliver F K stTrR.1 Q j
    | _, _ => stTrR.1
  (tr', stTrR.2)

/-- Updates the simulator `KemFailTrackState` on a `deliver (Q, w)` answer. -/
@[expose] def stepDeliverTrC (F : ShaCompress) (K : MlKem)
    (honest : List (List (BitVec 8) × Fig8C Pt))
    (trC : KemFailTrackState F) (Q : Party) (w : List (BitVec 8))
    (ans : Option (RecvResult (Plain ℓ))) : KemFailTrackState F :=
  let j? := honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
  match ans, j? with
  | some (.accepted _ _ _), some j => stepKemFailDeliver F K trC Q j
  | _, _ => trC

theorem simInvCXTrack_of_deliver_step (P : Params PQ (BitVec 512)) (K : MlKem)
    (Inv : ℕ → PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (qep q r r' : ℕ) (x₀ : BitVec 256) (Q : Party) (w : List (BitVec 8))
    (ans : Option (RecvResult (Plain ℓ)))
    (s_R s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC sC' : LibsignalToModularSchemeSimState PQ Pt ℓ) (trC : KemFailTrackState P.C.F)
    (s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec ec' : Party → BitVec 256) (winBefore winBefore' : ℕ → Bool)
    (epExp epExp' : ℕ → BitVec 256)
    (hinv : SimInvCXTrack P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R stTrR sC trC s_fig8 ec
      winBefore epExp)
    (hcx' : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' sC' s_fig8' ec' winBefore'
      epExp')
    (hhon : sC'.base.honest = sC.base.honest) :
    SimInvCXTrack P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R'
      (stepDeliverTrR P.C.F K stTrR Q w ans) sC'
      (stepDeliverTrC P.C.F K sC.base.honest trC Q w ans) s_fig8' ec' winBefore' epExp' := by
  refine ⟨hcx', ?_, ?_⟩
  · dsimp only [stepDeliverTrR, stepDeliverTrC]
    rw [hinv.hhw, honestWiresOf_reverse_findIdx_eq, hinv.htr]
    cases ans with
    | none => rfl
    | some rr =>
      cases rr with
      | rejected => rfl
      | accepted _ _ _ =>
        cases sC.base.honest.reverse.findIdx? _ with
        | none => rfl
        | some j => exact (ofRefTrack_stepDeliver P.C.F K trC Q j).symm
  · dsimp only [stepDeliverTrR]
    rw [hinv.hhw, hhon]

private lemma thb_list_beq_eq_dec_beq (a b : List (BitVec 8)) :
    (instBEqOfDecidableEq.beq a b) = (a == b) := by
  by_cases h : a = b <;> simp [instBEqOfDecidableEq, h]

theorem stepRTrack_deliver_eq_stepDeliverTrR (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (lam : Pt) (qep : ℕ)
    (cfg : SM.ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (Q : Party) (w : List (BitVec 8))
    (s : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8))) :
    stepRTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep cfg
      (.inl (.inl (.inr (Q, w)))) s stTrR =
      (stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep cfg (.inl (.inl (.inr (Q, w)))) s >>=
        fun res_s => pure (res_s, stepDeliverTrR P.C.F K stTrR Q w res_s.1)) := by
  rw [stepRTrack_deliver_eq]
  congr 1; funext res_s
  dsimp only [stepDeliverTrR]
  have hj : List.findIdx?
      (fun wp => (instBEqOfDecidableEq.beq wp.1 w) && (instBEqOfDecidableEq.beq wp.2 Q.other))
      stTrR.2.reverse =
      List.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) stTrR.2.reverse := by
    congr 1; funext wp; rw [thb_list_beq_eq_dec_beq]
  rw [hj]
  rcases res_s with ⟨ans, s'⟩
  cases ans with
  | none => rfl
  | some rr => cases rr <;> cases List.findIdx? _ _ <;> rfl

theorem stepSimCEagerTrack_deliver_eq_stepDeliverTrC (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (trC : KemFailTrackState P.C.F) (ec : Party → BitVec 256) :
    stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x trC ec =
      (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec >>=
        fun res => pure (res.1, ((res.2.1, stepDeliverTrC P.C.F K x.1.base.honest trC Q w res.1), res.2.2))) := rfl

private theorem thb_stepRTrack_fst_mem_or_eq {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain)
    (s : SM.GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ∀ z ∈ support (stepRTrack F K sm Δ qep cfg q s stTr),
      z.1.2 = s ∨ z.1 ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s) := by
  have hls : ∀ {τ α : Type} (c0 : ProbComp α) (t0 : τ),
      (liftM c0 : StateT τ ProbComp α).run t0 = (c0 >>= fun a => pure (a, t0)) := fun _ _ => rfl
  rcases q with ((((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · intro z hz
    change z ∈ support (((KemFailTrackBridge.transmitRTrackHalted F K sm Δ qep cfg (Q, m, rc)).run s).run stTr) at hz
    unfold KemFailTrackBridge.transmitRTrackHalted at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
    · rename_i hok; split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
      · rename_i hwin
        simp only [StateT.run_bind, StateT.run_lift, hls, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨⟨coins, bad⟩, hsam, hz⟩; dsimp only at hz
        cases hep : s.epMgmt Δ qep Q bad with
        | none => rw [hep] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
        | some s₁ =>
          rw [hep] at hz; rcases stTr with ⟨tr, hw⟩
          by_cases hcand : (KemFailTrackBridge.stepKemFailSend F K tr Q coins).cand.isSome = true
          · simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
              pure_bind, hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
          · simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
              pure_bind, hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz; subst hz
            refine Or.inr ?_
            simp only [SM.oracleImplR, QueryImpl.add_apply, SM.transmitR, SM.transmitImpl,
              StateT.run_bind, StateT.run_get, StateT.run_lift, hls, StateT.run_monadLift,
              MonadLift.monadLift, StateT.run_pure, pure_bind, bind_assoc, hok, hwin,
              Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
            refine ⟨(coins, bad), hsam, ?_⟩
            simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff]; rfl
  · intro z hz
    change z ∈ support (((KemFailTrackBridge.challRTrackHalted F K sm Δ qep cfg (Q, m₀, m₁, rc)).run s).run stTr) at hz
    unfold KemFailTrackBridge.challRTrackHalted at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
    · rename_i hok; split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
      · rename_i hwin
        simp only [StateT.run_bind, StateT.run_lift, hls, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨⟨coins, bad⟩, hsam, hz⟩; dsimp only at hz
        cases hep : s.epMgmt Δ qep Q bad with
        | none => rw [hep] at hz; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
        | some s₁ =>
          rw [hep] at hz; dsimp only at hz; split at hz
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
          · rename_i hch; rcases stTr with ⟨tr, hw⟩
            by_cases hcand : (KemFailTrackBridge.stepKemFailSend F K tr Q coins).cand.isSome = true
            · simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
            · simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz; subst hz
              refine Or.inr ?_
              simp only [SM.oracleImplR, QueryImpl.add_apply, SM.challR, SM.challImpl,
                StateT.run_bind, StateT.run_get, StateT.run_lift, hls, StateT.run_monadLift,
                MonadLift.monadLift, StateT.run_pure, pure_bind, bind_assoc, hok, hwin,
                Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
              refine ⟨(coins, bad), hsam, ?_⟩
              simp only [hep, hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, support_pure, Set.mem_singleton_iff]; rfl
  · intro z hz; rw [stepRTrack_deliver_eq] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres
  · intro z hz; rw [stepRTrack_inject_eq] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres
  · intro z hz; rw [stepRTrack_corr_eq] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres

private theorem thb_evalDist_runRContTrack_preserve {Key St Msg RCoins C α : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (inv : SM.GameState St Msg C → Prop)
    (hstep : ∀ q s, inv s → ∀ z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s), inv z.2)
    (oa : SM.AdversaryComp St Msg (BitVec 512) C α)
    (s : SM.GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) (hs : inv s)
    (G : (α × SM.GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C → ProbComp Bool)
    (hG : ∀ z, inv z.1.2 → 𝒟[G z] {true} = 1) :
    𝒟[runRContTrack F K sm Δ qep cfg oa s stTr >>= G] {true} = 1 := by
  refine Construction.AuthL11.evalDist_bind_eq_one _ G ?_
  induction oa using OracleComp.inductionOn generalizing s stTr with
  | pure a =>
    intro z hz; rw [runRContTrack_pure] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hG _ hs
  | query_bind t cont ih =>
    intro z hz; rcases t with u | q
    · rw [runRContTrack_inl_bind] at hz; simp only [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨y, _, hz⟩; exact ih y s stTr hs z hz
    · rw [runRContTrack_inr_bind] at hz; simp only [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨w, hw, hz⟩
      have hinv' : inv w.1.2 := by
        rcases thb_stepRTrack_fst_mem_or_eq F K sm Δ qep cfg q s stTr w hw with heq | hmem
        · rw [heq]; exact hs
        · exact hstep q s hs w.1 hmem
      exact ih w.1.1 w.1.2 w.2 hinv' z hz

private theorem thb_stepSimCEagerTrack_preserve_win_true (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hwin : x.2.1.win = true) :
    ∀ z ∈ support (stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm x tr ec),
      z.2.1.1.2.1.win = true := by
  have hsend : ∀ Q m₀ chal r,
      ∀ z ∈ support (stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep none Q m₀ chal r x tr ec),
        z.2.1.1.2.1.win = true := by
    intro Q m₀ chal r z hz; unfold stepSimCEagerSendTrack at hz
    simp only [hwin, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨z₀, hz₀, hz⟩
    have hz₀_win : z₀.2.win = true :=
      simulateQ_run_preserve
        (SM.oracleImpl (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (2 + 1) (qep + 1) SM.Config.h1)
        (fun s => s.win = true)
        (fun q' s hs => oracleImpl_run_of_win_true
          (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (2 + 1) (qep + 1) SM.Config.h1 q' s hs)
        _ x.2.1 hwin z₀ hz₀
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hz₀_win
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hz₀_win
  intro z hz; rcases q_sm with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hsend Q m₀ none r' z hz
  · exact hsend Q m₀ (some m₁) r' z hz
  · simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep
      (.inl (.inl (.inr (Q, w)))) x ec hwin res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep
      (.inl (.inr (Q, w))) x ec hwin res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep (.inr Q) x ec hwin res hres

private theorem thb_evalDist_runSimCEagerTrack_win_true {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hwin : x.2.1.win = true)
    (F : α × ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)) → ProbComp Bool)
    (hF : ∀ z, z.2.1.1.2.1.win = true → 𝒟[F z] {true} = 1) :
    𝒟[runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none oa x tr ec >>= F] {true} = 1 := by
  unfold runSimCEagerTrack
  refine Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz => hF z (simulateQ_run_preserve
    (simEagerImplCTrack P K ℓ Dh encPt encT decT idOf lam qep none)
    (fun s => s.1.1.2.1.win = true)
    (fun q s hs => thb_stepSimCEagerTrack_preserve_win_true P K ℓ Dh encPt encT decT idOf lam qep
      q s.1.1 s.1.2 s.2 hs) oa ((x, tr), ec) hwin z hz)

private theorem thb_stepSimCEagerTrack_of_stopped (P : Params PQ (BitVec 512)) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hstop : x.1.base.stopped = true) (hec : ValidEagerCoins x.1.base.mir ec) :
    stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k q_sm x tr ec =
      pure (smRangeNone q_sm, ((x, tr), ec)) := by
  have hbase := stepSimCEager_of_stopped P ℓ Dh encPt encT decT idOf lam qep k q_sm x ec hstop hec
  have hsend : ∀ Q m₀ chal r,
      stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal r x tr ec =
        pure (none, ((x, tr), ec)) := by
    intro Q m₀ chal r; unfold stepSimCEagerSendTrack
    simp only [hstop, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hrun : (simSendCTrackHalted P K qep (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        idHook Q m₀ chal r).run (x.1, tr) = pure (none, (x.1, tr)) := by
      unfold simSendCTrackHalted; simp [hstop, StateT.run_bind, StateT.run_get, StateT.run_pure]
    rw [hrun]; rcases x with ⟨sC, s_fig8, fl⟩; simp [simulateQ_pure, StateT.run_pure]
  rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hsend Q m₀ none r
  · exact hsend Q m₀ (some m₁) r
  · change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec >>= _) = _
    rw [hbase]; simp [smRangeNone]
  · change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inr (Q, w))) x ec >>= _) = _
    rw [hbase]; simp [smRangeNone]
  · change (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inr Q) x ec >>= _) = _
    rw [hbase]; simp [smRangeNone]

private theorem thb_evalDist_runSimCEagerTrack_stopped_and_win {α : Type}
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hstop : x.1.base.stopped = true) (hec : ValidEagerCoins x.1.base.mir ec) :
    𝒟[runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep k oa x tr ec >>=
        fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)] =
      𝒟[(pure x.2.1.win : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runSimCEagerTrack_pure, hstop]
  | query_bind q' cont ih =>
    rcases q' with u | q_sm
    · simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool)) fun y => ih y).trans
        (OracleComp.evalDist_bind_const _ _)
    · simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inr_bind,
        thb_stepSimCEagerTrack_of_stopped P K ℓ Dh encPt encT decT idOf lam qep k q_sm x tr ec hstop hec,
        pure_bind]
      exact ih (smRangeNone q_sm)

private theorem thb_simSendCTrackHalted_stopped_and_amb (P : Params PQ (BitVec 512)) (K : MlKem)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (s_f : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (z : (Option (List (BitVec 8)) × (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F)) ×
      SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hz : z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) ((simSendCTrackHalted P K qep fig idHook Q m₀ chal r).run (sC, tr))).run s_f)) :
    z.1.2.1.base.stopped = sC.base.stopped ∧ z.1.2.1.base.amb = sC.base.amb := by
  have hlift : ∀ {α β : Type} (m : Fig8Comp Pt ℓ α)
      (k : α → StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ) β)
      (st : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F),
      ((StateT.lift m >>= k).run st) = (m >>= fun a => (k a).run st) := fun _ _ _ => by simp [StateT.run_bind, StateT.run_lift]
  unfold simSendCTrackHalted at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp only [StateT.run_pure, simulateQ, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl⟩
  · cases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with
    | none => rw [hep] at hz; simp only [StateT.run_pure, simulateQ, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl⟩
    | some s₁ =>
      rw [hep] at hz; dsimp only at hz; split at hz
      · simp only [StateT.run_pure, simulateQ, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl⟩
      · change z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) ((StateT.lift _ >>= _).run (sC, tr))).run s_f) at hz
        rw [hlift, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨⟨rq, s_f₁⟩, _, hz⟩; dsimp only at hz; split at hz
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨rfl, rfl⟩
        · change z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) ((StateT.lift _ >>= _).run (sC, tr))).run s_f₁) at hz
          rw [hlift, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨⟨rc, s_f₂⟩, _, hz⟩; dsimp only at hz
          cases hmk : mkPub (P := P) sC.base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with
          | none =>
            rw [hmk] at hz; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨rfl, rfl⟩
          | some pp =>
            rcases pp with ⟨pq', pub⟩; rw [hmk] at hz; dsimp only at hz
            change z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) ((StateT.lift _ >>= _).run (sC, tr))).run s_f₂) at hz
            rw [hlift, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
            rcases hz with ⟨⟨res, s_f₃⟩, _, hz⟩
            cases res <;> {
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨rfl, rfl⟩ }

private theorem thb_stepSimCEagerTrack_none_stopped_and_amb_le (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (lam : Pt) (qep : ℕ)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (z : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm ×
      ((JointC PQ Pt ℓ × KemFailTrackState P.C.F) × (Party → BitVec 256)))
    (hz : z ∈ support (stepSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none q_sm x tr ec)) :
    z.2.1.1.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ z.2.1.1.1.base.amb := by
  have hsend : ∀ Q m₀ chal r z,
      z ∈ support (stepSimCEagerSendTrack P K ℓ Dh encPt encT decT idOf lam qep none Q m₀ chal r x tr ec) →
      z.2.1.1.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ z.2.1.1.1.base.amb := by
    intro Q m₀ chal r z hz; unfold stepSimCEagerSendTrack at hz; split at hz
    · cases hep : x.1.base.mir.epMgmt 3 qep Q r.isSome with
      | none => rw [hep] at hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
      | some s₁ =>
        rw [hep] at hz; dsimp only at hz; split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
        · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨rq, _, hz⟩; split at hz
          · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
          · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨_, _, rfl⟩
            have hcx : ∀ (s' : SimState PQ Pt ℓ) (res : Option (List (BitVec 8))),
                (cxSend P Dh encPt encT idOf lam Q x.1 s' res).base = s' := fun _ res => by cases res <;> rfl
            dsimp only; rw [hcx]; unfold simSendStep; dsimp only
            cases LibsignalSim.mkPub (P := P) x.sim.1 Q rq
                (if s₁.epoch Q ≠ x.sim.1.mir.epoch Q then BitVec.ofNat 32 (x.sim.1.mir.idx Q - 1) else x.sim.1.pn Q) with
            | none => exact ⟨rfl, le_rfl⟩
            | some pp => rcases pp with ⟨_, _⟩; dsimp only; split <;> exact ⟨rfl, le_rfl⟩
    · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨z₀, hz₀, hz⟩
      have hz₀_sa := thb_simSendCTrackHalted_stopped_and_amb P K (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) qep Q m₀ chal r x.1 tr x.2.1 z₀ hz₀
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨hz₀_sa.1, hz₀_sa.2.ge⟩
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨_, _, rfl⟩; exact ⟨hz₀_sa.1, hz₀_sa.2.ge⟩
  rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hsend Q m₀ none r z hz
  · exact hsend Q m₀ (some m₁) r z hz
  · simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact n1_stepSimCEager_none_stopped_and_amb_le P ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x ec res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact n1_stepSimCEager_none_stopped_and_amb_le P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q, w))) x ec res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact n1_stepSimCEager_none_stopped_and_amb_le P ℓ Dh encPt encT decT idOf lam qep (.inr Q) x ec res hres

private theorem thb_evalDist_runSimCEagerTrack_stopped_win_of_lt_amb {α : Type}
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep j : ℕ)
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (x : JointC PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (ec : Party → BitVec 256)
    (hstop : x.1.base.stopped = false) (hlt : j < x.1.base.amb) :
    𝒟[runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some j) oa x tr ec >>=
        fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)] =
      𝒟[(pure false : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing x tr ec with
  | pure a => simp [runSimCEagerTrack_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inl_bind, bind_assoc]
      exact evalDist_bind_const_of_support _ _ (pure false) fun y _ => ih y x tr ec hstop hlt
    | inr q_sm =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inr_bind, bind_assoc]
      rw [stepSimCEagerTrack_some_eq_none_of_not_div P K ℓ Dh encPt encT decT idOf lam qep j q_sm x tr ec (Nat.ne_of_lt hlt)]
      refine evalDist_bind_const_of_support _ _ (pure false) fun r hr => ?_
      have hstep := thb_stepSimCEagerTrack_none_stopped_and_amb_le P K ℓ Dh encPt encT decT idOf lam qep q_sm x tr ec r hr
      exact ih r.1 r.2.1.1 r.2.1.2 r.2.2 (hstep.1.trans hstop) (Nat.lt_of_lt_of_le hlt hstep.2)

private theorem thb_simRecvStepCGen_honest (P : Params PQ (BitVec 512)) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (c3a : Bool) (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (x : JointC PQ Pt ℓ) :
    (simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep c3a Q w isDel x).2.1.base.honest =
      x.1.base.honest := by
  have honAcc : ∀ isDel' t i m ci? T pq' (s : SimState PQ Pt ℓ),
      (onAcceptPure qep Q w isDel' t i m ci? T pq' s).2.honest = s.honest := by
    intro isDel' t i m ci? T pq' s; unfold onAcceptPure; dsimp only; repeat' (first | rfl | split)
  have honAns : ∀ ci? T pq' res (s : SimState PQ Pt ℓ),
      (onAnswerPure qep Q w isDel ci? T pq' res s).2.honest = s.honest := by
    intro ci? T pq' res s; unfold onAnswerPure
    cases res with
    | none => rfl
    | some r => cases r with | rejected => rfl | accepted t i pm => exact honAcc isDel t i _ ci? T pq' s
  have honFwd : ∀ c3a' ci? T pq' (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) (y : JointC PQ Pt ℓ),
      (fwdCPure P ℓ Dh encPt encT idOf lam qep c3a' Q w isDel ci? T pq' honestC c' y).2.1.base.honest =
        y.1.base.honest := by
    intro c3a' ci? T pq' honestC c' y; unfold fwdCPure; dsimp only
    cases honestC with
    | none => exact honAns ci? T pq' _ y.1.base
    | some c =>
      dsimp only; split
      · cases predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
            (fs := lFS P.C P.codec ℓ encT idOf 25000) P y.1 Q w c c' with
        | none => rfl
        | some o => cases o with
          | none => rfl
          | some tipm =>
            rcases tipm with ⟨t, i, pm⟩; dsimp only; split
            · exact honAcc true t i pm.2 ci? T pq' y.1.base
            · rfl
      · exact honAns ci? T pq' _ y.1.base
  have hite : ∀ {c : Prop} [Decidable c] {a b : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ},
      a.2.1.base.honest = x.1.base.honest → b.2.1.base.honest = x.1.base.honest →
      (if c then a else b).2.1.base.honest = x.1.base.honest := by
    intro c _ a b ha hb; by_cases hc : c <;> simp only [hc, ↓reduceIte]; exacts [ha, hb]
  unfold simRecvStepCGen; dsimp only
  refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
  cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => rfl
  | some hb =>
    rcases hb with ⟨h, _⟩; dsimp only; refine hite rfl (hite rfl ?_)
    cases P.spqr.recv (x.1.base.pq Q) h.pqRatchet with
    | error _ => rfl
    | ok ps =>
      rcases ps with ⟨pq', _⟩; dsimp only
      cases (x.1.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci => dsimp only; exact hite rfl (honFwd c3a (some ci) h.senderRatchetKey pq' _ _ x)
      | none =>
        dsimp only; refine hite rfl (hite rfl ?_)
        set x₁ : JointC PQ Pt ℓ :=
          if (inReceiveOnlyEpoch x.1.base.mir Q || (Q == Party.A && (x.1.base.chains Q).any (·.key.isNone))) then
            ({ x.1 with base := { x.1.base with amb := x.1.base.amb + 1 } }, x.2) else x
        have hx₁ : x₁.1.base.honest = x.1.base.honest := by dsimp only [x₁]; split <;> rfl
        refine hite hx₁ ?_
        cases decT h.senderRatchetKey with
        | none => exact hx₁
        | some _ =>
          dsimp only; refine hite ?_ ?_
          · unfold fwdEvictCPure; dsimp only; split
            · exact hx₁
            · exact (honFwd false none h.senderRatchetKey pq' none _ x₁).trans hx₁
          · exact (honFwd c3a none h.senderRatchetKey pq' _ _ x₁).trans hx₁

private theorem thb_simRecvUsesCoin_none (P : Params PQ (BitVec 512)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    simRecvUsesCoin P encT decT none Q w isDel st = false := by
  unfold simRecvUsesCoin; have hnone : ((none : Option ℕ) == some st.1.amb) = false := rfl
  dsimp only; simp only [hnone, Bool.and_false, Bool.false_eq_true, ite_false]
  repeat' (first | rfl | split)

private theorem thb_simRecvStops_none (P : Params PQ (BitVec 512)) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    simRecvStops P ℓ Dh encPt encT decT idOf lam qep none Q w isDel st = false := by
  have hst : (simRecvStep P ℓ Dh encPt encT decT idOf lam qep none Q w isDel 0 st).2.1.stopped = st.1.stopped := by
    have hite : ∀ {c : Prop} [Decidable c]
        {a b : Option (RecvResult (Plain ℓ)) × (SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))},
        a.2.1.stopped = st.1.stopped → b.2.1.stopped = st.1.stopped →
        (if c then a else b).2.1.stopped = st.1.stopped := by
      intro c _ a b ha hb; by_cases hc : c <;> simp only [hc, ↓reduceIte]; exacts [ha, hb]
    unfold simRecvStep; dsimp only
    refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
    cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => rfl
    | some hb =>
      rcases hb with ⟨h, _⟩; dsimp only; refine hite rfl ?_
      cases P.spqr.recv (st.1.pq Q) h.pqRatchet with
      | error _ => rfl
      | ok ps =>
        rcases ps with ⟨pq', _⟩; dsimp only
        cases (st.1.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
        | some ci => dsimp only; exact hite rfl (onAnswerPure_stopped _ _ _ _ _ _ _ _ _)
        | none =>
          dsimp only; refine hite rfl (hite rfl ?_)
          have hnone : ((none : Option ℕ) == some st.1.amb) = false := rfl
          simp only [hnone, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          set s₁ : SimState PQ Pt ℓ :=
            if (inReceiveOnlyEpoch st.1.mir Q || (Q == Party.A && (st.1.chains Q).any (·.key.isNone))) then
              { st.1 with amb := st.1.amb + 1 } else st.1
          have hs₁ : s₁.stopped = st.1.stopped := by dsimp only [s₁]; split <;> rfl
          refine hite hs₁ ?_
          cases decT h.senderRatchetKey with
          | none => exact hs₁
          | some _ => dsimp only; exact (onAnswerPure_stopped _ _ _ _ _ _ _ _ _).trans hs₁
  unfold simRecvStops; rw [hst]; cases st.1.stopped <;> simp

theorem stepSimCEager_deliver_preserve_honest (P : Params PQ (BitVec 512)) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256) :
    ∀ z ∈ support (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inl (.inl (.inr (Q, w)))) x ec),
      z.2.1.1.base.honest = x.1.base.honest := by
  intro z hz
  rw [stepSimCEager_deliver_of_not_stops P ℓ Dh encPt encT decT idOf lam qep none Q w x ec
    (thb_simRecvUsesCoin_none P encT decT Q w true x.sim)
    (thb_simRecvStops_none P ℓ Dh encPt encT decT idOf lam qep Q w true x.sim)] at hz
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, _, rfl⟩
  exact thb_simRecvStepCGen_honest P ℓ Dh encPt encT decT idOf lam qep true Q w true x

theorem stepSimCEager_inject_preserve_honest (P : Params PQ (BitVec 512)) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256) :
    ∀ z ∈ support (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inl (.inr (Q, w))) x ec),
      z.2.1.1.base.honest = x.1.base.honest := by
  intro z hz
  change z ∈ support (stepSimCEagerInject P ℓ Dh encPt encT decT idOf lam qep none Q w x ec) at hz
  unfold stepSimCEagerInject at hz
  rw [thb_simRecvUsesCoin_none P encT decT Q w false x.sim] at hz
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evictStopsC_none, stepSimC,
    thb_simRecvStops_none P ℓ Dh encPt encT decT idOf lam qep Q w false x.sim,
    stepSimCNone_inject_eq, pure_bind, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, _, rfl⟩
  exact thb_simRecvStepCGen_honest P ℓ Dh encPt encT decT idOf lam qep true Q w false x

theorem stepSimCEager_corr_preserve_honest (P : Params PQ (BitVec 512)) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256) :
    ∀ z ∈ support (stepSimCEager P ℓ Dh encPt encT decT idOf lam qep none (.inr Q) x ec),
      z.2.1.1.base.honest = x.1.base.honest := by
  intro z hz
  change z ∈ support (stepSimCEagerCorr P ℓ Dh encPt encT decT idOf lam qep none Q x ec) at hz
  unfold stepSimCEagerCorr at hz
  change z ∈ support (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inr Q) x >>= _) at hz
  rw [c8_stepSimCNone_corr_eq] at hz
  simp only [pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, _, rfl⟩
  unfold c8_simCorrPureC; dsimp only
  split
  · rfl
  · split
    · rfl
    · cases corrPure Q x.2.1 with
      | mk o s' => cases o <;> rfl

/-- Tracker-halted `StepEnvC` for `deliver (Q, w)`, updating `(stTrR, trC)` via `stepDeliverTr{R,C}`. -/
def stepEnvC_track_deliver {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (post : α → Bool)
    (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (honest₀ : List (List (BitVec 8) × Fig8C Pt)) (trC : KemFailTrackState P.C.F) :
    StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))) where
  contR ans s_R :=
    runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) (cont ans) s_R
      (stepDeliverTrR P.C.F K stTrR Q w ans) >>= fun z => pure (post z.1.1 || z.1.2.win)
  contSim ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec >>= fun z => pure (post z.1 || z.2.1.1.2.1.win)
  contWin0 ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec >>= fun z => pure z.2.1.1.2.1.win
  contWinS j ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some j) (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec >>= fun z =>
      pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win)
  contEps ans s_R :=
    runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) (cont ans) s_R
      (stepDeliverTrR P.C.F K stTrR Q w ans) >>= fun z =>
      pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0)))
  contHid ans x ec :=
    runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec
  postOk sC' := sC'.base.honest = honest₀
  h_stopped_win j ans x ec hstop hec :=
    thb_evalDist_runSimCEagerTrack_stopped_and_win P K ℓ Dh encPt encT decT idOf lam qep (some j)
      (cont ans) x (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec hstop hec
  h_lt_amb j ans x ec hstop hlt :=
    thb_evalDist_runSimCEagerTrack_stopped_win_of_lt_amb P K ℓ Dh encPt encT decT idOf lam qep j
      (cont ans) x (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec hstop hlt
  h_win_sim ans x ec hwin :=
    thb_evalDist_runSimCEagerTrack_win_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec hwin _ (fun z hz => by simp [hz])
  h_win_win0 ans x ec hwin :=
    thb_evalDist_runSimCEagerTrack_win_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec hwin _ (fun z hz => by simp [hz])
  h_win_R ans s_R hwin :=
    thb_evalDist_runRContTrack_preserve P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) (fun st => st.win = true)
      (fun q st hst => oracleImplR_run_of_win_true _ 3 qep _ q st hst) (cont ans) s_R
      (stepDeliverTrR P.C.F K stTrR Q w ans) hwin _ (fun z hz => by simp [hz])
  h_eps0 ans s_R heps :=
    thb_evalDist_runRContTrack_preserve P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) eps0Cond
      (fun q st hst => oracleImplR_run_of_eps0 _ 3 qep _ q st hst) (cont ans) s_R
      (stepDeliverTrR P.C.F K stTrR Q w ans) heps _
      (fun z hz => by rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  h_fl ans x ec hfl :=
    evalDist_runHidCTrack_of_fl_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      (stepDeliverTrC P.C.F K honest₀ trC Q w ans) ec hfl

/-- Tracker-halted `StepEnvC` for tracker-preserving queries (`inject` and `corr`). -/
def stepEnvC_track_noTr {α : Type} (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (honest₀ : List (List (BitVec 8) × Fig8C Pt)) (trC : KemFailTrackState P.C.F) :
    StepEnvC PQ Pt ℓ ((SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm) where
  contR ans s_R :=
    runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) (cont ans) s_R stTrR >>=
      fun z => pure (post z.1.1 || z.1.2.win)
  contSim ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (cont ans) x trC ec >>=
      fun z => pure (post z.1 || z.2.1.1.2.1.win)
  contWin0 ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep none (cont ans) x trC ec >>=
      fun z => pure z.2.1.1.2.1.win
  contWinS j ans x ec :=
    runSimCEagerTrack P K ℓ Dh encPt encT decT idOf lam qep (some j) (cont ans) x trC ec >>=
      fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win)
  contEps ans s_R :=
    runRContTrack P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) (cont ans) s_R stTrR >>=
      fun z => pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0)))
  contHid ans x ec :=
    runHidCTrack P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x trC ec
  postOk sC' := sC'.base.honest = honest₀
  h_stopped_win j ans x ec hstop hec :=
    thb_evalDist_runSimCEagerTrack_stopped_and_win P K ℓ Dh encPt encT decT idOf lam qep (some j)
      (cont ans) x trC ec hstop hec
  h_lt_amb j ans x ec hstop hlt :=
    thb_evalDist_runSimCEagerTrack_stopped_win_of_lt_amb P K ℓ Dh encPt encT decT idOf lam qep j
      (cont ans) x trC ec hstop hlt
  h_win_sim ans x ec hwin :=
    thb_evalDist_runSimCEagerTrack_win_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      trC ec hwin _ (fun z hz => by simp [hz])
  h_win_win0 ans x ec hwin :=
    thb_evalDist_runSimCEagerTrack_win_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x
      trC ec hwin _ (fun z hz => by simp [hz])
  h_win_R ans s_R hwin :=
    thb_evalDist_runRContTrack_preserve P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT)) (fun st => st.win = true)
      (fun q st hst => oracleImplR_run_of_win_true _ 3 qep _ q st hst) (cont ans) s_R stTrR hwin _
      (fun z hz => by simp [hz])
  h_eps0 ans s_R heps :=
    thb_evalDist_runRContTrack_preserve P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT)) eps0Cond
      (fun q st hst => oracleImplR_run_of_eps0 _ 3 qep _ q st hst) (cont ans) s_R stTrR heps _
      (fun z hz => by rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  h_fl ans x ec hfl :=
    evalDist_runHidCTrack_of_fl_true P K ℓ Dh encPt encT decT idOf lam qep (cont ans) x trC ec hfl

theorem closeByStateCTrack_deliver_of_closeByStateCK {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (h : CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w))))
      (stepEnvC_track_deliver P K ℓ Dh encPt encT decT idOf lam qep post Q w cont stTrR sC.base.honest trC)
      s_R sC s_fig8 fl ec winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr (.inl (.inl (.inr (Q, w)))))) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  have h' := h (stepSimCEager_deliver_preserve_honest P ℓ Dh encPt encT decT idOf lam qep Q w (sC, s_fig8, fl) ec)
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_ h'
  · simp only [runRContTrack_inr_bind, stepRTrack_deliver_eq_stepDeliverTrR, bind_assoc, pure_bind, stepEnvC_track_deliver]
  · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack_deliver_eq_stepDeliverTrC, bind_assoc, pure_bind, stepEnvC_track_deliver]
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero => simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack_deliver_eq_stepDeliverTrC, bind_assoc, pure_bind, stepEnvC_track_deliver]
    | succ j =>
      dsimp only [stepEnvC_track_deliver]; split
      · rfl
      · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack_deliver_eq_stepDeliverTrC, bind_assoc, pure_bind]
  · simp only [runRContTrack_inr_bind, stepRTrack_deliver_eq_stepDeliverTrR, bind_assoc, pure_bind, stepEnvC_track_deliver]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, stepSimCEagerTrack_deliver_eq_stepDeliverTrC, bind_assoc, pure_bind, stepEnvC_track_deliver]

theorem closeByPostK_track_deliver_of_closeByStateCTrack {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (honest₀ : List (List (BitVec 8) × Fig8C Pt)) (trC : KemFailTrackState P.C.F)
    (ans : Option (RecvResult (Plain ℓ)))
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl' : Bool)
    (ec' : Party → BitVec 256) (winBefore' : ℕ → Bool)
    (h : sC'.base.honest = honest₀ →
      CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R'
        (stepDeliverTrR P.C.F K stTrR Q w ans) sC' (stepDeliverTrC P.C.F K honest₀ trC Q w ans)
        s_fig8' fl' ec' winBefore') :
    CloseByPostK P ℓ Dh encPt qep q δ
      (stepEnvC_track_deliver P K ℓ Dh encPt encT decT idOf lam qep post Q w cont stTrR honest₀ trC)
      ans s_R' sC' s_fig8' fl' ec' winBefore' := by
  intro hhon
  refine closeByRefinesH_congr_all rfl rfl (fun idx _ => ?_) rfl rfl (h hhon)
  cases idx <;> rfl

theorem closeByStateCTrack_inject_of_closeByStateCK {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (h : CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inr (Q, w)))
      (stepEnvC_track_noTr P K ℓ Dh encPt encT decT idOf lam qep post (.inl (.inr (Q, w))) cont stTrR sC.base.honest trC)
      s_R sC s_fig8 fl ec winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr (.inl (.inr (Q, w))))) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  have h' := h (stepSimCEager_inject_preserve_honest P ℓ Dh encPt encT decT idOf lam qep Q w (sC, s_fig8, fl) ec)
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_ h'
  · simp only [runRContTrack_inr_bind, stepRTrack_inject_eq, bind_assoc, pure_bind, stepEnvC_track_noTr]
  · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero => simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl
    | succ j =>
      dsimp only [stepEnvC_track_noTr]; split
      · rfl
      · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind]; rfl
  · simp only [runRContTrack_inr_bind, stepRTrack_inject_eq, bind_assoc, pure_bind, stepEnvC_track_noTr]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl

theorem closeByStateCTrack_corr_of_closeByStateCK {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (Q : Party)
    (cont : Option (GhostState PQ) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (trC : KemFailTrackState P.C.F)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl : Bool)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (h : CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inr Q)
      (stepEnvC_track_noTr P K ℓ Dh encPt encT decT idOf lam qep post (.inr Q) cont stTrR sC.base.honest trC)
      s_R sC s_fig8 fl ec winBefore) :
    CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query
        (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)))
        (.inr (.inr Q))) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  have h' := h (stepSimCEager_corr_preserve_honest P ℓ Dh encPt encT decT idOf lam qep Q (sC, s_fig8, fl) ec)
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_ h'
  · simp only [runRContTrack_inr_bind, stepRTrack_corr_eq, bind_assoc, pure_bind, stepEnvC_track_noTr]
  · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero => simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl
    | succ j =>
      dsimp only [stepEnvC_track_noTr]; split
      · rfl
      · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind]; rfl
  · simp only [runRContTrack_inr_bind, stepRTrack_corr_eq, bind_assoc, pure_bind, stepEnvC_track_noTr]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, stepSimCEagerTrack, bind_assoc, pure_bind, stepEnvC_track_noTr]; rfl

theorem closeByPostK_track_noTr_of_closeByStateCTrack {α : Type} (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (cont : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8)) α)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack P.C.F (List (BitVec 8)))
    (honest₀ : List (List (BitVec 8) × Fig8C Pt)) (trC : KemFailTrackState P.C.F)
    (ans : (SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm)
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (fl' : Bool)
    (ec' : Party → BitVec 256) (winBefore' : ℕ → Bool)
    (h : sC'.base.honest = honest₀ →
      CloseByStateCTrack P K ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R'
        stTrR sC' trC s_fig8' fl' ec' winBefore') :
    CloseByPostK P ℓ Dh encPt qep q δ
      (stepEnvC_track_noTr P K ℓ Dh encPt encT decT idOf lam qep post q_sm cont stTrR honest₀ trC)
      ans s_R' sC' s_fig8' fl' ec' winBefore' := by
  intro hhon
  refine closeByRefinesH_congr_all rfl rfl (fun idx _ => ?_) rfl rfl (h hhon)
  cases idx <;> rfl

end StepEnvBridge

end CryptoGames.LibsignalSM.Proofs.Refinement
