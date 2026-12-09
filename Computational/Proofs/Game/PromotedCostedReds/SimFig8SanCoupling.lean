/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.SM.GameCosted
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.EtM

/-!
# Sanitized `simFig8` Snapshot Invariant, Game Coupling, and `SimFig8EvalOk` Bridge

Proves preservation of the combined snapshot and ghost-chain invariant `SanSnapExtra` under
`simFig8OracleSan`, couples `simFig8ClampSan` with `simFig8ClampTG` and `libsignalToModularSchemeSim`
in `SM.run`, and derives `SimFig8EvalOk` for `simFig8ProgOfStep`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling

open OracleSpec OracleComp
open ReductionDsl (Comp handlerImpl isGameQuery bits atomicSessionOps fig8SmIface
  e2eSessionCodec GhostStT smQT smRT)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState skipKeys fromAEADPRG)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lChainPRG lAead lFS lFig8 dummyKey ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8C Fig8Comp GhostChain SimState
  initSim toGhost toWire pushChain inReceiveOnlyEpoch SemHook SimCStateBounded
  mkPub simParseRecvC fig8Clamp fsClampSim simKDecryptFig8
  onAcceptPure onAnswerPure scPostSendPure evalCKClamp
  semDrawSendCoins semSendHook semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook
  semCorrHookDedup semHandleHookDedup makesAtMostQueries_iff_isGameQuery)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC
  sentEval predictReceive chainSeedAt snapshotMessageKeySeed)
open CryptoGames.SM (GameState RecvResult partyEnc partyDec noBobSendInEpoch0
  noAliceCorrWhileAliceBelowEpoch10)
open CryptoGames.SM.Construction (Header PartyState initParty)
open CryptoGames.LibsignalSession (ShaCompress Crypto IdentityKey PublicKey PrivateKey GhostState
  ChainKey Params SignalMessage SignalMessageProtoCodec signalWireCodec rootCreateChain)
open CryptoGames.LibsignalSM.Proofs.Refinement (tryFrom_of_parse)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes idsOf paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (sanRS sanGamma sanAt fig8San fsSan fig8StTruncSkB chainSeedAtB snapshotMessageKeySeedB
   figS fsS evalCKS semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS semRecvHookS
   semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
  (simFig8OracleSan simFig8ClampSan SanExtra simFig8ProgOfStep_eval_san)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
  (simFig8ClampSan_queries simFig8ClampSan_equalPub simFig8ClampSan_sendShort
   sanExtra_init sanExtra_step)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (lengthsOk_paramsIdsWithSpqr_v1 simFullT simFullDec simFig8ProgOfStep fig8IdSemHook
   semCorrHookTGDedup simFig8OracleTG simFig8OracleTGDedup simFig8ClampTG
   run'_simulateQ_simFig8OracleTGDedup_eq
   sm_run_simFig8ClampTG_eq sm_game_simFig8ClampTG_eq simCNoneWinEvent_eq_sm_run_simFig8ClampTG
   SimFig8EvalOk SimFig8AtomicStepBundle atomicFig8RedDescBits simFig8ProgOfStep_gRedBounded
   simFig8ProgOfStep_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicCompDescBits ratchetDescBudget)

/-! ## Snapshot well-formedness and `SanSnapExtra` -/

/-- Well-formedness of a corruption `GhostState` snapshot: at most 5 receiver chains, at most 2000
stored message keys per chain, and 32-byte message-key seeds. -/
@[expose] def SnapWF {PQ : Type} (gh : GhostState PQ) : Prop :=
  gh.session.receiverChains.length ≤ 5 ∧
    ∀ rc ∈ gh.session.receiverChains,
      rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32

/-- Combined simulator-only invariant for atomic `simFig8` steps: tight SPQR states (`SanExtra`),
bounded ghost chains (`≤ 5` chains, `≤ 2000` skipped indices), `SnapWF` on all snapshots, and
canonical wire encoding on `honest`. -/
@[expose] def SanSnapExtra {ℓ : ℕ} {Pt : Type} (C : Crypto) (K : MlKem)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) : Prop :=
  SanExtra C K sC ∧
    (∀ R, (sC.base.chains R).length ≤ 5 ∧ ∀ g ∈ sC.base.chains R, g.skipped.length ≤ 2000) ∧
    (∀ e ∈ sC.snaps, SnapWF e.2.2) ∧
    (∀ wc ∈ sC.base.honest, wc.1 = toWire wc.2)

section SnapExtraProofs

theorem modify_mem_inv {α : Type} {P : α → Prop} {cs : List α} {ci : ℕ} {f : α → α}
    (hcs : ∀ x ∈ cs, P x) (hf : ∀ x, P x → P (f x)) :
    ∀ y ∈ cs.modify ci f, P y := by
  induction cs generalizing ci with
  | nil => intro _ hy; simp at hy
  | cons a xs ih =>
    cases ci with
    | zero =>
      intro y hy
      dsimp only [List.modify] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hf _ (hcs _ (List.mem_cons_self ..))
      · exact hcs y (List.mem_cons_of_mem _ hy)
    | succ ci' =>
      intro y hy
      dsimp only [List.modify] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcs _ (List.mem_cons_self ..)
      · exact ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) y hy

private theorem ghostChain_accept_skipped_le (g : GhostChain) (i : ℕ)
    (hg : g.skipped.length ≤ 2000) : (g.accept i).skipped.length ≤ 2000 := by
  unfold GhostChain.accept
  split_ifs
  · exact List.length_take_le 2000 _
  · exact Nat.le_trans List.erase_sublist.length_le hg

private theorem pushChain_chains_wf (cs : List GhostChain) (g : GhostChain)
    (hcs : ∀ x ∈ cs, x.skipped.length ≤ 2000) (hg : g.skipped.length ≤ 2000) :
    (pushChain cs g).length ≤ 5 ∧ ∀ x ∈ pushChain cs g, x.skipped.length ≤ 2000 := by
  refine ⟨by simp [pushChain]; omega, ?_⟩
  intro x hx
  rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hmem | hmem
  · exact hcs x hmem
  · rw [List.mem_singleton.mp hmem]; exact hg

private theorem modify_accept_chains_wf (cs : List GhostChain) (ci i : ℕ)
    (hlen : cs.length ≤ 5) (hcs : ∀ x ∈ cs, x.skipped.length ≤ 2000) :
    (cs.modify ci (·.accept i)).length ≤ 5 ∧
      ∀ x ∈ cs.modify ci (·.accept i), x.skipped.length ≤ 2000 :=
  ⟨by rw [List.length_modify]; exact hlen,
   modify_mem_inv hcs (fun g hg => ghostChain_accept_skipped_le g i hg)⟩

private theorem chains_wf_update {f : Party → List GhostChain} {Q : Party} {cs : List GhostChain}
    (hf : ∀ R, (f R).length ≤ 5 ∧ ∀ g ∈ f R, g.skipped.length ≤ 2000)
    (hcs : cs.length ≤ 5 ∧ ∀ g ∈ cs, g.skipped.length ≤ 2000) :
    ∀ R, (Function.update f Q cs R).length ≤ 5 ∧
      ∀ g ∈ Function.update f Q cs R, g.skipped.length ≤ 2000 := by
  intro R
  by_cases hR : R = Q
  · subst hR; simpa using hcs
  · simpa [Function.update_of_ne hR] using hf R

private theorem onAcceptPure_chains_wf {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ)
    (hs : ∀ R, (s.chains R).length ≤ 5 ∧ ∀ g ∈ s.chains R, g.skipped.length ≤ 2000) :
    ∀ R, ((onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.chains R).length ≤ 5 ∧
      ∀ g ∈ (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.chains R,
        g.skipped.length ≤ 2000 := by
  let cs' : List GhostChain := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => pushChain (s.chains Q) (GhostChain.accept ⟨some Tpk, t, 0, []⟩ i)
  have hcs : cs'.length ≤ 5 ∧ ∀ g ∈ cs', g.skipped.length ≤ 2000 := by
    rcases ci? with _ | ci
    · exact pushChain_chains_wf (s.chains Q) _ (hs Q).2
        (ghostChain_accept_skipped_le ⟨some Tpk, t, 0, []⟩ i (Nat.zero_le _))
    · exact modify_accept_chains_wf (s.chains Q) ci i (hs Q).1 (hs Q).2
  have hu := chains_wf_update (Q := Q) hs hcs
  unfold onAcceptPure
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact hs
    · exact hu
    · exact hs
  · simp only [↓reduceIte]
    rcases s.mir.inTransit Q.other w with _ | _
    · exact hs
    · exact hu

private theorem onAnswerPure_chains_wf {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SimState PQ Pt ℓ)
    (hs : ∀ R, (s.chains R).length ≤ 5 ∧ ∀ g ∈ s.chains R, g.skipped.length ≤ 2000) :
    ∀ R, ((onAnswerPure qep Q w isDel ci? Tpk pq' res s).2.chains R).length ≤ 5 ∧
      ∀ g ∈ (onAnswerPure qep Q w isDel ci? Tpk pq' res s).2.chains R,
        g.skipped.length ≤ 2000 := by
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · exact hs
  · exact hs
  · exact onAcceptPure_chains_wf qep Q w isDel t i ((pm.map (·.2)).getD default) ci? Tpk pq' s hs

private theorem toGhost_snapWF {PQ PQC Pt : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (hQ : (s.chains Q).length ≤ 5 ∧ ∀ g ∈ s.chains Q, g.skipped.length ≤ 2000) :
    SnapWF (toGhost P s Q st) := by
  unfold SnapWF toGhost
  dsimp only
  refine ⟨by rw [List.length_map]; exact hQ.1, ?_⟩
  intro rc hrc
  rw [List.mem_map] at hrc
  obtain ⟨g, hg, rfl⟩ := hrc
  rcases st.vR g.epoch with _ | v
  · exact ⟨Nat.zero_le _, fun _ hm => nomatch hm⟩
  · dsimp only
    refine ⟨Nat.le_trans (List.length_filterMap_le _ _) (hQ.2 g hg), ?_⟩
    intro mk hmk
    rw [List.mem_filterMap] at hmk
    obtain ⟨j, -, hj⟩ := hmk
    rcases hlk : v.skippedKeys.lookup j with _ | k
    · simp [hlk] at hj
    · simp only [hlk, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp [keyToBytes32]

private theorem onAcceptPure_honest_eq {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) :
    (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.honest = s.honest := by
  unfold onAcceptPure
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
  · simp only [↓reduceIte]; rcases s.mir.inTransit Q.other w with _ | _ <;> rfl

@[expose] def ChainSnapWF {PQ Pt : Type} {ℓ : ℕ}
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) : Prop :=
  (∀ R, (sC.base.chains R).length ≤ 5 ∧ ∀ g ∈ sC.base.chains R, g.skipped.length ≤ 2000) ∧
    (∀ e ∈ sC.snaps, SnapWF e.2.2) ∧
    (∀ wc ∈ sC.base.honest, wc.1 = toWire wc.2)

private theorem semSendHook_chainSnapWF {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semSendHook at hx
  by_cases href : (sC₀.base.stopped || sC₀.base.mir.win || !(noBobSendInEpoch0 sC₀.base.mir Q)) = true
  · simp only [href, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl, _⟩; exact hs
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hep : sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;>
      simp only [hep] at hx
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨_, rfl, _⟩; exact hs
    · by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp only [hch, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨_, rfl, _⟩; exact hs
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
        obtain ⟨⟨rq, rc⟩, -, ⟨exOk, exFail⟩, -, hx⟩ := hx
        rcases hpub : mkPub P sC₀.base Q rq
          (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then
            BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩ <;>
          simp only [hpub] at hx
        · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨_, rfl, _⟩; exact hs
        · simp only [mem_support_bind_iff] at hx
          obtain ⟨⟨res, ex₂⟩, -, hx⟩ := hx
          rcases res with _ | c <;>
            simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
          · rcases hx with ⟨_, rfl, _⟩; exact hs
          · rcases hx with ⟨_, rfl, _⟩
            refine ⟨hs.1, hs.2.1, fun wc hwc => ?_⟩
            unfold scPostSendPure at hwc
            rcases List.mem_cons.mp hwc with rfl | hwc
            · rfl
            · exact hs.2.2 wc hwc

private theorem semFwdAnswerHookS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (T : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semFwdAnswerHookS P Dh encPt encT lam T sh qep sC₀ ex₀ Q w isDel ci? Tpk pq' c'),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semFwdAnswerHookS at hx
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
  obtain ⟨⟨res, ex'⟩, -, _, rfl, _⟩ := hx
  refine ⟨onAnswerPure_chains_wf qep Q w isDel ci? Tpk pq' res sC₀.base hs.1, ?_, ?_⟩
  · rcases res with _ | (_ | ⟨t, i, pm⟩) <;> exact hs.2.1
  · rcases res with _ | (_ | ⟨t, i, pm⟩)
    · exact hs.2.2
    · exact hs.2.2
    · dsimp only [onAnswerPure]; rw [onAcceptPure_honest_eq]; exact hs.2.2

private theorem semResyncHookS_chainSnapWF {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (T : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (w : List (BitVec 8)) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (c : SimFig8C Pt) (r : Option (ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semResyncHookS P Dh encPt encT lam T sh qep sC₀ ex₀ Q w ci? Tpk pq' c r),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semResyncHookS at hx
  rcases r with _ | ⟨t, i, _, m'⟩
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl, _⟩; exact hs
  · simp only [mem_support_bind_iff] at hx
    obtain ⟨⟨res, ex'⟩, -, hx⟩ := hx
    rcases res with _ | (_ | ⟨t', i', pm'⟩) <;>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    · rcases hx with ⟨_, rfl, _⟩; exact hs
    · rcases hx with ⟨_, rfl, _⟩; exact hs
    · rcases hx with ⟨_, rfl, _⟩
      exact ⟨onAcceptPure_chains_wf qep Q w true t i m' ci? Tpk pq' sC₀.base hs.1, hs.2.1,
        by dsimp only; rw [onAcceptPure_honest_eq]; exact hs.2.2⟩

private theorem semFwdEvictHookS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (T : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semFwdEvictHookS P Dh encPt encT lam T sh qep sC₀ ex₀ Q w isDel Tpk pq' c'),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semFwdEvictHookS at hx
  split_ifs at hx
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨_, -, _, rfl, _⟩ := hx; exact hs
  · exact semFwdAnswerHookS_chainSnapWF P Dh encPt encT lam T sh qep
      sC₀ ex₀ Q w isDel none Tpk pq' c' hs _ hx

private theorem semFwdHookS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (T K : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support
        (semFwdHookS P Dh encPt encT lam T K sh qep B sC₀ ex₀ Q w isDel ci? Tpk pq' honestC c'),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semFwdHookS at hx
  rcases honestC with _ | c
  · exact semFwdAnswerHookS_chainSnapWF P Dh encPt encT lam T sh qep
      sC₀ ex₀ Q w isDel ci? Tpk pq' c' hs _ hx
  · dsimp only [] at hx
    split_ifs at hx
    · rcases hev : evalCKS P Dh encPt encT lam T K B sC₀ Q w c c' with _ | r <;>
        simp only [hev] at hx
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨_, -, _, rfl, _⟩ := hx; exact hs
      · exact semResyncHookS_chainSnapWF P Dh encPt encT lam T sh qep
          sC₀ ex₀ Q w ci? Tpk pq' c r hs _ hx
    · exact semFwdAnswerHookS_chainSnapWF P Dh encPt encT lam T sh qep
        sC₀ ex₀ Q w isDel ci? Tpk pq' c' hs _ hx

private theorem semRecvHookS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (T K : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semRecvHookS P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w isDel),
      ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semRecvHookS at hx
  by_cases href :
      (sC₀.base.stopped || sC₀.base.mir.win ||
        (isDel && (sC₀.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC₀.base.mir.inTransit Q.other w).isSome ||
          !(sC₀.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)))) = true
  · simp only [href, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl, _⟩; exact hs
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hparse : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩ <;>
      simp only [hparse] at hx
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨_, rfl, _⟩; exact hs
    · rcases hidx : (sC₀.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx] at hx
      · have hsAmb : ChainSnapWF
            ({ sC₀ with base :=
                if inReceiveOnlyEpoch sC₀.base.mir Q ||
                  (Q == Party.A && (sC₀.base.chains Q).any (·.key.isNone))
                then { sC₀.base with amb := sC₀.base.amb + 1 } else sC₀.base } :
              LibsignalToModularSchemeSimState PQ Pt ℓ) := by
          refine ⟨fun R => ?_, hs.2.1, ?_⟩
          · split_ifs <;> exact hs.1 R
          · dsimp only; split_ifs <;> exact hs.2.2
        by_cases hc1 :
            ((((sC₀.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true &&
             (((sC₀.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true
        · simp only [hc1, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨_, rfl, _⟩; exact hs
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases hz : (T? == some 0) = true
          · simp only [hz, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
            rcases hx with ⟨_, rfl, _⟩; exact hs
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases hc2 :
                (inReceiveOnlyEpoch sC₀.base.mir Q || decide (25000 < i - 1) ||
                  decide (2 ^ 32 ≤ i)) = true
            · simp only [hc2, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨_, rfl, _⟩; exact hsAmb
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hx
              rcases hT : T? with _ | T₀ <;>
                simp only [hT] at hx
              · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
                rcases hx with ⟨_, rfl, _⟩; exact hsAmb
              · by_cases hev_b :
                    ((((sC₀.base.honest.find? fun wc =>
                        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                      fun c => decide (c.1.1 ≠ sC₀.base.mir.epoch Q + 1)) == some true) = true
                · simp only [hev_b, ↓reduceIte] at hx
                  exact semFwdEvictHookS_chainSnapWF P Dh encPt encT lam T sh qep
                    _ ex₀ Q w isDel pk pq' _ hsAmb _ hx
                · simp only [hev_b, Bool.false_eq_true, ↓reduceIte] at hx
                  exact semFwdHookS_chainSnapWF P Dh encPt encT lam T K sh qep B
                    _ ex₀ Q w isDel none pk pq' _ _ hsAmb _ hx
      · by_cases hrej : ((sC₀.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
        · simp only [hrej, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨_, rfl, _⟩; exact hs
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hx
          exact semFwdHookS_chainSnapWF P Dh encPt encT lam T K sh qep B
            sC₀ ex₀ Q w isDel (some ci) pk pq' _ _ hs _ hx

private theorem semCorrHookTGB_chainSnapWF {PQ PQC Pt : Type} {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (sh : SemHook PQC Pt ℓ T' Ex) (B_skip : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex) (Q : Party)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semCorrHookTGB P Dh encT sh B_skip sC₀ ex₀ Q), ChainSnapWF x.2.1 := by
  rintro ⟨_, sC₁, ex₁⟩ hx
  unfold semCorrHookTGB at hx
  by_cases href :
      (sC₀.base.stopped || sC₀.base.mir.win || !(sC₀.base.mir.corrAllowed Q) ||
       inReceiveOnlyEpoch sC₀.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC₀.base.mir Q)) = true
  · simp only [href, ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl, _⟩; exact hs
  · simp only [href, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
    obtain ⟨⟨res, ex'⟩, -, hx⟩ := hx
    rcases res with _ | fig8st <;>
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    · rcases hx with ⟨_, rfl, _⟩; exact hs
    · rcases hx with ⟨_, rfl, _⟩
      set chains' : Party → List GhostChain :=
        if Q == Party.B && sC₀.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC₀.base.chains Party.A
              ((sC₀.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC₀.base.chains
        else sC₀.base.chains
      have hch' : ∀ R, (chains' R).length ≤ 5 ∧ ∀ g ∈ chains' R, g.skipped.length ≤ 2000 := by
        dsimp only [chains']
        split_ifs
        · rcases fig8st.γ with _ | x
          · exact hs.1
          · refine chains_wf_update hs.1 ⟨by simpa using (hs.1 .A).1, ?_⟩
            intro g' hg'
            rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
            split_ifs <;> exact (hs.1 .A).2 g hg
        · exact hs.1
      refine ⟨hch', ?_, hs.2.2⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact toGhost_snapWF P { sC₀.base with chains := chains' } Q
          (fig8StTruncSkB B_skip fig8st) (hch' Q)
      · exact hs.2.1 e he'

theorem semHandleHookDedupS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (T K B_skip : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semHandleHookDedupS P Dh encPt encT decT lam T K B_skip sh qep B t sC₀ ex₀),
      ChainSnapWF x.2.1 := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_chainSnapWF P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ none r hs
  · exact semSendHook_chainSnapWF P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ (some m₁) r hs
  · rintro ⟨_, sC₁, ex₁⟩ hx
    unfold semHandleHookDedupS at hx
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨rr, sC', ex'⟩, hrec, ex₂, -, _, rfl, rfl⟩ := hx
    exact semRecvHookS_chainSnapWF P Dh encPt encT decT lam T K sh qep B
      sC₀ ex₀ Q w true hs (rr, sC₁, ex') hrec
  · exact semRecvHookS_chainSnapWF P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w false hs
  · exact semCorrHookTGB_chainSnapWF P Dh encT sh B_skip sC₀ ex₀ Q hs

theorem sanSnapExtra_init {ℓ : ℕ} {Pt : Type} (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (k : BitVec 256) :
    SanSnapExtra (ℓ := ℓ) (Pt := Pt) C K
      (initSimC ((paramsV1 C K idA idB).spqr.init .a2b k)
        ((paramsV1 C K idA idB).spqr.init .b2a k)) := by
  refine ⟨sanExtra_init C K idA idB k, ?_, ?_, ?_⟩
  · intro R
    cases R <;> simp [initSimC, initSim]
  · intro e he
    simp [initSimC] at he
  · intro wc hwc
    simp [initSimC, initSim] at hwc

/-- `SanSnapExtra` is preserved by every `simFig8OracleSan (paramsV1 C K idA idB)` game step. -/
theorem sanSnapExtra_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ) :
    ∀ t (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ), SanSnapExtra C K sC →
      ∀ x ∈ support ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam
          qep B T Kc Bsk (.inr t)).run sC), SanSnapExtra C K x.2 := by
  intro t sC ⟨hEx, hCS⟩ x hx
  refine ⟨sanExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk t sC hEx x hx, ?_⟩
  dsimp only [simFig8OracleSan, StateT.run, StateT.mk] at hx
  rw [support_map, Set.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact semHandleHookDedupS_chainSnapWF (paramsV1 C K idA idB) Dh encPt encT decT lam
    T Kc Bsk (fig8IdSemHook (PQC := BitVec 512) none) qep B t sC () hCS y hy

end SnapExtraProofs

/-! ## Real-game coupling infrastructure -/

section GameCouplingInfra

abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)

/-- Query implementation of `CryptoGames.SM.run fig 3 (qep + 1) cfg`. -/
@[expose] def fig8GameImpl {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)) (StateT (Fig8G Pt ℓ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8G Pt ℓ) ProbComp) +
    CryptoGames.SM.oracleImpl fig 3 (qep + 1) cfg

theorem simulateQ_fig8GameImpl_liftProb {Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (p : ProbComp α) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg) (liftM p : Fig8Comp Pt ℓ α)).run gs =
      (p >>= fun a => pure (a, gs)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (fig8GameImpl fig qep cfg)
      (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl t) >>=
          fun u => liftM (mx u))).run gs =
      ((query t >>= mx) >>= fun a => pure (a, gs))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    have hinl : (simulateQ (fig8GameImpl fig qep cfg)
        (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl t))).run gs =
        (query t >>= fun u => pure (u, gs)) := by
      simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rfl
    rw [hinl]
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

theorem simulateQ_fig8GameImpl_inl {PQ Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (n : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      ((StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
        StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC)).run gs =
      (query (spec := unifSpec) n >>= fun u => pure ((u, sC), gs)) := by
  have h : (StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
      StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC =
      (liftM ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, sC)) :
        Fig8Comp Pt ℓ _) := by
    change (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n) >>=
        fun u => pure (u, sC)) = _
    rw [liftM_bind]
    exact bind_congr fun _ => rfl
  rw [h, simulateQ_fig8GameImpl_liftProb, bind_assoc]
  exact bind_congr fun _ => by simp

theorem simulateQ_fig8GameImpl_transmitQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.transmitQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q msg rc)).run gs =
      (CryptoGames.SM.transmitImpl fig 3 (qep + 1) (Q, msg, rc)).run gs := by
  simp only [CryptoGames.SM.transmitQuery, query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  rfl

theorem simulateQ_fig8GameImpl_challQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.challQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q m₀ m₁ rc)).run gs =
      (CryptoGames.SM.challImpl fig 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs := by
  simp only [CryptoGames.SM.challQuery, query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  rfl

theorem simulateQ_fig8GameImpl_deliverQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.deliverQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c)).run gs =
      (CryptoGames.SM.deliverImpl fig cfg (Q, c)).run gs := by
  simp only [CryptoGames.SM.deliverQuery, query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  rfl

theorem simulateQ_fig8GameImpl_injectQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.injectQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c)).run gs =
      (CryptoGames.SM.injectImpl fig 3 (qep + 1) cfg (Q, c)).run gs := by
  simp only [CryptoGames.SM.injectQuery, query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  rfl

theorem simulateQ_fig8GameImpl_corrQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (Q : Party) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.corrQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q)).run gs =
      (CryptoGames.SM.corrImpl Q).run gs := by
  simp only [CryptoGames.SM.corrQuery, query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  rfl

theorem simulateQ_runner_eq_of_inv {ι₁ ι₂ : Type} {G : OracleSpec ι₁} {T : OracleSpec ι₂}
    {St GSt : Type}
    (impl : QueryImpl T (StateT GSt ProbComp))
    (O₁ O₂ : QueryImpl (unifSpec + G) (StateT St (OracleComp T)))
    (hinl₁ : ∀ n st gs,
      (simulateQ impl ((O₁ (.inl n)).run st)).run gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, st), gs)))
    (hinl₂ : ∀ n st gs,
      (simulateQ impl ((O₂ (.inl n)).run st)).run gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, st), gs)))
    (Inv : ℕ → St → GSt → Prop)
    (hstepEq : ∀ m t st gs, Inv (m + 1) st gs →
      (simulateQ impl ((O₁ (.inr t)).run st)).run gs =
        (simulateQ impl ((O₂ (.inr t)).run st)).run gs)
    (hstepInv : ∀ m t st gs, Inv (m + 1) st gs →
      ∀ x ∈ support ((simulateQ impl ((O₂ (.inr t)).run st)).run gs), Inv m x.1.2 x.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) (m : ℕ)
    (hq : oa.IsQueryBoundP (isGameQuery (G := G)) m)
    (st : St) (gs : GSt) (hInv : Inv m st gs) :
    (simulateQ impl ((simulateQ O₁ oa).run st)).run gs =
      (simulateQ impl ((simulateQ O₂ oa).run st)).run gs := by
  induction oa using OracleComp.inductionOn generalizing m st gs with
  | pure a => rfl
  | query_bind q mx ih =>
    have hq' := (isQueryBoundP_query_bind_iff _ q mx m).mp hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | t
    · rw [hinl₁ n st gs, hinl₂ n st gs]; simp only [bind_assoc, pure_bind]
      exact bind_congr fun u => ih u m (by simpa [isGameQuery] using hq'.2 u) st gs hInv
    · have hm_pos : 0 < m := by simpa [isGameQuery] using hq'.1
      rcases m with _ | m'
      · omega
      rw [hstepEq m' t st gs hInv]
      exact bind_congr_of_forall_mem_support _ fun x hx =>
        ih x.1.1 m' (by simpa [isGameQuery] using hq'.2 x.1.1) x.1.2 x.2 (hstepInv m' t st gs hInv x hx)

abbrev SimImpl (PQ PQC Pt : Type) (ℓ : ℕ) :=
  QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
    (StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ))

@[expose] def simFig8ClampOf {PQ PQC Pt : Type} {ℓ : ℕ} (P : Params PQ PQC) (O : SimImpl PQ PQC Pt ℓ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    CryptoGames.SM.Adversary (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt) :=
  show Fig8Comp Pt ℓ Bool from do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))
    let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    (simulateQ O A).run' sC₀

theorem simFig8ClampTG_eq_clampOf {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    simFig8ClampTG P ℓ Dh encPt encT decT lam qep B B_skip? A =
      simFig8ClampOf P (simFig8OracleTG P Dh encPt encT decT lam qep B B_skip?) A := rfl

theorem simFig8ClampSan_eq_clampOf {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A =
      simFig8ClampOf P (simFig8OracleSan P Dh encPt encT decT lam qep B T Kc Bsk) A := rfl

theorem simFig8ClampTGDedup_eq_clampTG {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    simFig8ClampOf P (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?) A =
      simFig8ClampTG P ℓ Dh encPt encT decT lam qep B B_skip? A := by
  unfold simFig8ClampOf simFig8ClampTG
  refine bind_congr fun pqrKey => ?_
  exact run'_simulateQ_simFig8OracleTGDedup_eq P Dh encPt encT decT lam qep B B_skip? A _

private theorem simulateQ_fig8GameImpl_eq_of_inv {PQ PQC Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (O₁ O₂ : SimImpl PQ PQC Pt ℓ)
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (.inl n)))
    (Inv : ℕ → LibsignalToModularSchemeSimState PQ Pt ℓ → Fig8G Pt ℓ → Prop)
    (hstepEq : ∀ (m : ℕ) (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ), Inv (m + 1) sC gs →
      (simulateQ (fig8GameImpl fig qep cfg) ((O₁ (.inr t)).run sC)).run gs =
        (simulateQ (fig8GameImpl fig qep cfg) ((O₂ (.inr t)).run sC)).run gs)
    (hstepInv : ∀ (m : ℕ) (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ), Inv (m + 1) sC gs →
      ∀ x ∈ support ((simulateQ (fig8GameImpl fig qep cfg) ((O₂ (.inr t)).run sC)).run gs),
        Inv m x.1.2 x.2)
    {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) (hInv : Inv m sC gs) :
    (simulateQ (fig8GameImpl fig qep cfg) ((simulateQ O₁ oa).run sC)).run gs =
      (simulateQ (fig8GameImpl fig qep cfg) ((simulateQ O₂ oa).run sC)).run gs :=
  simulateQ_runner_eq_of_inv (fig8GameImpl fig qep cfg) O₁ O₂
    (fun n s gs => by rw [hinl₁ n, simulateQ_fig8GameImpl_inl])
    (fun n s gs => by rw [hinl₂ n, simulateQ_fig8GameImpl_inl])
    Inv hstepEq hstepInv oa m hq sC gs hInv

theorem sm_run_simFig8ClampOf_eq_of_inv {PQ PQC Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    (O₁ O₂ : SimImpl PQ PQC Pt ℓ)
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (.inl n)))
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (Inv : ℕ → LibsignalToModularSchemeSimState PQ Pt ℓ → Fig8G Pt ℓ → Prop)
    (hinit : ∀ (k : BitVec 256 × BitVec 256) (pqrKey : BitVec 256),
      Inv q (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
        (CryptoGames.SM.initState fig k b))
    (hstepEq : ∀ (m : ℕ) (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ), Inv (m + 1) sC gs →
      (simulateQ (fig8GameImpl fig qep cfg) ((O₁ (.inr t)).run sC)).run gs =
        (simulateQ (fig8GameImpl fig qep cfg) ((O₂ (.inr t)).run sC)).run gs)
    (hstepInv : ∀ (m : ℕ) (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
      (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ), Inv (m + 1) sC gs →
      ∀ x ∈ support ((simulateQ (fig8GameImpl fig qep cfg) ((O₂ (.inr t)).run sC)).run gs),
        Inv m x.1.2 x.2) :
    CryptoGames.SM.run fig 3 (qep + 1) cfg b (simFig8ClampOf P O₁ A) =
      CryptoGames.SM.run fig 3 (qep + 1) cfg b (simFig8ClampOf P O₂ A) := by
  have hq' := (makesAtMostQueries_iff_isGameQuery A q).mp hq
  unfold CryptoGames.SM.run simFig8ClampOf
  refine bind_congr fun k => ?_
  change (simulateQ (fig8GameImpl fig qep cfg) _).run (CryptoGames.SM.initState fig k b) =
    (simulateQ (fig8GameImpl fig qep cfg) _).run (CryptoGames.SM.initState fig k b)
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc,
    pure_bind, StateT.run'_eq, simulateQ_map, StateT.run_map]
  refine bind_congr fun pqrKey => congrArg (Functor.map (Prod.map Prod.fst id)) ?_
  exact simulateQ_fig8GameImpl_eq_of_inv fig qep cfg O₁ O₂ hinl₁ hinl₂ Inv hstepEq hstepInv
    A q hq' _ _ (hinit k pqrKey)

end GameCouplingInfra

/-! ## Party, `Kept`, and sanitizer identities -/

section PartyAndKeptInv

@[expose] def Fig8CkaInv {Pt : Type} (st : Fig8St Pt) : Prop :=
  if st.id.sendsIn (st.tcur + 1) then ∃ h, st.γ = .pub h else ∃ x, st.γ = .exp x

@[expose] def SkippedLenLe (B0 : ℕ) (v : RatchetReceiverState (BitVec 256) (BitVec 256)) : Prop :=
  v.skippedKeys.length ≤ B0

theorem SkippedLenLe.mono {B0 B0' : ℕ} {v : RatchetReceiverState (BitVec 256) (BitVec 256)}
    (hle : B0 ≤ B0') (hv : SkippedLenLe B0 v) : SkippedLenLe B0' v :=
  Nat.le_trans hv hle

@[expose] def Fig8PartyInv {Pt : Type} (B0 : ℕ) (st : Fig8St Pt) : Prop :=
  Fig8CkaInv st ∧ ∀ t v, st.vR t = some v → SkippedLenLe B0 v

theorem Fig8PartyInv.mono {Pt : Type} {B0 B0' : ℕ} {st : Fig8St Pt}
    (hle : B0 ≤ B0') (hst : Fig8PartyInv B0 st) : Fig8PartyInv B0' st :=
  ⟨hst.1, fun t v hv => (hst.2 t v hv).mono hle⟩

@[expose] def KeptInv {Pt : Type} (B0 : ℕ) (k : Kept Pt) : Prop :=
  (∀ st, k.full = some st → Fig8PartyInv B0 st) ∧
  (∀ t v, k.rs t = some v → SkippedLenLe B0 v)

theorem KeptInv.mono {Pt : Type} {B0 B0' : ℕ} {k : Kept Pt}
    (hle : B0 ≤ B0') (hk : KeptInv B0 k) : KeptInv B0' k :=
  ⟨fun st hst => (hk.1 st hst).mono hle, fun t v hv => (hk.2 t v hv).mono hle⟩


end PartyAndKeptInv

open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
  (keptInv_unknown keptInv_ofSt keptInv_send keptInv_recv kept_recv_figS_eq
   predictReceive_fig8Clamp_figS_eq lFS_receive_idx_eq lFig8_receive_vS_and_idx
   GameSanInv gameSanInv_init gameSanInv_transmitImpl gameSanInv_challImpl
   gameSanInv_deliverImpl gameSanInv_injectImpl gameSanInv_corrImpl)

/-! ## Pointwise hook equalities -/

section PointwiseHooks

theorem chainSeedAtB_eq_of_le (K : ℕ) (F : ShaCompress) (ck : ChainKey) (counter : BitVec 32)
    (hK : counter.toNat ≤ K) :
    chainSeedAtB K F ck counter = chainSeedAt F ck counter := by
  unfold chainSeedAtB
  have hnot : ¬ K < counter.toNat - ck.index.toNat := by omega
  simp [hnot]

theorem snapshotMessageKeySeedB_eq_of_tryFrom {PQ PQC : Type} (K : ℕ) (P : Params PQ PQC)
    (snaps : List (Party × ℕ × GhostState PQ)) (Q : Party) (t : ℕ) (w : Bytes)
    {msg : SignalMessage} (htry : SignalMessage.tryFrom P.codec w = .ok msg)
    (hK : msg.counter.toNat ≤ K) :
    snapshotMessageKeySeedB K P snaps Q t w = snapshotMessageKeySeed P snaps Q t w := by
  have hcs : ∀ ck, chainSeedAtB K P.C.F ck msg.counter = chainSeedAt P.C.F ck msg.counter :=
    fun ck => chainSeedAtB_eq_of_le K P.C.F ck msg.counter hK
  have horElse : ∀ {α : Type} {a₁ a₂ b₁ b₂ : Option α},
      a₁ = a₂ → b₁ = b₂ → (a₁ <|> b₁) = (a₂ <|> b₂) := by
    intro _ _ _ _ _ ha hb; rw [ha, hb]
  have hite : ∀ {α : Type} {p : Prop} (i₁ i₂ : Decidable p) {a₁ a₂ b₁ b₂ : α},
      a₁ = a₂ → b₁ = b₂ → @ite α p i₁ a₁ b₁ = @ite α p i₂ a₂ b₂ := by
    intro _ _ i₁ i₂ _ _ _ _ ha hb; cases Subsingleton.elim i₁ i₂; rw [ha, hb]
  unfold snapshotMessageKeySeedB snapshotMessageKeySeed
  rw [htry]
  dsimp only
  simp only [hcs]
  refine horElse ?_ (horElse ?_ (horElse ?_ ?_))
  · exact congrArg (snaps.findSome? ·) (funext fun _ => hite _ _ rfl rfl)
  · exact congrArg (snaps.findSome? ·) (funext fun e =>
      hite _ _ (congrArg (e.2.2.session.senderChain.bind ·)
        (funext fun _ => hite _ _ rfl rfl)) rfl)
  · exact congrArg (snaps.findSome? ·) (funext fun _ => hite _ _ rfl rfl)
  · exact congrArg₂ Option.bind
      (congrArg (snaps.findSome? ·) (funext fun e_cur =>
        hite _ _ (congrArg (e_cur.2.2.session.senderChain.bind ·)
          (funext fun _ => hite _ _ rfl rfl)) rfl))
      (funext fun _ => congrArg (snaps.findSome? ·)
        (funext fun _ => hite _ _ rfl rfl))

theorem simParseRecvC_tryFrom_and_idx {PQ PQC Pt : Type} (P : Params PQ PQC)
    (decT : PublicKey → Option Pt) (Q : Party) (pq pq' : PQ) (w : Bytes)
    (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) pq w = some (pq', (i, (pk, (T?, lct))))) :
    ∃ msg : SignalMessage,
      SignalMessage.tryFrom P.codec w = .ok msg ∧
        i = msg.counter.toNat + 1 ∧ lct.1 = i ∧ i ≤ 2 ^ 32 := by
  unfold simParseRecvC at hp
  by_cases hlen : w.length < 9
  · simp [hlen] at hp
  · simp only [hlen, ↓reduceIte] at hp
    rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
    · simp [hparse] at hp
    · simp only [hparse] at hp
      split_ifs at hp
      rcases hspqr : P.spqr.recv pq h.pqRatchet with _ | ⟨pq₁, salt⟩
      · simp [hspqr] at hp
      · simp only [hspqr, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, hi, _, _, hlct⟩
        have hlt : h.counter.toNat < 2 ^ 32 := h.counter.isLt
        have hmin : min (h.counter.toNat + 1) (2 ^ 32) = h.counter.toNat + 1 := by omega
        refine ⟨_, tryFrom_of_parse P.codec w h body hlen hparse, ?_, ?_, ?_⟩
        · dsimp only
          omega
        · rw [← hlct, ← hi, hmin]
        · omega

theorem evalCKS_eq_evalCKClamp {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B0 T K B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes)
    (c c' : SimFig8C Pt) {msg : SignalMessage}
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q))
    (htry : SignalMessage.tryFrom P.codec w = .ok msg) (hK : msg.counter.toNat ≤ K) :
    evalCKS P Dh encPt encT lam T K B sC Q w c c' =
      evalCKClamp P Dh encPt encT lam B sC Q w c c' := by
  unfold evalCKS evalCKClamp
  rw [predictReceive_fig8Clamp_figS_eq P Dh encPt encT lam hT hk c c',
    snapshotMessageKeySeedB_eq_of_tryFrom K P sC.snaps Q c.1.1 w htry hK]

theorem semFwdAnswerHookS_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B0 T : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q)) :
    semFwdAnswerHookS P Dh encPt encT lam T sh qep sC ex Q w isDel ci? Tpk pq' c' =
      semFwdAnswerHook P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c' := by
  unfold semFwdAnswerHookS semFwdAnswerHook
  refine bind_congr fun ⟨res, _⟩ => ?_
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · rfl
  · rfl
  · simp only [kept_recv_figS_eq P Dh encPt encT lam hT c' hk]

theorem semResyncHookS_eq {PQ PQC Pt : Type} [Zero Pt] {ℓ B0 T : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c : SimFig8C Pt)
    (r : Option (ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q)) :
    semResyncHookS P Dh encPt encT lam T sh qep sC ex Q w ci? Tpk pq' c r =
      semResyncHook P Dh encPt encT lam sh qep sC ex Q w ci? Tpk pq' c r := by
  unfold semResyncHookS semResyncHook
  rcases r with _ | ⟨t, i, _, m'⟩
  · rfl
  · refine bind_congr fun ⟨res, _⟩ => ?_
    rcases res with _ | (_ | ⟨t', i', pm'⟩)
    · rfl
    · rfl
    · simp only [kept_recv_figS_eq P Dh encPt encT lam hT c hk]

theorem semFwdEvictHookS_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B0 T : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q)) :
    semFwdEvictHookS P Dh encPt encT lam T sh qep sC ex Q w isDel Tpk pq' c' =
      semFwdEvictHook P Dh encPt encT lam sh qep sC ex Q w isDel Tpk pq' c' := by
  unfold semFwdEvictHookS semFwdEvictHook
  split_ifs
  · rfl
  · exact semFwdAnswerHookS_eq P Dh encPt encT lam sh qep sC ex Q w isDel none Tpk pq' c' hT hk

theorem semFwdHookS_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B0 T K B : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    {msg : SignalMessage}
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q))
    (htry : SignalMessage.tryFrom P.codec w = .ok msg) (hK : msg.counter.toNat ≤ K) :
    semFwdHookS P Dh encPt encT lam T K sh qep B sC ex Q w isDel ci? Tpk pq' honestC c' =
      semFwdHook P Dh encPt encT lam sh qep B sC ex Q w isDel ci? Tpk pq' honestC c' := by
  unfold semFwdHookS semFwdHook
  rcases honestC with _ | c
  · exact semFwdAnswerHookS_eq P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c' hT hk
  · dsimp only
    split_ifs
    · rw [evalCKS_eq_evalCKClamp P Dh encPt encT lam sC Q w c c' hT hk htry hK]
      rcases evalCKClamp P Dh encPt encT lam B sC Q w c c' with _ | r
      · rfl
      · exact semResyncHookS_eq P Dh encPt encT lam sh qep sC ex Q w ci? Tpk pq' c r hT hk
    · exact semFwdAnswerHookS_eq P Dh encPt encT lam sh qep sC ex Q w isDel ci? Tpk pq' c' hT hk

theorem getD_mem_of_findIdx?_eq_some {α : Type} {p : α → Bool} {cs : List α}
    {ci : ℕ} (d : α) (h : cs.findIdx? p = some ci) : cs.getD ci d ∈ cs := by
  induction cs generalizing ci with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.findIdx?_cons] at h
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [List.getD]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simp only [List.getD, List.getElem?_cons_succ]
      exact List.mem_cons_of_mem a (ih hj)

theorem rejects_false_le {g : GhostChain} {i : ℕ} (h : g.rejects i = false) :
    i ≤ g.last + 25001 ∧ i - 1 ≤ g.last + 25000 := by
  unfold GhostChain.rejects at h
  by_cases hle : i ≤ g.last
  · omega
  · simp only [hle, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    omega

theorem semRecvHookS_eq_semRecvHook {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ B0 T K B : ℕ} {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (hT : B0 ≤ T) (hk : KeptInv B0 (sC.kept Q))
    (hK0 : 25000 ≤ K) (hchains : ∀ g ∈ sC.base.chains Q, g.last + 25000 ≤ K) :
    semRecvHookS P Dh encPt encT decT lam T K sh qep B sC ex Q w isDel =
      semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel := by
  unfold semRecvHookS semRecvHook
  by_cases href :
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome ||
          !(sC.base.mir.safeInj 3) ||
          !(CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible P.codec decT encT w)))) = true
  · simp only [href, ↓reduceIte]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩
    · rfl
    · obtain ⟨msg, htry, hi, _, _⟩ :=
        simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk T? lct hp
      dsimp only
      rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx]
      · by_cases hc1 :
            ((((sC.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true &&
             (((sC.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true
        · simp only [hc1, ↓reduceIte]
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hz : (T? == some 0) = true
          · simp only [hz, ↓reduceIte]
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 :
                (CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
                  decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
            · simp only [hc2, ↓reduceIte]
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              have hnot : ¬ 25000 < i - 1 := fun hlt => hc2 (by simp [hlt])
              have hcnt : msg.counter.toNat ≤ K := by omega
              rcases T? with _ | T₀
              · rfl
              · dsimp only
                by_cases hev_b :
                    ((((sC.base.honest.find? fun wc =>
                        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                      fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true
                · simp only [hev_b, ↓reduceIte]
                  exact semFwdEvictHookS_eq P Dh encPt encT lam sh qep _ ex Q w isDel pk pq' _ hT hk
                · simp only [hev_b, Bool.false_eq_true, ↓reduceIte]
                  exact semFwdHookS_eq P Dh encPt encT lam sh qep _ ex Q w isDel none pk pq' _ _
                    hT hk htry hcnt
      · by_cases hrej :
            ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
        · simp only [hrej, ↓reduceIte]
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
          have hrej0 :
              ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = false :=
            Bool.eq_false_iff.mpr hrej
          have hgmem := getD_mem_of_findIdx?_eq_some ⟨none, 0, 0, []⟩ hidx
          have hgl := hchains _ hgmem
          have hle := (rejects_false_le hrej0).2
          have hcnt : msg.counter.toNat ≤ K := by omega
          exact semFwdHookS_eq P Dh encPt encT lam sh qep sC ex Q w isDel (some ci) pk pq' _ _
            hT hk htry hcnt

theorem semHandleHookDedupS_inl_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ B0 T K B_skip B : ℕ} {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (t₀ : (((Party × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Plain ℓ × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (hT : B0 ≤ T) (hk : ∀ R, KeptInv B0 (sC.kept R))
    (hK0 : 25000 ≤ K) (hchains : ∀ R, ∀ g ∈ sC.base.chains R, g.last + 25000 ≤ K) :
    semHandleHookDedupS P Dh encPt encT decT lam T K B_skip sh qep B (.inl t₀) sC ex =
      semHandleHookDedup P Dh encPt encT decT lam sh qep B (.inl t₀) sC ex := by
  rcases t₀ with (((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩)
  · rfl
  · rfl
  · dsimp only [semHandleHookDedupS, semHandleHookDedup]
    rw [semRecvHookS_eq_semRecvHook P Dh encPt encT decT lam sh qep sC ex Q w true
      hT (hk Q) hK0 (hchains Q)]
  · dsimp only [semHandleHookDedupS, semHandleHookDedup]
    exact semRecvHookS_eq_semRecvHook P Dh encPt encT decT lam sh qep sC ex Q w false
      hT (hk Q) hK0 (hchains Q)

theorem semCorrHookTGB_idHook_eq_semCorrHookTGDedup {PQ PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (Bsk : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    Prod.map id Prod.fst <$>
        semCorrHookTGB P Dh encT (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) Bsk sC () Q =
      semCorrHookTGDedup P Dh encT (some Bsk) sC Q := by
  unfold semCorrHookTGB semCorrHookTGDedup
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
       CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
       !CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
  · simp [href, Prod.map]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    dsimp only [fig8IdSemHook]
    rw [map_bind, bind_assoc]
    refine bind_congr fun res => ?_
    rw [pure_bind]
    rcases res with _ | fig8st
    · simp [Prod.map]
    · dsimp only [Option.map, SimFig8LoopAndCost.fig8StTruncSkOpt]
      rw [map_pure]
      rfl

end PointwiseHooks

/-! ## Joint coupling invariant -/

section JointCoupling

theorem find?_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a ys ih =>
    rw [List.find?_cons] at h
    cases hp : p a <;> simp only [hp] at h
    · exact List.mem_cons_of_mem a (ih h)
    · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self ..

theorem evalCKClamp_index_le {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes)
    (c c' : SimFig8C Pt) {t_r i_r : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hev : evalCKClamp P Dh encPt encT lam B sC Q w c c' = some (some (t_r, i_r, pm))) :
    i_r ≤ c'.2.1 := by
  unfold evalCKClamp at hev
  dsimp only at hev
  rcases hpr : predictReceive
      (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
      (fs := fsClampSim B (lFS P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000)) sC Q c c' with _ | r₀
  · rw [hpr] at hev
    change (snapshotMessageKeySeed P sC.snaps Q c.1.1 w).map
      (simKDecryptFig8 P ℓ B (partyEnc Q) w c') = some (some (t_r, i_r, pm)) at hev
    rw [Option.map_eq_some_iff] at hev
    obtain ⟨seed, -, hkdec⟩ := hev
    unfold simKDecryptFig8 at hkdec
    dsimp only at hkdec
    split at hkdec
    · simp only [Option.some.injEq, Prod.mk.injEq] at hkdec
      rcases hkdec with ⟨_, rfl, _⟩
      exact Nat.min_le_left _ _
    · cases hkdec
  · rw [hpr] at hev
    change some r₀ = some (some (t_r, i_r, pm)) at hev
    injection hev with hr₀
    subst hr₀
    unfold predictReceive at hpr
    rcases hke : Kept.eval
        (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
        (fs := fsClampSim B (lFS P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000)) c' (sC.kept Q) with _ | r₁
    · rw [hke] at hpr
      unfold sentEval at hpr
      rw [Option.map_eq_some_iff] at hpr
      obtain ⟨e, -, hfs⟩ := hpr
      rw [Option.map_eq_some_iff] at hfs
      obtain ⟨⟨v', i₁, pm₁⟩, hrec, hEq⟩ := hfs
      dsimp only [fsClampSim] at hrec
      rw [Option.map_eq_some_iff] at hrec
      obtain ⟨⟨v₀, i₀, pm₀⟩, hfs₀, hEq₀⟩ := hrec
      have hi₀ := lFS_receive_idx_eq hfs₀
      simp only [Prod.mk.injEq] at hEq₀ hEq
      rcases hEq₀ with ⟨_, hi₁, _⟩
      rcases hEq with ⟨_, hir, _⟩
      omega
    · rw [hke] at hpr
      injection hpr with hr₁
      subst hr₁
      unfold Kept.eval at hke
      rcases hfull : (sC.kept Q).full with _ | st <;> rw [hfull] at hke
      · dsimp only at hke
        rw [Option.map_eq_some_iff] at hke
        obtain ⟨v, -, hfs⟩ := hke
        rw [Option.map_eq_some_iff] at hfs
        obtain ⟨⟨v', i₁, pm₁⟩, hrec, hEq⟩ := hfs
        dsimp only [fsClampSim] at hrec
        rw [Option.map_eq_some_iff] at hrec
        obtain ⟨⟨v₀, i₀, pm₀⟩, hfs₀, hEq₀⟩ := hrec
        have hi₀ := lFS_receive_idx_eq hfs₀
        simp only [Prod.mk.injEq] at hEq₀ hEq
        rcases hEq₀ with ⟨_, hi₁, _⟩
        rcases hEq with ⟨_, hir, _⟩
        omega
      · dsimp only at hke
        simp only [Option.some.injEq, Option.map_eq_some_iff] at hke
        obtain ⟨⟨st', t₁, i₁, pm₁⟩, hrec, hEq⟩ := hke
        dsimp only [fig8Clamp] at hrec
        rw [Option.map_eq_some_iff] at hrec
        obtain ⟨⟨st₀, t₀, i₀, pm₀⟩, hfig₀, hEq₀⟩ := hrec
        have hi₀ := (lFig8_receive_vS_and_idx hfig₀).2
        simp only [Prod.mk.injEq] at hEq₀ hEq
        rcases hEq₀ with ⟨_, _, hi₁, _⟩
        rcases hEq with ⟨_, hir, _⟩
        omega

structure SanInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) : Prop where
  hgame : GameSanInv q m gs
  hkept : ∀ R : Party, KeptInv (25000 * (q - m)) (sC.kept R)
  hchains : ∀ R : Party, ∀ g ∈ sC.base.chains R, g.last ≤ 25001 * (q - m)
  hhonest : ∀ wc ∈ sC.base.honest, wc.2.2.1 ≤ q - m

theorem SanInv.mono {PQ Pt : Type} {ℓ q m₁ m₂ : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (hle : m₁ ≤ m₂) (h : SanInv q m₂ sC gs) : SanInv q m₁ sC gs where
  hgame := h.hgame.mono hle
  hkept R := (h.hkept R).mono (Nat.mul_le_mul_left 25000 (by omega))
  hchains R g hg := Nat.le_trans (h.hchains R g hg) (Nat.mul_le_mul_left 25001 (by omega))
  hhonest wc hwc := Nat.le_trans (h.hhonest wc hwc) (by omega)

theorem sanInv_init {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (q : ℕ)
    (k : BitVec 256 × BitVec 256) (pqrKey : BitVec 256) (b : Bool) :
    SanInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) q q
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      (CryptoGames.SM.initState
        (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k b) where
  hgame := gameSanInv_init Dh encPt P.C P.codec encT
    (fun R => if R == Party.A then P.idA else P.idB) lam q k b
  hkept R := by simp only [Nat.sub_self, Nat.mul_zero, initSimC]; exact keptInv_unknown 0
  hchains R g hg := by cases R <;> simp [initSimC, initSim] at hg ⊢; subst hg; rfl
  hhonest _ hwc := nomatch hwc

theorem ghostChain_accept_last_le {g : GhostChain} {i M : ℕ}
    (hg : g.last ≤ M) (hi : i ≤ M) : (g.accept i).last ≤ M := by
  unfold GhostChain.accept; split_ifs <;> assumption

theorem pushChain_last_le {cs : List GhostChain} {g₀ : GhostChain} {M : ℕ}
    (hcs : ∀ g ∈ cs, g.last ≤ M) (hg₀ : g₀.last ≤ M) :
    ∀ g ∈ pushChain cs g₀, g.last ≤ M := by
  intro g hgm; rcases List.mem_append.mp (List.mem_of_mem_drop hgm) with hmem | hmem
  · exact hcs g hmem
  · rw [List.mem_singleton.mp hmem]; exact hg₀

theorem onAcceptPure_last_le {PQ Pt : Type} {ℓ M : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ)
    (hs : ∀ R, ∀ g ∈ s.chains R, g.last ≤ M) (hi : i ≤ M) :
    ∀ R, ∀ g ∈ (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.chains R, g.last ≤ M := by
  let cs' : List GhostChain := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => pushChain (s.chains Q)
        (GhostChain.accept { key := some Tpk, epoch := t, last := 0, skipped := [] } i)
  have hcs : ∀ g ∈ cs', g.last ≤ M := by
    rcases ci? with _ | ci
    · exact pushChain_last_le (hs Q) (ghostChain_accept_last_le (Nat.zero_le M) hi)
    · exact modify_mem_inv (hs Q) (fun _ hg => ghostChain_accept_last_le hg hi)
  have hu : ∀ R, ∀ g ∈ Function.update s.chains Q cs' R, g.last ≤ M := fun R => by
    by_cases hR : R = Q
    · subst hR; simpa using hcs
    · simpa [Function.update_of_ne hR] using hs R
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | exact hs | exact hu
  · simp only [↓reduceIte]; rcases s.mir.inTransit Q.other w with _ | _ <;> first | exact hs | exact hu

theorem onAnswerPure_last_le {PQ Pt : Type} {ℓ M : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SimState PQ Pt ℓ)
    (hs : ∀ R, ∀ g ∈ s.chains R, g.last ≤ M)
    (hres : ∀ t i pm, res = some (.accepted t i pm) → i ≤ M) :
    ∀ R, ∀ g ∈ (onAnswerPure qep Q w isDel ci? Tpk pq' res s).2.chains R, g.last ≤ M := by
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · exact hs
  · exact hs
  · exact onAcceptPure_last_le qep Q w isDel t i ((pm.map (·.2)).getD default) ci? Tpk pq' s hs
      (hres t i pm rfl)

/-- Polymorphic runner bundle capturing the per-query `GameSanInv` preservation obligations for
any `SemHook` oracle runner (`fig8GameImpl`, `cellImplDF`, `bucketImplDF`). -/
structure SanRunner {PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (q : ℕ)
    (impl : QueryImpl T (StateT St ProbComp)) (gsOf : St → Fig8G Pt ℓ) where
  hSamplePqc : ∀ {α : Type} (k : PQC → OracleComp T α) (st : St) {x : α × St},
    x ∈ support ((simulateQ impl (sh.samplePqc >>= k)).run st) →
    ∃ rq, x ∈ support ((simulateQ impl (k rq)).run st)
  hSampleBv256 : ∀ {α : Type} (k : BitVec 256 → OracleComp T α) (st : St) {x : α × St},
    x ∈ support ((simulateQ impl (sh.sampleBv256 >>= k)).run st) →
    ∃ rc, x ∈ support ((simulateQ impl (k rc)).run st)
  hSendCoins : ∀ {Q rq ex st} {y : (Ex × Ex) × St},
    y ∈ support ((simulateQ impl (sh.onSendCoins Q rq ex)).run st) → y.2 = st
  hTr : ∀ {m Q msg rc ex st} {y : (Option (SimFig8C Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onTr Q msg rc ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ c, y.1.1 = some c → c.2.1 ≤ q - m
  hCh : ∀ {m Q m₀ m₁ rc ex st} {y : (Option (SimFig8C Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onCh Q m₀ m₁ rc ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ c, y.1.1 = some c → c.2.1 ≤ q - m
  hDl : ∀ {m Q c ex st} {y : (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onDl Q c ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ t i pm, y.1.1 = some (.accepted t i pm) → i = c.2.1
  hIj : ∀ {m Q c ex st} {y : (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onIj Q c ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ t i pm, y.1.1 = some (.accepted t i pm) → i = c.2.1
  hCr : ∀ {m Q ex st} {y : (Option (Fig8St Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onCr Q ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ fig8st, y.1.1 = some fig8st → fig8st = (gsOf st).st Q
  hProbe : ∀ {m Q c' ex st} {y : Ex × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onProbe Q c' ex)).run st) →
    GameSanInv q m (gsOf y.2)

theorem semDrawSendCoins_runner {PQC Pt α : Type} [DecidableEq Pt] [Zero Pt] {ℓ q : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (r : Option PQC) (k : PQC × Option (BitVec 256) → OracleComp T α)
    (st : St) {x : α × St}
    (hx : x ∈ support ((simulateQ impl (semDrawSendCoins sh r >>= k)).run st)) :
    ∃ rq rc, x ∈ support ((simulateQ impl (k (rq, rc))).run st) := by
  cases r with
  | none =>
    dsimp only [semDrawSendCoins] at hx; simp only [bind_assoc, pure_bind] at hx
    obtain ⟨rq, hx⟩ := R.hSamplePqc _ st hx; exact ⟨rq, none, hx⟩
  | some rq =>
    dsimp only [semDrawSendCoins] at hx; simp only [bind_assoc, pure_bind] at hx
    obtain ⟨rc, hx⟩ := R.hSampleBv256 _ st hx; exact ⟨rq, some rc, hx⟩

theorem semSendHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl
        (semSendHook P Dh encPt encT lam sh qep sC ex Q m₀ chal r)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  rintro ⟨⟨out₁, sC₁, ex₁⟩, st₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semSendHook at hx
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !CryptoGames.SM.noBobSendInEpoch0 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hx
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
    · by_cases hch : (chal.isSome && !s₁.safeCh 3 Q) = true
      · simp only [hch, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hx
        rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
      · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨rq, rc, hx1⟩ := semDrawSendCoins_runner R r _ st hx
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx1
        obtain ⟨⟨⟨exSend, exNo⟩, st'⟩, hsc, hx2⟩ := hx1
        have hst' : st' = st := R.hSendCoins hsc; subst hst'
        rcases hmk : CryptoGames.Ratchet.LibsignalSim.mkPub P sC.base Q rq
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
              BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;>
          simp only [hmk] at hx2
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hx2
          rcases hx2 with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
        · have hpost : ∀ (c : Fig8C Pt),
              GameSanInv q m (gsOf st₁) → c.2.1 ≤ q - m →
              sC₁ = scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ chal.isSome pq'
                (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                  BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) c →
              SanInv q m sC₁ (gsOf st₁) := by
            intro c hg' hc hsC₁; subst hsC₁; refine ⟨hg', ?_, hInv0.hchains, ?_⟩
            · intro P'; unfold scPostSendPure; by_cases hP' : P' = Q
              · subst hP'; simp only [Function.update_self]
                exact (keptInv_send (hInv.hkept P')).mono (Nat.mul_le_mul_left 25000 (by omega))
              · simp only [Function.update_of_ne hP']; exact hInv0.hkept P'
            · intro wc hwc; unfold scPostSendPure at hwc
              rcases List.mem_cons.mp hwc with rfl | hwc
              · exact hc
              · exact hInv0.hhonest wc hwc
          cases chal with
          | none =>
            simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx2
            obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, htr, hEq⟩ := hx2
            obtain ⟨hg', hc⟩ := R.hTr hInv.hgame htr
            rcases res with _ | c <;>
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hEq
            · rcases hEq with ⟨⟨_, rfl, _⟩, rfl⟩
              exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
            · rcases hEq with ⟨⟨_, hsC₁, _⟩, rfl⟩
              exact hpost c hg' (hc c rfl) hsC₁
          | some m₁ =>
            simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx2
            obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hch', hEq⟩ := hx2
            obtain ⟨hg', hc⟩ := R.hCh hInv.hgame hch'
            rcases res with _ | c <;>
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hEq
            · rcases hEq with ⟨⟨_, rfl, _⟩, rfl⟩
              exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
            · rcases hEq with ⟨⟨_, hsC₁, _⟩, rfl⟩
              exact hpost c hg' (hc c rfl) hsC₁

theorem semFwdAnswerHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    (st : St) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) (gsOf st))
    (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P'))
    (hch' : ∀ P', ∀ g ∈ sC'.base.chains P', g.last ≤ 25001 * (q - m))
    (hhon' : ∀ wc ∈ sC'.base.honest, wc.2.2.1 ≤ q - m)
    (hc' : c'.2.1 ≤ 25001 * (q - m)) :
    ∀ x ∈ support ((simulateQ impl
        (semFwdAnswerHook P Dh encPt encT lam sh qep sC' ex Q w isDel ci? Tpk pq' c')).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  rintro ⟨⟨rr₁, sC₁, ex₁⟩, st₁⟩ hx
  have hm1 : m + 1 ≤ q := hg.hm
  have hsubK : 25000 * (q - (m + 1)) + 25000 = 25000 * (q - m) := by omega
  unfold semFwdAnswerHook at hx; dsimp only at hx
  have hfin : ∀ (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))),
      GameSanInv q m (gsOf st₁) → (∀ t i pm, res = some (.accepted t i pm) → i = c'.2.1) →
      sC₁ = { (match res with
         | some (.accepted _ _ _) =>
           { sC' with kept := Function.update sC'.kept Q (Kept.recv
               (fig := lFig8 Dh encPt P.C P.codec ℓ encT
                 (fun P' => if P' == Party.A then P.idA else P.idB) 25000 lam)
               (fs := lFS P.C P.codec ℓ encT
                 (fun P' => if P' == Party.A then P.idA else P.idB) 25000)
               c' (sC'.kept Q)) }
         | _ => sC') with base := (onAnswerPure qep Q w isDel ci? Tpk pq' res sC'.base).2 } →
      SanInv q m sC₁ (gsOf st₁) := by
    intro res hg' hi_eq hsC₁; subst hsC₁
    have hhon_oa : ∀ wc ∈ (onAnswerPure qep Q w isDel ci? Tpk pq' res sC'.base).2.honest,
        wc.2.2.1 ≤ q - m := by
      rcases res with _ | (_ | ⟨t, i, pm⟩)
      · exact hhon'
      · exact hhon'
      · dsimp only [onAnswerPure, onAcceptPure]; cases isDel
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> exact hhon'
        · simp only [↓reduceIte]; rcases sC'.base.mir.inTransit Q.other w with _ | _ <;> exact hhon'
    refine ⟨hg', ?_, onAnswerPure_last_le qep Q w isDel ci? Tpk pq' res sC'.base hch'
      (fun t i pm hr => (hi_eq t i pm hr) ▸ hc'), hhon_oa⟩
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · exact fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))
    · exact fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))
    · intro P'; by_cases hP' : P' = Q
      · subst hP'; change KeptInv _ (Function.update sC'.kept P' _ P')
        rw [Function.update_self]; exact hsubK ▸ keptInv_recv (hk' P')
      · change KeptInv _ (Function.update sC'.kept Q _ P')
        rw [Function.update_of_ne hP']; exact (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))
  by_cases hinT : (sC'.base.honest.any fun wc =>
      decide (wc.2 = c') && (sC'.base.mir.inTransit Q.other wc.1).isSome) = true
  · simp only [hinT, ↓reduceIte, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hdl, ⟨_, hsC₁, _⟩, rfl⟩ := hx
    obtain ⟨hg', hi_eq⟩ := R.hDl hg hdl; exact hfin res hg' hi_eq hsC₁
  · simp only [hinT, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hij, ⟨_, hsC₁, _⟩, rfl⟩ := hx
    obtain ⟨hg', hi_eq⟩ := R.hIj hg hij; exact hfin res hg' hi_eq hsC₁

theorem semResyncHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    (st : St) (Q : Party) (w : Bytes)
    (hg : GameSanInv q (m + 1) (gsOf st))
    (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c : SimFig8C Pt)
    (r : Option (ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P'))
    (hch' : ∀ P', ∀ g ∈ sC'.base.chains P', g.last ≤ 25001 * (q - m))
    (hhon' : ∀ wc ∈ sC'.base.honest, wc.2.2.1 ≤ q - m)
    (hr_le : ∀ t_r i_r pm, r = some (t_r, i_r, pm) → i_r ≤ 25001 * (q - m)) :
    ∀ x ∈ support ((simulateQ impl
        (semResyncHook P Dh encPt encT lam sh qep sC' ex Q w ci? Tpk pq' c r)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  rintro ⟨⟨_, sC₁, _⟩, st₁⟩ hx
  have hm1 : m + 1 ≤ q := hg.hm
  have hsubK : 25000 * (q - (m + 1)) + 25000 = 25000 * (q - m) := by omega
  unfold semResyncHook at hx; rcases r with _ | ⟨t_r, i_r, pub_r, m_r⟩
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
    exact ⟨hg.mono (Nat.le_succ m),
      fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
    obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hdl, hx⟩ := hx
    obtain ⟨hg', -⟩ := R.hDl hg hdl
    rcases res with _ | (_ | ⟨t', i', pm'⟩) <;>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
    · rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
      exact ⟨hg', fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
    · rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
      exact ⟨hg', fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
    · rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
      have hhon_oa : ∀ wc ∈ (onAcceptPure qep Q w true t_r i_r m_r ci? Tpk pq' sC'.base).2.honest,
          wc.2.2.1 ≤ q - m := by
        dsimp only [onAcceptPure]; rcases sC'.base.mir.inTransit Q.other w with _ | _ <;> exact hhon'
      refine ⟨hg', ?_, onAcceptPure_last_le qep Q w true t_r i_r m_r ci? Tpk pq' sC'.base hch'
        (hr_le t_r i_r (pub_r, m_r) rfl), hhon_oa⟩
      intro P'; dsimp only; by_cases hP' : P' = Q
      · subst hP'; simp only [Function.update_self]; exact hsubK ▸ keptInv_recv (hk' P')
      · simp only [Function.update_of_ne hP']
        exact (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))

theorem semFwdHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep B : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    (st : St) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) (gsOf st))
    (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (hc : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P'))
    (hch' : ∀ P', ∀ g ∈ sC'.base.chains P', g.last ≤ 25001 * (q - m))
    (hhon' : ∀ wc ∈ sC'.base.honest, wc.2.2.1 ≤ q - m)
    (hc' : c'.2.1 ≤ 25001 * (q - m)) :
    ∀ x ∈ support ((simulateQ impl
        (semFwdHook P Dh encPt encT lam sh qep B sC' ex Q w isDel ci? Tpk pq' hc c')).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  intro x hx; have hm1 : m + 1 ≤ q := hg.hm; unfold semFwdHook at hx
  rcases hc with _ | c
  · exact semFwdAnswerHook_sanInv_gen R P Dh encPt encT lam st Q w isDel hg
      sC' ex ci? Tpk pq' c' hk' hch' hhon' hc' x hx
  · dsimp only at hx; split at hx
    · rcases hev : evalCKClamp P Dh encPt encT lam B sC' Q w c c' with _ | r <;> simp only [hev] at hx
      · rcases x with ⟨⟨_, sC₁, _⟩, st₁⟩
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨⟨ex₂, st₂⟩, hpr, ⟨_, rfl, _⟩, rfl⟩ := hx
        exact ⟨R.hProbe hg hpr,
          fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
      · exact semResyncHook_sanInv_gen R P Dh encPt encT lam st Q w hg sC' ex ci? Tpk pq' c r
          hk' hch' hhon' (fun t_r i_r pm hr =>
            (evalCKClamp_index_le P Dh encPt encT lam sC' Q w c c' (hr ▸ hev)).trans hc') x hx
    · exact semFwdAnswerHook_sanInv_gen R P Dh encPt encT lam st Q w isDel hg
        sC' ex ci? Tpk pq' c' hk' hch' hhon' hc' x hx

theorem semRecvHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep B : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl
        (semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  rintro ⟨⟨_, sC₁, _⟩, st₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semRecvHook at hx
  by_cases href :
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome ||
          !(sC.base.mir.safeInj 3) ||
          !(CryptoGames.Ratchet.LibsignalInst.ratchetKeyAdmissible P.codec decT encT w)))) = true
  · simp only [href, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩ <;> simp only [hp] at hx
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
      rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
    · obtain ⟨_, -, _, hlct_i, _⟩ :=
        simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk T? lct hp
      let hcOpt : Option (SimFig8C Pt) :=
        Option.map (fun (wc : Bytes × SimFig8C Pt) => wc.2)
          (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
      have hmkC : ∀ (t : ℕ) (T₀ : Option Pt), i ≤ 25001 * (q - m) →
          (match hcOpt with
            | some c => if c.2.2.2 = lct.2.2 then c else ((t, T₀), lct)
            | none => ((t, T₀), lct)).2.1 ≤ 25001 * (q - m) := by
        intro t T₀ hi_le; cases hhc : hcOpt with
        | none => dsimp only; omega
        | some c =>
          obtain ⟨wc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hhc
          have hwc := hInv.hhonest wc (find?_mem hfind); dsimp only
          by_cases hct : wc.2.2.2.2 = lct.2.2 <;> simp only [hct, ↓reduceIte] <;> omega
      rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx] at hx
      · have hsAmb_k : ∀ amb : Bool, ∀ P', KeptInv (25000 * (q - (m + 1)))
            ({ sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }.kept P') :=
          fun amb => by cases amb <;> exact hInv.hkept
        have hsAmb_c : ∀ amb : Bool, ∀ P', ∀ g ∈
            ({ sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }.base.chains P'),
            g.last ≤ 25001 * (q - m) := fun amb => by cases amb <;> exact hInv0.hchains
        have hsAmb_h : ∀ amb : Bool, ∀ wc ∈
            ({ sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }.base.honest),
            wc.2.2.1 ≤ q - m := fun amb => by cases amb <;> exact hInv0.hhonest
        have hsAmb_inv : ∀ amb : Bool, SanInv q m
            { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base } (gsOf st) :=
          fun amb => ⟨hInv0.hgame,
            fun P' => (hsAmb_k amb P').mono (Nat.mul_le_mul_left 25000 (by omega)),
            hsAmb_c amb, hsAmb_h amb⟩
        by_cases hc1 :
            ((((sC.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true &&
             (((sC.base.honest.find? fun wc =>
                wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
              fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true
        · simp only [hc1, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases hz : (T? == some 0) = true
          · simp only [hz, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hx
            rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases hc2 :
                (CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
                  decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
            · simp only [hc2, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hx
              rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hsAmb_inv _
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hx
              have hnot : ¬ 25000 < i - 1 := fun hlt => hc2 (by simp [hlt])
              have hi_le : i ≤ 25001 * (q - m) := by omega
              rcases hT : T? with _ | T₀ <;> simp only [hT] at hx
              · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                  Prod.mk.injEq] at hx
                rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hsAmb_inv _
              · by_cases hev_b :
                    ((((sC.base.honest.find? fun wc =>
                        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                      fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true
                · simp only [hev_b, ↓reduceIte] at hx; unfold semFwdEvictHook at hx
                  have hsAmb_mir :
                      (if (CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
                            (Q == Party.A && (sC.base.chains Q).any fun x => x.key.isNone)) = true then
                        { sC.base with amb := sC.base.amb + 1 } else sC.base).mir = sC.base.mir := by
                    split_ifs <;> rfl
                  rw [hsAmb_mir] at hx
                  by_cases hev2 : (isDel && !sC.base.mir.safeInj 3) = true
                  · simp only [hev2, ↓reduceIte, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
                      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                      Prod.mk.injEq] at hx
                    obtain ⟨⟨ex₂, st₂⟩, hpr, ⟨_, rfl, _⟩, rfl⟩ := hx
                    exact ⟨R.hProbe hInv.hgame hpr, (hsAmb_inv _).hkept, hsAmb_c _, hsAmb_h _⟩
                  · simp only [hev2, Bool.false_eq_true, ↓reduceIte] at hx
                    exact semFwdAnswerHook_sanInv_gen R P Dh encPt encT lam st Q w isDel hInv.hgame
                      _ ex none pk pq' ((sC.base.mir.epoch Q + 1, some T₀), lct)
                      (hsAmb_k _) (hsAmb_c _) (hsAmb_h _) (by dsimp only; omega) _ hx
                · simp only [hev_b, Bool.false_eq_true, ↓reduceIte] at hx
                  exact semFwdHook_sanInv_gen R P Dh encPt encT lam st Q w isDel hInv.hgame
                    _ ex none pk pq' hcOpt _ (hsAmb_k _) (hsAmb_c _) (hsAmb_h _)
                    (hmkC (sC.base.mir.epoch Q + 1) (some T₀) hi_le) _ hx
      · by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
        · simp only [hrej, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hx
          have hgl := hInv.hchains Q _ (getD_mem_of_findIdx?_eq_some ⟨none, 0, 0, []⟩ hidx)
          have hle := (rejects_false_le (Bool.eq_false_iff.mpr hrej)).1
          exact semFwdHook_sanInv_gen R P Dh encPt encT lam st Q w isDel hInv.hgame
            sC ex (some ci) pk pq' hcOpt _ hInv.hkept hInv0.hchains hInv0.hhonest
            (hmkC (((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch) T? (by omega)) _ hx

theorem semCorrHookDedup_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St) (Q : Party)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl (semCorrHookDedup P Dh encT sh sC ex Q)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  rintro ⟨⟨_, sC₁, _⟩, st₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semCorrHookDedup at hx
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
       CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
       !CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hx
    obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hcr, hx⟩ := hx
    obtain ⟨hg', hst_eq⟩ := R.hCr hInv.hgame hcr
    rcases res with _ | fig8st <;>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
    · rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
      exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
    · rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; refine ⟨hg', ?_, ?_, hInv0.hhonest⟩
      · intro P'; dsimp only; by_cases hP' : P' = Q
        · subst hP'; simp only [Function.update_self, hst_eq fig8st rfl]
          exact (keptInv_ofSt (hInv.hgame.hparty P')).mono (Nat.mul_le_mul_left 25000 (by omega))
        · simp only [Function.update_of_ne hP']; exact hInv0.hkept P'
      · intro P' g hg; dsimp only at hg
        by_cases hB0 : (Q == Party.B && sC.base.mir.epoch Party.B == 0) = true <;>
          simp only [hB0, ↓reduceIte, Bool.false_eq_true] at hg
        · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg
          · exact hInv0.hchains P' g hg
          · by_cases hP' : P' = .A
            · subst hP'; simp only [Function.update_self, List.mem_map] at hg
              obtain ⟨g₀, hg₀, rfl⟩ := hg; split_ifs <;> exact hInv0.hchains .A g₀ hg₀
            · simp only [Function.update_of_ne hP'] at hg; exact hInv0.hchains P' g hg
        · exact hInv0.hchains P' g hg

theorem fig8SanRunner {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep q : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) :
    SanRunner (St := Fig8G Pt ℓ) (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) q
      (fig8GameImpl (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) qep cfg) id where
  hSamplePqc k st _ hx := by
    simp only [fig8IdSemHook, simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rq, -, hx⟩ := hx; exact ⟨rq, hx⟩
  hSampleBv256 k st _ hx := by
    simp only [fig8IdSemHook, simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rc, -, hx⟩ := hx; exact ⟨rc, hx⟩
  hSendCoins hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    exact congrArg Prod.snd hx
  hTr hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_transmitQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, htr, rfl⟩ := hx; exact gameSanInv_transmitImpl hg htr
  hCh hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_challQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, hch, rfl⟩ := hx; exact gameSanInv_challImpl hg hch
  hDl hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_deliverQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, hdl, rfl⟩ := hx; exact gameSanInv_deliverImpl hg hdl
  hIj hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_injectQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, hij, rfl⟩ := hx; exact gameSanInv_injectImpl hg hij
  hCr hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_corrQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, hcr, rfl⟩ := hx
    obtain ⟨hgs', hres⟩ := gameSanInv_corrImpl hg hcr
    refine ⟨hgs', fun fig8st hsome => ?_⟩
    rcases res with _ | r0
    · cases hsome
    · dsimp only [Option.map, SimFig8LoopAndCost.fig8StTruncSkOpt] at hsome
      exact Option.some.inj hsome ▸ hres r0 rfl
  hProbe hg hx := by
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hg.mono (Nat.le_succ _)

theorem semCorrHookTGDedup_sanInv {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ q m qep : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (B_skip? : Option ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) (Q : Party)
    (hInv : SanInv q (m + 1) sC gs) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    ∀ x ∈ support ((simulateQ (fig8GameImpl fig qep cfg)
        (semCorrHookTGDedup P Dh encT B_skip? sC Q)).run gs),
      SanInv q m x.1.2 x.2 := by
  intro fig ⟨⟨_, sC₁⟩, gs₁⟩ hx
  have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semCorrHookTGDedup at hx
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
       CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir Q ||
       !CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_corrQuery, mem_support_bind_iff] at hx
    obtain ⟨⟨res, gs'⟩, hcr, hx⟩ := hx
    obtain ⟨hg', hst_eq⟩ := gameSanInv_corrImpl hInv.hgame hcr
    rcases res with _ | fig8st <;>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx
    · rcases hx with ⟨⟨_, rfl⟩, rfl⟩
      exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
    · rcases hx with ⟨⟨_, rfl⟩, rfl⟩; refine ⟨hg', ?_, ?_, hInv0.hhonest⟩
      · intro R; dsimp only; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self, hst_eq fig8st rfl]
          exact (keptInv_ofSt (hInv.hgame.hparty R)).mono (Nat.mul_le_mul_left 25000 (by omega))
        · simp only [Function.update_of_ne hR]; exact hInv0.hkept R
      · intro R g hg; dsimp only at hg
        by_cases hB0 : (Q == Party.B && sC.base.mir.epoch Party.B == 0) = true <;>
          simp only [hB0, ↓reduceIte, Bool.false_eq_true] at hg
        · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg
          · exact hInv0.hchains R g hg
          · by_cases hR : R = .A
            · subst hR; simp only [Function.update_self, List.mem_map] at hg
              obtain ⟨g₀, hg₀, rfl⟩ := hg; split_ifs <;> exact hInv0.hchains .A g₀ hg₀
            · simp only [Function.update_of_ne hR] at hg; exact hInv0.hchains R g hg
        · exact hInv0.hchains R g hg

private theorem simFig8OracleTGDedup_step_sanInv {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ q m qep B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (B_skip? : Option ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ)
    (hInv : SanInv q (m + 1) sC gs) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    ∀ x ∈ support ((simulateQ (fig8GameImpl fig qep cfg)
        ((simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip? (.inr t)).run sC)).run gs),
      SanInv q m x.1.2 x.2 := by
  intro fig x hx
  let R := fig8SanRunner P Dh encPt encT lam qep q cfg
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · have hstep :
        (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?
          (.inr (.inl (.inl (.inl (.inl (Q, m₀, r))))))).run sC =
        Prod.map id Prod.fst <$>
          semSendHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC () Q m₀ none r := rfl
    rw [hstep, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact semSendHook_sanInv_gen R P Dh encPt encT lam sC () gs Q m₀ none r hInv y hy
  · have hstep :
        (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?
          (.inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))))).run sC =
        Prod.map id Prod.fst <$>
          semSendHook P Dh encPt encT lam (fig8IdSemHook (PQC := PQC) none) qep sC () Q m₀ (some m₁) r := rfl
    rw [hstep, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact semSendHook_sanInv_gen R P Dh encPt encT lam sC () gs Q m₀ (some m₁) r hInv y hy
  · have hstep :
        (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?
          (.inr (.inl (.inl (.inr (Q, w)))))).run sC =
        Prod.map id Prod.fst <$>
          (semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w true >>=
            fun x => pure () >>= fun ex₂ => pure (x.1, x.2.1, ex₂)) := rfl
    rw [hstep] at hx
    simp only [pure_bind, map_bind, map_pure, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact semRecvHook_sanInv_gen R P Dh encPt encT decT lam sC () gs Q w true hInv y hy
  · have hstep :
        (simFig8OracleTGDedup P Dh encPt encT decT lam qep B B_skip?
          (.inr (.inl (.inr (Q, w))))).run sC =
        Prod.map id Prod.fst <$>
          semRecvHook P Dh encPt encT decT lam (fig8IdSemHook (PQC := PQC) none) qep B sC () Q w false := rfl
    rw [hstep, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact semRecvHook_sanInv_gen R P Dh encPt encT decT lam sC () gs Q w false hInv y hy
  · exact semCorrHookTGDedup_sanInv P Dh encPt encT lam B_skip? cfg sC gs Q hInv x hx

private theorem simFig8OracleSan_step_eq_tgDedup {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ q m qep B T Kc Bsk : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) {gs : Fig8G Pt ℓ}
    (hT : 25000 * q ≤ T) (hKc : 25001 * q ≤ Kc)
    (hInv : SanInv q (m + 1) sC gs) :
    (simFig8OracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr t)).run sC =
      (simFig8OracleTGDedup P Dh encPt encT decT lam qep B (some Bsk) (.inr t)).run sC := by
  have hm1 : m + 1 ≤ q := hInv.hgame.hm
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · refine congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
      (fig8IdSemHook (PQC := PQC) none) qep (.inl (.inr (Q, w))) sC () (by omega) hInv.hkept
      (by omega) fun R g hg => ?_)
    have hgl := hInv.hchains R g hg
    omega
  · refine congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
      (fig8IdSemHook (PQC := PQC) none) qep (.inr (Q, w)) sC () (by omega) hInv.hkept
      (by omega) fun R g hg => ?_)
    have hgl := hInv.hchains R g hg
    omega
  · exact semCorrHookTGB_idHook_eq_semCorrHookTGDedup P Dh encT Bsk sC Q

end JointCoupling

/-! ## Game-level coupling and `SimFig8EvalOk` bridge -/

section GameCouplingAndBridge

theorem sm_run_simFig8ClampSan_eq_clampTG {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q ≤ Kc) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampTG P ℓ Dh encPt encT decT lam qep B (some Bsk) A) := by
  intro fig
  rw [simFig8ClampSan_eq_clampOf, ← simFig8ClampTGDedup_eq_clampTG]
  refine sm_run_simFig8ClampOf_eq_of_inv P fig qep cfg b _ _ (fun _ => rfl) (fun _ => rfl) hq
    (SanInv q) (fun k pqrKey => sanInv_init P Dh encPt encT lam q k pqrKey b) ?_ ?_
  · intro m t sC gs hInv
    rw [simFig8OracleSan_step_eq_tgDedup P Dh encPt encT decT lam t sC hT hKc hInv]
  · intro m t sC gs hInv
    exact simFig8OracleTGDedup_step_sanInv P Dh encPt encT decT lam (some Bsk) cfg t sC gs hInv

/-- Game-level `SM.run` equivalence between `simFig8ClampSan` and `simFig8ClampTG ... (some Bsk)`. -/
theorem sm_run_simFig8ClampSan_eq_tg {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hB : 2 ^ 32 ≤ B) (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampTG P ℓ Dh encPt encT decT lam qep B (some Bsk) A) := by
  let _ := hB
  exact sm_run_simFig8ClampSan_eq_clampTG P Dh encPt encT decT lam qep B T Kc Bsk cfg b hq
    (by omega) (by omega)

/-- Full `SM.run` equivalence between `simFig8ClampSan` and `Refine.libsignalToModularSchemeSim`. -/
theorem sm_run_simFig8ClampSan_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf
        lam qep A) := by
  intro fig
  have hid_eq : (fun R : Party => if R == Party.A then P.idA else P.idB) = idOf := funext hid
  have h1 := sm_run_simFig8ClampSan_eq_tg P Dh encPt encT decT lam qep B T Kc Bsk cfg b hq
    h232 hT hKc
  dsimp only at h1
  rw [hid_eq] at h1
  exact h1.trans (sm_run_simFig8ClampTG_eq P Dh encPt encT decT idOf hid lam qep B (some Bsk)
    cfg b hq h232 hqB (fun Bs h => by injection h with rfl; omega))

theorem sm_game_simFig8ClampSan_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.game fig 3 (qep + 1) cfg
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.game fig 3 (qep + 1) cfg
      (CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf
        lam qep A) := by
  unfold CryptoGames.SM.game
  refine bind_congr fun b => ?_
  dsimp only
  rw [sm_run_simFig8ClampSan_eq P Dh encPt encT decT idOf hid lam qep B T Kc Bsk cfg b
    hq h232 hqB hT hKc hBsk]

theorem simCNoneWinEvent_eq_sm_run_simFig8ClampSan {PQ PQC Pt : Type} [Inhabited PQ]
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    CryptoGames.LibsignalSM.Proofs.Refinement.simCNoneWinEvent P ℓ Dh encPt encT decT idOf lam
      qep A =
    (do
      let b ← $ᵗ Bool
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let (_, s) ← CryptoGames.SM.run fig 3 (qep + 1) CryptoGames.SM.Config.h1 b
        (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A)
      return s.win) := by
  unfold CryptoGames.LibsignalSM.Proofs.Refinement.simCNoneWinEvent
  refine bind_congr fun b => ?_
  dsimp only
  rw [sm_run_simFig8ClampSan_eq P Dh encPt encT decT idOf hid lam qep B T Kc Bsk
    CryptoGames.SM.Config.h1 b hq h232 hqB hT hKc hBsk]

private theorem paramsV1_idsOf_eq (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (R : Party) :
    (if R == Party.A then (paramsV1 C K idA idB).idA else (paramsV1 C K idA idB).idB) =
      idsOf idA idB R := by
  cases R <;> rfl

theorem simFig8ProgOfStep_evalOk_san' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L qep q B T Kc Bsk : ℕ)
    (hqL : q ≤ L) (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep : ℓ < 10 ^ 6 → ∀ t (s_raw : (simFullT ℓ Pt).denote),
      SimCStateBounded L (simFullDec s_raw) →
      SanSnapExtra C K (simFullDec s_raw) →
      (Prod.map id simFullDec <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk
        (.inr t)).run (simFullDec s_raw))) :
    SimFig8EvalOk Pt ℓ C K idA idB Dh encPt encT decT lam qep q
      (simFig8ProgOfStep C K Dh encPt encT decT lam step) where
  queries hℓ A hq := by
    rw [simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam L qep B T Kc Bsk hℓ
      (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
      (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk)
      step (hstep hℓ) A q hq hqL]
    exact simFig8ClampSan_queries (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk hq
  equalPub hℓ A hq := by
    rw [simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam L qep B T Kc Bsk hℓ
      (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
      (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk)
      step (hstep hℓ) A q hq hqL]
    exact simFig8ClampSan_equalPub (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk A
  sendShort hℓ A hq := by
    rw [simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam L qep B T Kc Bsk hℓ
      (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
      (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk)
      step (hstep hℓ) A q hq hqL]
    exact simFig8ClampSan_sendShort (paramsV1 C K idA idB)
      (lengthsOk_paramsIdsWithSpqr_v1 C K idA idB (by omega))
      Dh encPt encT decT lam qep B T Kc Bsk A
  sm_game_eq hℓ cfg A hq := by
    rw [simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam L qep B T Kc Bsk hℓ
      (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
      (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk)
      step (hstep hℓ) A q hq hqL]
    exact sm_game_simFig8ClampSan_eq (paramsV1 C K idA idB) Dh encPt encT decT (idsOf idA idB)
      (paramsV1_idsOf_eq C K idA idB) lam qep B T Kc Bsk cfg hq h232 hqB hT hKc hBsk
  simCNoneWinEvent_eq hℓ A hq := by
    rw [simFig8ProgOfStep_eval_san C K idA idB Dh encPt encT decT lam L qep B T Kc Bsk hℓ
      (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
      (sanSnapExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk)
      step (hstep hℓ) A q hq hqL]
    exact simCNoneWinEvent_eq_sm_run_simFig8ClampSan (paramsV1 C K idA idB) Dh encPt encT decT
      (idsOf idA idB) (paramsV1_idsOf_eq C K idA idB) lam qep B T Kc Bsk hq h232 hqB hT hKc hBsk

/-- `SimFig8EvalOk` for `simFig8ProgOfStep` against `simFig8OracleSan` under `SanSnapExtra`. -/
theorem simFig8ProgOfStep_evalOk_san {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L qep q B T Kc Bsk : ℕ)
    (hqL : q ≤ L) (hB : 2 ^ 32 + q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep : ℓ < 10 ^ 6 → ∀ t (s_raw : (simFullT ℓ Pt).denote),
      SimCStateBounded L (simFullDec s_raw) →
      SanSnapExtra C K (simFullDec s_raw) →
      (Prod.map id simFullDec <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk
        (.inr t)).run (simFullDec s_raw))) :
    SimFig8EvalOk Pt ℓ C K idA idB Dh encPt encT decT lam qep q
      (simFig8ProgOfStep C K Dh encPt encT decT lam step) :=
  simFig8ProgOfStep_evalOk_san' C K idA idB Dh encPt encT decT lam L qep q B T Kc Bsk
    hqL (by omega) (by omega) hT hKc hBsk step hstep

/-- Construct a `SimFig8AtomicStepBundle` from any single-query step body matching
`simFig8OracleSan` under `SimCStateBounded L` and `SanSnapExtra C K`. -/
@[expose] def SimFig8AtomicStepBundle.ofSan {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (L qep q B T Kc Bsk : ℕ)
    (hqL : q ≤ L) (hB : 2 ^ 32 + q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hstep_c : ℓ < 10 ^ 6 →
      step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1))
    (hstep_d : ℓ < 10 ^ 6 →
      atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)))
    (hstep : ℓ < 10 ^ 6 → ∀ idA idB t (s_raw : (simFullT ℓ Pt).denote),
      SimCStateBounded L (simFullDec s_raw) →
      SanSnapExtra C K (simFullDec s_raw) →
      (Prod.map id simFullDec <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk
        (.inr t)).run (simFullDec s_raw)))
    (hqep : qep ≤ q + 10) :
    SimFig8AtomicStepBundle Pt ℓ C K Dh encPt encT decT lam qep q where
  prog := simFig8ProgOfStep C K Dh encPt encT decT lam step
  gRedBounded :=
    simFig8ProgOfStep_gRedBounded C K Dh encPt encT decT lam qep q step hstep_q hstep_c hstep_d hqep
  descBits_le := simFig8ProgOfStep_descBits_le C K Dh encPt encT decT lam qep q step hstep_d
  evalOk idA idB := simFig8ProgOfStep_evalOk_san C K idA idB Dh encPt encT decT lam
    L qep q B T Kc Bsk hqL hB hT hKc hBsk step (fun hℓ => hstep hℓ idA idB)

def SimFig8AtomicStepBundle.ofSan' {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (L qep q B T Kc Bsk : ℕ)
    (hqL : q ≤ L) (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hstep_c : ℓ < 10 ^ 6 →
      step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1))
    (hstep_d : ℓ < 10 ^ 6 →
      atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)))
    (hstep : ℓ < 10 ^ 6 → ∀ idA idB t (s_raw : (simFullT ℓ Pt).denote),
      SimCStateBounded L (simFullDec s_raw) →
      SanSnapExtra C K (simFullDec s_raw) →
      (Prod.map id simFullDec <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep B T Kc Bsk
        (.inr t)).run (simFullDec s_raw)))
    (hqep : qep ≤ q + 10) :
    SimFig8AtomicStepBundle Pt ℓ C K Dh encPt encT decT lam qep q where
  prog := simFig8ProgOfStep C K Dh encPt encT decT lam step
  gRedBounded :=
    simFig8ProgOfStep_gRedBounded C K Dh encPt encT decT lam qep q step hstep_q hstep_c hstep_d hqep
  descBits_le := simFig8ProgOfStep_descBits_le C K Dh encPt encT decT lam qep q step hstep_d
  evalOk idA idB := simFig8ProgOfStep_evalOk_san' C K idA idB Dh encPt encT decT lam
    L qep q B T Kc Bsk hqL h232 hqB hT hKc hBsk step (fun hℓ => hstep hℓ idA idB)

end GameCouplingAndBridge

end Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
