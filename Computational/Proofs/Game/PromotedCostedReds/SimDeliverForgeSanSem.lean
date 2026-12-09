/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp2
import Computational.Proofs.GameHop.CompDedup
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
import Computational.Proofs.CryptoGames.FSAEAD.HybridLazy
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.E2E.SpkHop1A
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.HeadlineV1.CouplingV1
import Computational.Proofs.HeadlineV1.SignedRefineC
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SpecLemmas.Reductions.Primitives.CKA.CostedTables
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.EtM
import ToMathlib.Control.StateT
import VCVio.CryptoFoundations.SecExp
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.AnswerMeasure
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Step Invariant Preservation and Sanitized-vs-Dedup Agreement for `SimDeliverForge`

Proves single-step preservation of `DFStateInv` and `SanSnapExtra` along `simDeliverForgeOracleSan`,
and single-step agreement between `simDeliverForgeOracleSan`, `simDeliverForgeOracleDedup`, and
`simDeliverForgeOracle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8C GhostChain SimState
  toGhost pushChain inReceiveOnlyEpoch SemHook SimCStateBounded SimCStateInv
  mkPub simParseRecvC onAcceptPure onAnswerPure semSendHook semCorrHookDedup semHandleHookDedup
  simStateCCanon simStateCCanon_idem
  deliverForgeSemHook simDeliverForgeOracle simDeliverForgeOracleDedup)
open _root_.CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState)
open _root_.CryptoGames.SM (RecvResult partyEnc noBobSendInEpoch0 noAliceCorrWhileAliceBelowEpoch10)
open Computational.Proofs.GameHop.CompDedup (afterCorrDedup run'_simulateQ_eq_of_idem_proj)
open _root_.CryptoGames.SM.Construction.DeliverForge (specDF)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 coinBytes)
open CryptoVerification.SpqrV1Sync.SendTotal (TopStateTight topStateTight_send topStateTight_recv)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (fig8StTruncSkB evalCKS semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS
   semRecvHookS semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (SanExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem (semHandleHookDedupS_pq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (semHandleHookDedup_simStateCCanon' semHandleHook_simStateCCanon')
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (SkippedLenLe KeptInv)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SnapWF SanSnapExtra semHandleHookDedupS_inl_eq semHandleHookDedupS_chainSnapWF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeOracleSan DFStateInv DFStateBounded simDeliverForgeOracleSan_preserves_dfStateInv)

theorem sanSnapExtra_step_df {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ) :
    ∀ t (s : LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)),
      SanSnapExtra C K s.1 →
      ∀ x ∈ support ((simDeliverForgeOracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam
          qep B T Kc Bsk (.inr t)).run s), SanSnapExtra C K x.2.1 := by
  rintro t ⟨sC, sent⟩ ⟨hEx, hCS⟩ x hx
  dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk] at hx
  have hS : ∀ (pq : Bytes) (r : BitVec 512) (pq' : Bytes) x,
      TopStateTight C.F K pq → (paramsV1 C K idA idB).spqr.send pq r = some (pq', x) →
        TopStateTight C.F K pq' := by
    intro pq r pq' ⟨salt, msg⟩ hpq h
    change (spqrV1 C.F K).send pq (coinBytes r) = some (pq', salt, msg) at h
    exact topStateTight_send C.F K hpq h
  have hR : ∀ (pq msg pq' : Bytes) salt,
      TopStateTight C.F K pq → (paramsV1 C K idA idB).spqr.recv pq msg = .ok (pq', salt) →
        TopStateTight C.F K pq' := by
    intro pq msg pq' salt hpq h
    change (spqrV1 C.F K).recv pq msg = .ok (pq', salt) at h
    exact topStateTight_recv C.F K hpq h
  exact ⟨semHandleHookDedupS_pq (paramsV1 C K idA idB) Dh encPt encT decT lam hS hR
      T Kc Bsk (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B t sC sent hEx x hx,
    semHandleHookDedupS_chainSnapWF (paramsV1 C K idA idB) Dh encPt encT decT lam
      T Kc Bsk (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B t sC sent hCS x hx⟩

theorem fig8StTruncSkB_eq_self {Pt : Type} {B0 Bsk : ℕ} {st : Fig8St Pt}
    (hsk : ∀ t v, st.vR t = some v → SkippedLenLe B0 v) (hle : B0 ≤ Bsk) :
    fig8StTruncSkB Bsk st = st := by
  rcases st with ⟨id0, root0, vS0, vR0, γ0, curCkaMsg0, tcur0⟩
  dsimp [fig8StTruncSkB] at hsk ⊢
  congr 1
  funext t
  cases hv : vR0 t with
  | none => rfl
  | some v =>
    dsimp [Option.map]
    congr 1
    have hvle : v.skippedKeys.length ≤ Bsk := Nat.le_trans (hsk t v hv) hle
    rcases v with ⟨ck, li, sk⟩
    dsimp at hvle ⊢
    rw [List.take_of_length_le hvle]

/-- On non-corrupt game queries (`t = .inl t₀`), `simDeliverForgeOracleSan` agrees identically
with `simDeliverForgeOracleDedup` under `KeptInv B0` (`B0 ≤ T`) and bounded chain `last`
(`g.last + 25000 ≤ Kc`). -/
theorem simDeliverForgeOracleSan_inr_inl_eq {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ B0 T Kc Bsk B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep : ℕ)
    (t₀ : (((Party × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Plain ℓ × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))).Domain)
    (s : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))
    (hT : B0 ≤ T) (hk : ∀ R, KeptInv B0 (s.1.kept R))
    (hK0 : 25000 ≤ Kc) (hchains : ∀ R, ∀ g ∈ s.1.base.chains R, g.last + 25000 ≤ Kc) :
    (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr (.inl t₀))).run s =
      (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr (.inl t₀))).run s :=
  semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
    (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep t₀ s.1 s.2 hT hk hK0 hchains

/-- On corrupt game queries (`t = .inr Q`), running `simDeliverForgeOracleSan` under any outer
`QueryImpl` agrees with `simDeliverForgeOracleDedup` whenever every `some fig8st` returned by
`deliverForgeSemHook.onCr Q` satisfies `SkippedLenLe Bsk fig8st`. -/
theorem simDeliverForgeOracleSan_inr_inr_eq_of_support {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ T Kc Bsk B : ℕ} {σ : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep : ℕ) (Q : Party)
    (s : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))
    (impl : QueryImpl
      (unifSpec + specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (StateT σ ProbComp))
    (ms : σ)
    (hcr : ∀ x ∈ support ((simulateQ impl
        ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q s.2)).run ms),
      ∀ fig8st, x.1.1 = some fig8st → ∀ t v, fig8st.vR t = some v → SkippedLenLe Bsk v) :
    (simulateQ impl
      ((simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr (.inr Q))).run s)).run ms =
    (simulateQ impl
      ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr (.inr Q))).run s)).run ms := by
  rcases s with ⟨sC, sent⟩
  dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup,
    semHandleHookDedupS, semHandleHookDedup, semCorrHookTGB, semCorrHookDedup,
    StateT.run, StateT.mk]
  by_cases href :
      (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
       inReceiveOnlyEpoch sC.base.mir Q || !(noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
  · simp only [href, ↓reduceIte]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun x hx => ?_
    rcases x with ⟨⟨res, ex₁⟩, ms'⟩
    rcases res with _ | fig8st
    · rfl
    · dsimp only
      rw [fig8StTruncSkB_eq_self (hcr _ hx fig8st rfl) le_rfl]
      cases fig8st.γ <;> rfl

theorem run'_simulateQ_simDeliverForgeOracleDedup_eq_public {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (st : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) :
    (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run' st =
      (simulateQ (simDeliverForgeOracle P Dh encPt encT decT lam qep B) A).run' st := by
  refine run'_simulateQ_eq_of_idem_proj
    (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B)
    (simDeliverForgeOracle P Dh encPt encT decT lam qep B)
    (Prod.map simStateCCanon id) ?_ ?_ A rfl
  · rintro (n | t) ⟨sC, ex⟩
    · simp [simDeliverForgeOracleDedup, simDeliverForgeOracle, StateT.run_lift, Prod.map,
        simStateCCanon_idem]
    · exact semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam deliverForgeSemHook
        qep B t sC ex
  · rintro (n | t) ⟨sC, ex⟩
    · simp [simDeliverForgeOracle, StateT.run_lift, Prod.map, simStateCCanon_idem]
    · exact semHandleHook_simStateCCanon' P Dh encPt encT decT lam deliverForgeSemHook
        qep B t sC ex

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
