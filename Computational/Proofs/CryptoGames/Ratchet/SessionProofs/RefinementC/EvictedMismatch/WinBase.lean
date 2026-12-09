/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Amb

/-!
# Evicted salt mismatch inside the window: shared combinators

Shared stopping-run and `CloseByStateC` combinators for an evicted salt mismatch inside the receive-only window (`evictCaseC`), used by both `DeliverWin` and `InjectWin`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-- On an evicted stop of a `deliver`, the stopping run's `contWinS` equals the spurious-accept bit
`spurPtStep`. -/
theorem evalDist_stepSimCEager_deliver_evictStopK (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep j : ℕ)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (SM.RecvResult (Plain ℓ))))
    (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hev : evictStopsC P encT decT (some j) Q w true x = true) :
    𝒟[stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some j) (.inl (.inl (.inr (Q, w)))) x ec >>=
        fun r => E.contWinS j r.1 r.2.1 r.2.2] =
      𝒟[(pure (spurPtStep P Dh encPt decT Q w false (ec Q) x.sim) : ProbComp Bool)] := by
  have huse := simRecvUsesCoin_eq_false_of_evictStopsC P encT decT (some j) Q w true x hev
  have hstep : stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some j) (.inl (.inl (.inr (Q, w)))) x ec =
      (updateAllEagerCoins x.1.base.mir (evictStopStepC P Dh encPt decT Q w (ec Q) x).2.1.base.mir
        (· == Q) ec >>= fun ec' =>
        pure ((evictStopStepC P Dh encPt decT Q w (ec Q) x).1,
          ((evictStopStepC P Dh encPt decT Q w (ec Q) x).2, ec'))) := by
    change stepSimCEagerDeliver P ℓ Dh encPt encT decT idOf lam qep (some j) Q w x ec = _
    unfold stepSimCEagerDeliver
    simp only [huse, hev, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]; simp only [bind_assoc, pure_bind]
  refine evalDist_bind_const_of_support _ _ _ fun ec' hec' => ?_
  have hvalid := validEagerCoins_of_mem_support_updateAllEagerCoins x.1.base.mir _ _ ec ec' hec'
  exact E.h_stopped_win j (evictStopStepC P Dh encPt decT Q w (ec Q) x).1
    (evictStopStepC P Dh encPt decT Q w (ec Q) x).2 ec' rfl hvalid

theorem evalDist_stepSimCEager_inject_evictStopK (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep j : ℕ)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (SM.RecvResult (Plain ℓ))))
    (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hev : evictStopsC P encT decT (some j) Q w false x = true) :
    𝒟[stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some j) (.inl (.inr (Q, w))) x ec >>=
        fun r => E.contWinS j r.1 r.2.1 r.2.2] =
      𝒟[(pure (spurPtStep P Dh encPt decT Q w false (ec Q) x.sim) : ProbComp Bool)] := by
  have huse := simRecvUsesCoin_eq_false_of_evictStopsC P encT decT (some j) Q w false x hev
  have hstep : stepSimCEager P ℓ Dh encPt encT decT idOf lam qep (some j) (.inl (.inr (Q, w))) x ec =
      (updateAllEagerCoins x.1.base.mir (evictStopStepC P Dh encPt decT Q w (ec Q) x).2.1.base.mir
        (· == Q) ec >>= fun ec' =>
        pure ((evictStopStepC P Dh encPt decT Q w (ec Q) x).1,
          ((evictStopStepC P Dh encPt decT Q w (ec Q) x).2, ec'))) := by
    change stepSimCEagerInject P ℓ Dh encPt encT decT idOf lam qep (some j) Q w x ec = _
    unfold stepSimCEagerInject
    simp only [huse, hev, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]; simp only [bind_assoc, pure_bind]
  refine evalDist_bind_const_of_support _ _ _ fun ec' hec' => ?_
  have hvalid := validEagerCoins_of_mem_support_updateAllEagerCoins x.1.base.mir _ _ ec ec' hec'
  exact E.h_stopped_win j (evictStopStepC P Dh encPt decT Q w (ec Q) x).1
    (evictStopStepC P Dh encPt decT Q w (ec Q) x).2 ec' rfl hvalid

/-- Inside `inReceiveOnlyEpoch`, if `spurPtStep` is `false` under `ec Q`, libsignal rejects the evicted wire for every receive coin. -/
theorem receive_none_of_spurPtStep_false_inWin (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT)
    (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : List (BitVec 8))
    (hlen : ¬ w.length < 9) (hw32 : w.length < 2 ^ 32)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (hinw : inReceiveOnlyEpoch s.mir Q = true)
    (T : Pt) (hT_dec : decT h.senderRatchetKey = some T) (hT_ne0 : T ≠ 0)
    (hencT : encT T = h.senderRatchetKey)
    (hfind_res : ((resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q).findIdx?
      (fun g => g.key == some h.senderRatchetKey) = none)
    (hdummy_res : ∀ g ∈ (resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains Q,
      g.key = none → h.senderRatchetKey ≠ dummyKey)
    (hspur : spurPtStep P Dh encPt decT Q w false (ec Q) (s, s_fig8) = false) :
    ∀ rc, P.receive (s_R.st Q) w rc = none := by
  letI : DecidableEq PQ := Classical.decEq PQ
  let spkKey := encT (Dh.dh x₀ Dh.base)
  rcases hsim.hspur Q with ⟨rk_base, T_base, hinw_sp, _, _⟩
  rcases hinw_sp hinw with ⟨hroot, hγ, hT_base_ne0, _⟩
  have hspur_single : spurBadSinglePt P encPt Dh Q (s_fig8.st Q).root T_base w salt T (ec Q) = false := by
    unfold spurPtStep at hspur
    simp only [hsim.hmeta.hwin_fig8, hinw, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hγ, hT_base_ne0, hlen, hparse, hspqr, hpan, hT_dec, hT_ne0] at hspur
    exact hspur
  have hf_R := expectedGhost_session_fields P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q)
  rw [← hsim.hst_R Q] at hf_R
  rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, hrc_R⟩
  have hspqr_R : P.spqr.recv (s_R.st Q).session.pqRatchetState h.pqRatchet = .ok (pq', salt) := by
    rw [hpq_R]; exact hspqr
  have hfind_R : (s_R.st Q).session.receiverChains.findIdx?
      (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
    rw [hrc_R, findIdx_toRecvChain_gen (s_fig8.st Q) ((resolveSim spkKey s).chains Q) h.senderRatchetKey
      hdummy_res]
    exact hfind_res
  have hrk_R : (s_R.st Q).session.rootKey =
      (rootKdf P.C.F (s_fig8.st Q).root (encPt (Dh.dh (ec Q) T_base))).1 := by
    rw [hsim.hst_R Q, expectedGhost_of_inWin_true P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q) T_base hinw hγ]
    rfl
  have hsc_R : (s_R.st Q).session.senderChain =
      some ⟨KeyPair.generate P.C (ec Q),
        ⟨((rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (ec Q) T_base)).2, 0⟩⟩ := by
    rw [hsim.hst_R Q, expectedGhost_of_inWin_true P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q) T_base hinw hγ]
    rfl
  intro rc
  exact receive_newChain_eq_none_of_spurBadSinglePt_false P Dh encPt encT hX Q (s_R.st Q)
    hparty_R hver_R hloc_R hrem_R (s_fig8.st Q).root T_base (ec Q) _ 0 hrk_R hsc_R
    w hlen hw32 h body hparse haddrs pq' salt hspqr_R hfind_R T hT_ne0 hencT hspur_single rc

end CryptoGames.LibsignalSM.Proofs.Refinement
