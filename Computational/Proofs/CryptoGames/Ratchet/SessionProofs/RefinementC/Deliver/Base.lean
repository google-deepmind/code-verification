/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.HelpersC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv

/-!
# Deliver step of the C coupling: base lemmas and early cases

Reduction of `stepSimCEager` on non-stopping `deliver` calls to `simRecvStepC`, along with
state-preserving rejection combinators and the out-of-transit, SPQR-panic, and SPQR-error cases.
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

theorem stepSimCEager_deliver_of_not_stops_core (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (huse' : (simRecvUsesCoin P encT decT k Q w true x.sim && !recvPanicsW P Q w x.1.base) =
      false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim = false)
    (hev : evictStopsC P encT decT k Q w true x = false) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      (let res := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) := by
  change stepSimCEagerDeliver P ℓ Dh encPt encT decT idOf lam qep k Q w x ec = _
  unfold stepSimCEagerDeliver
  simp only [huse', hev, Bool.false_eq_true, ↓reduceIte]
  change (if simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim then _
    else stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inl (.inr (Q, w)))) x) >>= _ = _
  simp only [hstops, Bool.false_eq_true, ↓reduceIte]
  rw [stepSimCNone_deliver_eq, pure_bind]

theorem stepSimCEager_deliver_of_not_stops (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (huse : simRecvUsesCoin P encT decT k Q w true x.sim = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim = false)
    (hev : evictStopsC P encT decT k Q w true x = false := by evict_stops_tac) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      (let res := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) :=
  stepSimCEager_deliver_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [huse, Bool.false_and]) hstops hev

theorem stepSimCEager_deliver_of_not_stops_same_epoch (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hec : ValidEagerCoins x.1.base.mir ec)
    (huse : simRecvUsesCoin P encT decT k Q w true x.sim = false)
    (hstops : simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim = false)
    (res : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ)
    (hres : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x = res)
    (hep : res.2.1.base.mir.epoch = x.1.base.mir.epoch)
    (hev : evictStopsC P encT decT k Q w true x = false := by evict_stops_tac) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      pure (res.1, (res.2, ec)) := by
  rw [stepSimCEager_deliver_of_not_stops P ℓ Dh encPt encT decT idOf lam qep k Q w x ec huse
    hstops hev]
  dsimp only
  rw [hres]
  have hA : inReceiveOnlyEpoch res.2.1.base.mir .A = inReceiveOnlyEpoch x.1.base.mir .A := by simp [inReceiveOnlyEpoch, hep]
  have hB : inReceiveOnlyEpoch res.2.1.base.mir .B = inReceiveOnlyEpoch x.1.base.mir .B := by simp [inReceiveOnlyEpoch, hep]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir res.2.1.base.mir ec hA hB hec, pure_bind]

theorem stepSimCEager_deliver_of_recvPanics (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hec : ValidEagerCoins x.1.base.mir ec)
    (hpanW : recvPanicsW P Q w x.1.base = true)
    (hres : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true x = (some .rejected, x)) :
    stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w)))) x ec =
      pure (some .rejected, (x, ec)) := by
  rw [stepSimCEager_deliver_of_not_stops_core P ℓ Dh encPt encT decT idOf lam qep k Q w x ec
    (by rw [hpanW, Bool.not_true, Bool.and_false])
    (simRecvStops_of_recvPanicsW P ℓ Dh encPt encT decT idOf lam qep k Q w true x.sim hpanW)
    (evictStopsC_of_recvPanicsW P encT decT k Q w true x hpanW)]
  dsimp only
  rw [hres]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir x.1.base.mir ec rfl rfl hec, pure_bind]

theorem closeByStateCK_deliver_reject_of_step (P : Params PQ PQC)
    (Inv : ℕ → PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞) (x₀ : BitVec 256)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))}
    (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstep : ∀ k, stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w))))
      (sC, s_fig8, false) ec = pure (some .rejected, ((sC, s_fig8, false), ec)))
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hR_map := hmeta.inTransit_R_map Q.other w
  rw [htr_mir, Option.map_some] at hR_map
  rcases Option.map_eq_some_iff.mp hR_map with ⟨r_R, hr_R, _⟩
  have hstepR : stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
      (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, s_R)) := by
    rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
    congr 1; funext rc
    rw [hrcv rc]
  exact closeByStateCK_inr_const_rc_same_amb P ℓ Dh encPt encT decT idOf lam qep q δ
    (.inl (.inl (.inr (Q, w)))) E s_R s_R sC sC s_fig8 s_fig8 false false ec ec winBefore
    (some .rejected)
    (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R)
    hstepR (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
    (ih (some .rejected) s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))

/-- Closes a `deliver` step when both R and the C side reject without modifying state. -/
theorem closeByStateCK_deliver_reject_same (P : Params PQ PQC) (Inv : ℕ → PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞) (x₀ : BitVec 256)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))}
    (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false)
    (hres : ∀ k, simRecvStep P ℓ Dh encPt encT decT idOf lam qep k Q w true 0 (sC.base, s_fig8) =
      (some .rejected, (sC.base, s_fig8)))
    (hresC : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, s_fig8, false) =
      (some .rejected, (sC, s_fig8, false)))
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hstep : ∀ k, stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w))))
      (sC, s_fig8, false) ec = pure (some .rejected, ((sC, s_fig8, false), ec)) := fun k =>
    stepSimCEager_deliver_of_not_stops_same_epoch P ℓ Dh encPt encT decT idOf lam qep k Q w
      (sC, s_fig8, false) ec hinv.hsim.hec (huse k)
      (simRecvStops_eq_false_of P ℓ Dh encPt encT decT idOf lam qep k Q w true (sC.base, s_fig8)
        (by rw [hres k]; exact hmeta.hstop))
      _ hresC rfl
      (evictStopsC_of_res_amb P ℓ Dh encPt encT decT idOf lam qep true k Q w true _ _ hresC rfl)
  exact closeByStateCK_deliver_reject_of_step P Inv ℓ Dh encPt encT decT idOf lam qep q r δ x₀
    Q w E s_R sC s_fig8 ec winBefore epExp hinv htr_mir hrcv hstep ih

theorem closeByStateCK_deliver_spqr_panic (P : Params PQ PQC) (Inv : ℕ → PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞) (x₀ : BitVec 256)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))}
    (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = true)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hparty : (s_R.st Q).party = Q := by
    rw [hinv.hsim.hst_R Q]
    exact expectedGhost_party P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
  have hpq : (s_R.st Q).session.pqRatchetState = sC.base.pq Q := by
    rw [hinv.hsim.hst_R Q]
    exact expectedGhost_pqRatchetState P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
  have hpanW : recvPanicsW P Q w sC.base = true :=
    recvPanicsW_eq_true_of P Q w sC.base hlen hparse haddrs hpan
  have hresC : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, s_fig8, false) =
      (some .rejected, (sC, s_fig8, false)) := by
    unfold simRecvStepC simRecvStepCGen
    simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hpan]
  exact closeByStateCK_deliver_reject_of_step P Inv ℓ Dh encPt encT decT idOf lam qep q r δ x₀
    Q w E s_R sC s_fig8 ec winBefore epExp hinv htr_mir
    (fun rc => receive_eq_none_of_spqr_panic P Q (s_R.st Q) hparty w hlen h body hparse
      (by rw [hpq]; exact hpan) rc)
    (fun k => stepSimCEager_deliver_of_recvPanics P ℓ Dh encPt encT decT idOf lam qep k Q w
      (sC, s_fig8, false) ec hinv.hsim.hec hpanW hresC)
    ih

theorem closeByStateCK_deliver_not_inTransit (P : Params PQ PQC) (Inv : ℕ → PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞) (x₀ : BitVec 256)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (htr_mir : sC.base.mir.inTransit Q.other w = none)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have htr_R : s_R.inTransit Q.other w = none :=
    Option.isNone_iff_eq_none.mp (by rw [hmeta.inTransit_R_isNone Q.other w, htr_mir]; rfl)
  have huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false := by
    intro k
    unfold simRecvUsesCoin
    simp [hmeta.hstop, hmeta.hwin_mir, htr_mir]
  have hres : ∀ k, simRecvStep P ℓ Dh encPt encT decT idOf lam qep k Q w true 0 (sC.base, s_fig8) =
      (none, (sC.base, s_fig8)) := by
    intro k
    unfold simRecvStep
    simp [hmeta.hstop, hmeta.hwin_mir, htr_mir]
  have hresC : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, s_fig8, false) =
      (none, (sC, s_fig8, false)) := by
    unfold simRecvStepC simRecvStepCGen
    simp [hmeta.hstop, hmeta.hwin_mir, htr_mir]
  have hstep : ∀ k, stepSimCEager P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inr (Q, w))))
      (sC, s_fig8, false) ec = pure (none, ((sC, s_fig8, false), ec)) := fun k =>
    stepSimCEager_deliver_of_not_stops_same_epoch P ℓ Dh encPt encT decT idOf lam qep k Q w
      (sC, s_fig8, false) ec hinv.hsim.hec (huse k)
      (simRecvStops_eq_false_of P ℓ Dh encPt encT decT idOf lam qep k Q w true (sC.base, s_fig8)
        (by rw [hres k]; exact hmeta.hstop))
      _ hresC rfl
      (evictStopsC_of_res_amb P ℓ Dh encPt encT decT idOf lam qep true k Q w true _ _ hresC rfl)
  exact closeByStateCK_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ
    (.inl (.inl (.inr (Q, w)))) E s_R s_R sC sC s_fig8 s_fig8 false false ec ec winBefore none
    (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R)
    (stepR_deliver_R1Inj_none P ℓ encPt decT encT lam qep Q w s_R hmeta.hwin_R htr_R)
    (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
    (ih none s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))

theorem closeByStateCK_deliver_spqr_error (P : Params PQ PQC) (Inv : ℕ → PQ → Prop)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞) (x₀ : BitVec 256)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))}
    (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {e_pq : Bool}
    (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .error e_pq)
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hparty : (s_R.st Q).party = Q := by
    rw [hinv.hsim.hst_R Q]
    exact expectedGhost_party P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
  have hpq : (s_R.st Q).session.pqRatchetState = sC.base.pq Q := by
    rw [hinv.hsim.hst_R Q]
    exact expectedGhost_pqRatchetState P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
  refine closeByStateCK_deliver_reject_same P Inv ℓ Dh encPt encT decT idOf lam qep q r δ x₀ Q w
    E s_R sC s_fig8 ec winBefore epExp hinv htr_mir
    (fun rc => receive_eq_none_of_spqr_error P Q (s_R.st Q) hparty w hlen h body hparse e_pq
      (by rw [hpq]; exact hspqr) rc)
    (fun k => by
      unfold simRecvUsesCoin
      simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan])
    (fun k => by
      unfold simRecvStep
      simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan])
    (by
      unfold simRecvStepC simRecvStepCGen
      simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan])
    ih

theorem deliver_onAnswerPure_stopped {ℓ : ℕ} (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SimState PQ Pt ℓ) :
    (onAnswerPure qep Q w isDel ci? T pq' res s).2.stopped = s.stopped := by
  unfold onAnswerPure onAcceptPure
  cases res with
  | none => rfl
  | some r =>
    cases r with
    | rejected => rfl
    | accepted t i pm =>
      dsimp only
      split
      · cases s.mir.inTransit Q.other w <;> rfl
      · split <;> [rfl; (split <;> rfl)]

theorem deliver_deliverPure_of_receive_none {Key : Type}
    (sm : SMScheme Key (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (Q : Party)
    (c : Fig8C Pt) (s : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hrcv : sm.receive (s.st Q) c = none) :
    ∃ a, (a = none ∨ a = some .rejected) ∧ deliverPure sm SM.Config.h1 Q c s = (a, s) := by
  unfold deliverPure
  by_cases hw : s.win = true
  · exact ⟨none, Or.inl rfl, by simp [hw]⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit Q.other c with
    | none => exact ⟨none, Or.inl rfl, rfl⟩
    | some r => exact ⟨some .rejected, Or.inr rfl, by simp [hrcv, SM.Config.h1]⟩

theorem deliver_srk_ne_spkKey {ℓ : ℕ} (P : Params PQ PQC) (Inv : PQ → Prop)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (qep q r : ℕ) (x₀ : BitVec 256)
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {t : ℕ} (ht1 : 1 ≤ t)
    (ht_le : t ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B)) :
    encT (Dh.dh (epExp t) Dh.base) ≠ encT (Dh.dh x₀ Dh.base) := by
  intro heq
  have hdh : Dh.dh (epExp t) Dh.base = Dh.dh (epExp 0) Dh.base := by
    rw [hsim.hepExp0]; exact hinj heq
  have ht0 : t = 0 := hsim.hcoll t 0 ht_le (Nat.zero_le _) hdh
  omega

theorem deliver_newChain_toGhost_none_and_pos (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : List (BitVec 8)) (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hinw : inReceiveOnlyEpoch s.mir Q = false)
    (hQ_recv : Q.sendsIn (s.mir.epoch Q + 1) = false)
    {t_hon : ℕ} (ht1 : 1 ≤ t_hon)
    (ht_le : t_hon ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B))
    (hsrk : h.senderRatchetKey = encT (Dh.dh (epExp t_hon) Dh.base))
    (hjump : ¬ 25000 < h.counter.toNat + 1 - 1)
    (hi32 : h.counter.toNat + 1 < 2 ^ 32) :
    let T := Dh.dh (epExp t_hon) Dh.base
    let c' : Fig8C Pt := ((s.mir.epoch Q + 1, some T),
      (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
    ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' = none →
      ∀ rc, P.receive (s_R.st Q) w rc = none) ∧
    (∀ st' t' i' pub m,
      (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' = some (st', t', i', pub, m) →
      t' = s.mir.epoch Q + 1 ∧ i' = h.counter.toNat + 1) := by
  intro T c'
  letI : DecidableEq PQ := Classical.decEq PQ
  let spkKey := encT (Dh.dh x₀ Dh.base)
  let i := h.counter.toNat + 1
  let t := s.mir.epoch Q + 1
  have hM := libX25519Rel_model hX
  have hT_ne0 : T ≠ 0 := hM.dh_ne_zero (epExp t_hon) Dh.base hM.base_ne_zero
  have hst_R_Q : s_R.st Q = toGhost P (resolveSim spkKey s) Q (s_fig8.st Q) := by
    rw [hsim.hst_R Q]; simp [expectedGhost, hinw, spkKey]
  rcases hsim.hspur Q with ⟨rk_base, T_base, _, hspur_notinw, _⟩
  rcases hspur_notinw hinw with ⟨hγ_Q, _, v_prev, hvS_Q, _⟩
  have hmir_ep_tcur : (resolveSim spkKey s).mir.epoch Q = (s_fig8.st Q).tcur := (hsim.htcur Q).symm
  have hrecv_tcur : Q.sendsIn ((s_fig8.st Q).tcur + 1) = false := by rw [hsim.htcur Q]; exact hQ_recv
  have hsrk_ne_spk : h.senderRatchetKey ≠ spkKey :=
    hsrk ▸ deliver_srk_ne_spkKey P Inv Dh encPt encT hinj qep q r x₀ hsim ht1 ht_le
  have hfind_res : ((resolveSim spkKey s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
    rw [resolveSim_findIdx_eq_of_ne spkKey s Q h.senderRatchetKey hsrk_ne_spk]; exact hfind
  have hdummy_res : ∀ g' ∈ (resolveSim spkKey s).chains Q, g'.key = none → h.senderRatchetKey ≠ dummyKey := by
    intro _ _ _; rw [hsrk]; exact hdum _
  have hchains_ep_res : ∀ g' ∈ (resolveSim spkKey s).chains Q, g'.epoch ≠ (s_fig8.st Q).tcur + 1 := by
    intro g' hg'
    have hmem_ep : g'.epoch ∈ (s.chains Q).map (·.epoch) := by
      rw [← resolveSim_chains_map_epoch spkKey s Q]; exact List.mem_map_of_mem hg'
    rw [List.mem_map] at hmem_ep
    rcases hmem_ep with ⟨g₀, hg₀, hgep⟩
    have hg₀_le := (hsim.hchains_sync Q g₀ hg₀).1
    rw [hsim.htcur Q, ← hgep]; omega
  let mir' := s.mir.accept Q () ⟨Q.other, (s_fig8.st Q).tcur + 1, i⟩
  have hmir'_ep_tcur : mir'.epoch Q = (s_fig8.st Q).tcur + 1 := by
    dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hsim.htcur Q, Nat.max_eq_right (Nat.le_succ _)]
  have hc'_tcur : (((s_fig8.st Q).tcur + 1, some T), i,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)) = c' := by
    dsimp only [c']; rw [hsim.htcur Q]
  have hnew := receive_newChain_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam hX hid
    (resolveSim spkKey s) Q (s_fig8.st Q) (hsim.hst_id Q) hmir_ep_tcur hrecv_tcur
    (epExp (s.mir.epoch Q)) hγ_Q v_prev hvS_Q w hlen h body hparse haddrs
    pq' salt hspqr hpan hfind_res hdummy_res hchains_ep_res T hT_ne0 hsrk.symm
    mir' hmir'_ep_tcur
  dsimp only at hnew
  rw [hc'_tcur, hsim.htcur Q] at hnew
  have hrej_false : (⟨some h.senderRatchetKey, t, 0, []⟩ : GhostChain).rejects i = false := by
    rw [g_init_rejects_eq (some h.senderRatchetKey) t i (by dsimp only [i]; omega) (by dsimp only [i]; omega)]
    exact decide_eq_false hjump
  refine ⟨fun hfig rc => ?_, fun st' t' i' pub m hfig => ?_⟩
  · rw [hst_R_Q]; have h2 := (hnew rc).2 hrej_false; rw [hfig] at h2; exact h2
  · have h2 := (hnew 0).2 hrej_false; rw [hfig] at h2; exact ⟨h2.1, h2.2.1⟩

theorem deliver_fwdPure_eq_injectPure_and_guard (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hsim : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (c' : Fig8C Pt) (hsafe : s.mir.safeInj 3 = true)
    (hc'_not_hon : ∀ wc ∈ s.honest, wc.2 ≠ c') :
    let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    (∀ s₁ : SimState PQ Pt ℓ, s₁.honest = s.honest →
      fwdPure sm 3 (qep + 1) SM.Config.h1 s₁ Q c' s_fig8 =
        injectPure sm 3 (qep + 1) SM.Config.h1 Q c' s_fig8) ∧
    ((s_fig8.win || (s_fig8.inTransit Q.other c').isSome || !s_fig8.safeInj 3) = false) := by
  intro sm
  refine ⟨fun s₁ hs₁ => ?_, ?_⟩
  · unfold fwdPure
    have hany : s₁.honest.any (fun wc => decide (wc.2 = c') && (s₁.mir.inTransit Q.other wc.1).isSome) = false := by
      rw [hs₁, List.any_eq_false]; intro wc hwc; simp [hc'_not_hon wc hwc]
    rw [hany]; rfl
  · have htr : (s_fig8.inTransit Q.other c').isSome = false := by
      rw [Bool.eq_false_iff]; intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨r_f, hr_f⟩
      have hpred_f := List.find?_some hr_f
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred_f
      exact hc'_not_hon (LibsignalSim.toWire r_f.ct, r_f.ct)
        (hsim.htrans_hon r_f (List.mem_of_find?_eq_some hr_f)).1 hpred_f.2
    rw [hsim.hmeta.hwin_fig8, htr, hsim.hmeta.safeInj_fig8 3, hsafe]; rfl

theorem closeByStateCK_deliver_known_resync_or_probe_core (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (δ : ℝ≥0∞)
    (Q : Party) (w : List (BitVec 8))
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ))))
    (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))}
    (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (c : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest) (hc_sender : Party.senderOf c.1.1 = Q.other)
    (hhonC : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) =
      some c)
    (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt}
    (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    {ci : ℕ}
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    (hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false)
    (hsalt : c.2.2.2 ≠ effectiveHkdfSalt32 salt)
    (hsafe : sC.base.mir.safeInj 3 = false)
    (hcase :
      predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (fs := lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c
        (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt) = none ∨
      ∃ ev,
        predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
          (fs := lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c
          (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt) = some ev ∧
        (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q)
          (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt) = none ∧
        ∀ x, ev = some x → (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c = none)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore'
        epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl'
        ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  have htr_none : (sC.base.mir.inTransit Q.other w).isNone = false := by rw [htr_mir]; rfl
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hinv.hsim.hhon (w, c) hc_mem).1
    hparse with ⟨_, hsrk, hctr, hc_raw⟩
  rcases getElem?_of_findIdx_ghost (sC.base.chains Q) h.senderRatchetKey ci hfind with
    ⟨g, hg_elem, hg_key⟩
  have hg_getD : (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩ = g := by simp [List.getD, hg_elem]
  have hrej_g : g.rejects (h.counter.toNat + 1) = false := by rw [← hg_getD]; exact hrej
  rcases hinv.hsim.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, _, hg_key_sync, _⟩
  have hg_none : g.key.isNone = false := by rw [hg_key]; rfl
  simp only [hg_none, Bool.false_eq_true, ↓reduceIte, hg_key] at hg_key_sync
  have hdh : Dh.dh (epExp g.epoch) Dh.base = Dh.dh (epExp c.1.1) Dh.base :=
    hinj ((Option.some.inj hg_key_sync).symm.trans hsrk)
  have hle_g : g.epoch ≤ max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B) := by
    have h1 : g.epoch ≤ maxActiveEp sC.base.mir Q := by
      refine le_trans hg_ep_le ?_; unfold maxActiveEp; omega
    cases Q <;> [exact le_trans h1 (le_max_left _ _); exact le_trans h1 (le_max_right _ _)]
  have hg_ep : g.epoch = c.1.1 :=
    hinv.hsim.hcoll g.epoch c.1.1 hle_g (hinv.hsim.hhon (w, c) hc_mem).2.1 hdh
  have hT_dec : decT h.senderRatchetKey = some (Dh.dh (epExp c.1.1) Dh.base) := by rw [hsrk, hdec]
  have hT : ((decT h.senderRatchetKey).map encT).getD dummyKey = h.senderRatchetKey := by
    rw [hT_dec, Option.map_some, Option.getD_some, hsrk]
  let c' : Fig8C Pt := (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt)
  have hc'_eq : ((g.epoch, decT h.senderRatchetKey), (h.counter.toNat + 1,
      ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) = c' := by
    have h1 : c.1 = (c.1.1, some (Dh.dh (epExp c.1.1) Dh.base)) := congrArg (·.1) hc_raw
    have h3 : c.2.2.1 = (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))) :=
      congrArg (·.2.2.1) hc_raw
    dsimp only [c']; rw [hg_ep, hT_dec, hctr, h3, ← h1]
  have hc_ne_dec : decide (c ≠ c') = true :=
    decide_eq_true (fun heq => hsalt (congrArg (·.2.2.2) heq))
  have huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false :=
    fun k => simRecvUsesCoin_of_honestC_some P encT decT k Q w true (sC.base, s_fig8) c hhonC hc_sender
  have hstops : ∀ k, simRecvStops P ℓ Dh encPt encT decT idOf lam qep k Q w true (sC.base, s_fig8) = false := by
    intro k
    refine simRecvStops_eq_false_of P ℓ Dh encPt encT decT idOf lam qep k Q w true (sC.base, s_fig8) ?_
    unfold simRecvStep
    simp only [hmeta.hstop, hmeta.hwin_mir, htr_none, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, Bool.not_true, Bool.false_and, hlen, hparse, haddrs, hspqr, hpan, hfind,
      hg_getD, hrej_g, deliver_onAnswerPure_stopped]
  have hclose_none : ∀ (hfig' : fig.receive (s_fig8.st Q) c' = none)
      (hresC : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, s_fig8, false) =
        (some .rejected, (sC, s_fig8, false))),
      CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
        s_R sC s_fig8 false ec winBefore := by
    intro hfig' hresC
    have hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none := fun rc => by
      have h2 := (receive_knownChain_expectedGhost_eqC P (InvB Inv q r) ℓ Dh encPt encT hinj idOf lam
        hid qep q r x₀ s_R sC.base s_fig8 ec winBefore epExp hinv.hsim Q w hlen h body hparse haddrs
        pq' salt hspqr hpan ci hfind (decT h.senderRatchetKey) hT sC.base.mir rfl rfl rc).2 hrej
      dsimp only at h2
      rw [hg_getD, hc'_eq, hfig'] at h2
      exact h2
    exact closeByStateCK_deliver_reject_of_step P Inv ℓ Dh encPt encT decT idOf lam qep q r δ x₀ Q w
      E s_R sC s_fig8 ec winBefore epExp hinv htr_mir hrcv
      (fun k => stepSimCEager_deliver_of_not_stops_same_epoch P ℓ Dh encPt encT decT idOf lam qep k Q w
        (sC, s_fig8, false) ec hinv.hsim.hec (huse k) (hstops k) _ hresC rfl)
      ih
  rcases hcase with heval | ⟨ev, heval, hfig', hfig⟩
  · have heval' : predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (fs := lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c c' = none := heval
    have hresC : simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, s_fig8, false) =
        (some .rejected, (sC, s_fig8, (fig.receive (s_fig8.st Q) c').isSome)) := by
      unfold simRecvStepC simRecvStepCGen
      simp only [hmeta.hstop, hmeta.hwin_mir, htr_none, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.not_true, Bool.false_and, Bool.not_false, hlen, hparse, haddrs,
        hspqr, hpan, hfind, hhonC, hsalt, hg_getD, hrej_g, hc'_eq]
      unfold fwdCPure
      simp only [hc_ne_dec, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, heval', Bool.false_or]
      rfl
    cases hfig_c' : fig.receive (s_fig8.st Q) c' with
    | some v =>
      refine closeByStateCK_inr_of_fl_step P ℓ Dh encPt encT decT idOf lam qep q δ
        (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore ?_
      intro z hz
      have hstep := stepSimCEager_deliver_of_not_stops_same_epoch P ℓ Dh encPt encT decT idOf lam qep none Q w
        (sC, s_fig8, false) ec hinv.hsim.hec (huse none) (hstops none) _ hresC rfl
      rw [hstep, hfig_c', Option.isSome_some, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    | none => exact hclose_none hfig_c' (by simpa [hfig_c'] using hresC)
  · have heval' : predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (fs := lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c c' = some ev := heval
    refine hclose_none hfig' ?_
    unfold simRecvStepC simRecvStepCGen
    simp only [hmeta.hstop, hmeta.hwin_mir, htr_none, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.not_false, hlen, hparse, haddrs,
      hspqr, hpan, hfind, hhonC, hsalt, hg_getD, hrej_g, hc'_eq]
    unfold fwdCPure
    simp only [hc_ne_dec, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, heval']
    rcases ev with _ | x
    · rfl
    · rcases deliver_deliverPure_of_receive_none fig Q c s_fig8 (hfig x rfl) with ⟨a, ha, hz⟩
      rw [hz]; rcases ha with rfl | rfl <;> rfl

end CryptoGames.LibsignalSM.Proofs.Refinement
