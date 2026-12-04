/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0Step  -- proof-setup: allow-public-import E0SendArmCert appears in the public statement of e0SendArm_cert
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
import Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0SendGs
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
import Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step

/-!
# `Session/SpkEpoch0SendArm`

**Not trusted.** Send/challenge-arm certificate `E0SendArmCert` (S2) for ledger leaf #25
(`epoch0Red`): assembles the lifted `preSendE2EC` / `postSendE2EC` gs halves
(`Session/SpkEpoch0SendGs`) and the KemFail tracker send step `ok_stepKemFailSendAtomicC`
(`Session/SpkEpoch0SendKem`) along `sendOrChallTrackC`, including the honest-wire append.

* `e0SendB ℓ = 16384 ℓ + 7 · 2^36` is the per-call budget (n-free, q-free);
* `e0SendB_le_XS`: it fits the common step budget `spkSessXS ℓ q n` once `1 ≤ q`, `ℓ < 10^6`;
* `e0SendArm_cert`: `E0SendArmCert … n q qep (e0SendB ℓ)` for `q, qep < 2^39`, `ℓ < 10^6`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (Comp Env Expr Ty atomicSessionOps atomicSig coinOnlyIface)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXS)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK ok_bind ok_caseOpt ok_ite
  ok_pairE ok_postQ ok_pureE ok_trivE exprFitsW_of_trivFits)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0KemTrFit E0RespFit E0StFit
  E0TrackFit e0Blob e0Ctx e0Grow)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (E0SendArmCert e0_ok_call1C)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0KemTrFit_of_trackFit)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendGs (e0PreSendA e0PostSendA
  ok_preSendE2EA ok_postSendE2EA)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (stepKemFailSendAtomicC)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem (ok_stepKemFailSendAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (epoch0HaltedStTy
  kemSessionTrackT sendOrChallTrackC sendReqATy smRATy)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

/-! ## Tracker-fit bookkeeping for the send arm -/

section SendFit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem e0KemTrFit_mono {N N' : ℕ} (hN : N ≤ N')
    {t : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote} (h : E0KemTrFit ℓ w Pt N t) : E0KemTrFit ℓ w Pt N' t := by
  obtain ⟨hv, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hv, h1.trans hN, h2, h3, h4, fun i => (h5 i).trans hN, fun i => (h6 i).trans hN⟩

/-- Replacing the KemFail tracker (honest wires unchanged) and raising the cap. -/
theorem e0TrackFit_swap {N N' : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    {k : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N' k) (hN : N ≤ N') :
    E0TrackFit ℓ Pt w N' (k, tr.2) := by
  obtain ⟨hv, -, h2, -, -, -, h6, -, -⟩ := h
  obtain ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  exact ⟨⟨hkv, hv.2⟩, hk1, h2.trans hN, hk2, hk3, hk4, h6, hk5, hk6⟩

/-- Replacing the KemFail tracker and appending one honest wire. -/
theorem e0TrackFit_cons {N N' : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    {k : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote} {ct : (atomicSig ℓ Pt).den (.bytes 32)} {b : Bool}
    (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N' k) (hN : N + 1 ≤ N')
    (hct : Fits w (aEnc ℓ Pt (.bytes 32) ct).length)
    (hblob : (aEnc ℓ Pt (.bytes 32) ct).length ≤ e0Blob ℓ)
    (hlen : Fits w (tr.2.length + 1)) :
    E0TrackFit ℓ Pt w N' (k, (ct, b) :: tr.2) := by
  obtain ⟨hv, -, h2, -, -, -, h6, -, -⟩ := h
  obtain ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  refine ⟨⟨hkv, hlen, ?_⟩, hk1, ?_, hk2, hk3, hk4, ?_, hk5, hk6⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hct, trivial⟩
    · exact hv.2.2 x hx
  · simp only [List.length_cons]; omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hblob
    · exact h6 x hx

end SendFit

/-! ## Send-arm certificate -/

section SendArm

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (MainSecurity.BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ctx0" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- Per-call budget of the send/challenge arm: one `draw512` (pre-send), one KemFail tracker
send step (`2^36`), one `drSendC` (`16384 ℓ + 5 · 2^36`), with slack. -/
abbrev e0SendB : ℕ := 16384 * ℓ + 7 * 2 ^ 36

/-- Send-arm budget is within the common step budget `spkSessXS` once `1 ≤ q`. -/
theorem e0SendB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    e0SendB ℓ ≤ spkSessXS ℓ q n := by
  unfold e0SendB spkSessXS; omega

variable (q qep : ℕ)

/-- **S2 send/challenge-arm certificate** for leaf #25 (no residual hypotheses). -/
theorem e0SendArm_cert {n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6) :
    E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep
      (e0SendB ℓ) := by
  intro e N hN he Γ P stE reqE hst hreq hP
  have hw64 := (ctx0).hw64
  have hw192 := (ctx0).hw192
  have hG : e0Grow = 4 := rfl
  dsimp only [sendOrChallTrackC]
  refine ok_bind ctx0
    (Qa := fun _ (v : (Ty.prod (epoch0HaltedStTy ℓ Pt) (sendReqATy ℓ Pt)).denote) =>
      E0StFit ℓ Pt w e N v.1)
    (Bc := 0 + 0) (Bk := e0SendB ℓ)
    (ok_postQ ctx0 (ok_pairE ctx0 _ _
      (ok_trivE ctx0 stE hst (B := 0) (Q := fun _ s => E0StFit ℓ Pt w e N s)
        fun ρ hp _ => (hP ρ hp).1)
      (ok_trivE ctx0 reqE hreq (B := 0) (Q := fun _ _ => True) fun _ _ _ => trivial))
      (fun _ _ _ h => h.1) le_rfl) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ out => ∀ v, out = some v → _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt e (N + 1) v.1)
    (Bc := 0 + 6) (Bk := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36)) ?_ ?_ (by simp only [e0SendB]; omega)
  · exact e0_ok_call1C ctx0 (e0PreSendA ℓ Pt C K Dh encPt encT decT lam qep) _
      (Pa := fun v => _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt e N v.1)
      (Qc := fun _ out => ∀ v, out = some v →
        _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt e (N + 1) v.1)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨v, ρ0⟩
        exact hp.2.1)
      (ok_preSendE2EA ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hqep hN he)
      (fun _ _ _ _ _ h => h)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.PlainT
        CryptoVerification.E2E.Costed.BV512))).denote) => _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt e (N + 1) x.1)
    (Be := 0) (Bbody := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36)) ?_ ?_ ?_ (by omega)
  · refine ok_trivE ctx0 _ rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨o, _ | ⟨v, ρ0⟩⟩
    cases o with
    | none => trivial
    | some x => exact hp.2 x rfl
  · -- pre-send refused: no wire, state unchanged
    refine ok_trivE ctx0 _ rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨o, _ | ⟨v, ρ0⟩⟩
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hp.1.1.2.mono (by omega) (by omega)⟩
  refine ok_bind ctx0
    (Qa := fun _ (y : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.kemTrackT ℓ Pt).denote ×
        (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.kemTrackT ℓ Pt).denote) =>
      E0KemTrFit ℓ w Pt (N + 1) y.1 ∧ E0KemTrFit ℓ w Pt (N + 1) y.2)
    (Bc := 0 + 0 + 0 + 2 ^ 36) (Bk := 0 + (0 + (16384 * ℓ + 5 * 2 ^ 36) + 0)) ?_ ?_ (by omega)
  · exact ok_stepKemFailSendAtomicC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      q N _ _ _ (by omega) hN
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨x, _ | ⟨o, _ | ⟨v, ρ0⟩⟩⟩
        exact e0KemTrFit_of_trackFit hp.1.1.2.2)
      (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0 + (0 + (16384 * ℓ + 5 * 2 ^ 36) + 0))
    (ok_trivE ctx0 _ rfl fun _ _ _ => by split <;> trivial) ?_ ?_ (by omega)
  · -- tracker already holds a candidate: no wire, tracker replaced
    refine ok_trivE ctx0 _ rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨y, _ | ⟨x, _ | ⟨o, _ | ⟨v, ρ0⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨-, hst⟩, -⟩, -⟩, -, hk2⟩, -⟩ := hp
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hst.1.mono (by omega) (by omega),
      e0TrackFit_swap hst.2 (e0KemTrFit_mono (by omega) hk2) (by omega)⟩
  refine ok_bind ctx0
    (Qa := fun _ (out : (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
        (e2eGsTy ℓ))).denote) => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
      _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
    (Bc := 0 + (16384 * ℓ + 5 * 2 ^ 36)) (Bk := 0) ?_ ?_ (by omega)
  · exact e0_ok_call1C ctx0 (e0PostSendA ℓ Pt C K Dh encPt encT decT lam q) _
      (Pa := fun a => _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt e (N + 1) a.1)
      (Qc := fun _ (out : (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
        (e2eGsTy ℓ))).denote) => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        _root_.Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨y, _ | ⟨x, _ | ⟨o, _ | ⟨v, ρ0⟩⟩⟩⟩
        exact hp.1.1.2)
      (ok_postSendE2EA ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hN he)
      (fun _ _ _ _ _ h => h)
  · -- fresh send: emit the wire, append it to the honest-wire list
    refine ok_pureE ctx0 _ rfl rfl fun ρ hp hρ => ?_
    rcases ρ with _ | ⟨out, _ | ⟨y, _ | ⟨x, _ | ⟨o, _ | ⟨v, ρ0⟩⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨-, hst⟩, -⟩, -⟩, hk1, -⟩, -⟩, hct, hgs⟩ := hp
    have hlenN : v.1.2.2.length ≤ N := hst.2.2.2.1
    have hctV : Fits w (aEnc ℓ Pt (.bytes 32) out.1).length := hρ.1.1
    have hraw := aEnc_bytes_length ℓ Pt 32 out.1
    have hct' : (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 := hct
    refine ⟨⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _,
      exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _,
      exprFitsW_of_trivFits hw64 _ _ rfl _,
      fits_le40 hw64 ((Nat.add_le_add_right hlenN 1).trans (by omega))⟩, le_of_eq rfl, ?_, hgs,
      e0TrackFit_cons hst.2 (e0KemTrFit_mono (by omega) hk1) (by omega) hctV
        (le_trans hct (by simp only [e0Blob]; omega))
        (fits_le40 hw64 ((Nat.add_le_add_right hlenN 1).trans (by omega)))⟩
    intro t
    refine smRBits_length_le_spkSessRespCap hw192 t _ ⟨hctV, trivial, trivial⟩ ?_
      (by intro _ h; cases h)
    intro wire hw
    have hwl : wire.length = out.1.length := by rw [← Option.some.inj hw]; rfl
    omega

end SendArm

end Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm
