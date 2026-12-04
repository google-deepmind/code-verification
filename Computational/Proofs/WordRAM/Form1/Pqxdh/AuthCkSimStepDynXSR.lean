/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSend -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvF -- proof-setup: allow-public-import

/-!
# Kind-`0` send/recv-arm cap-free per-step `exactX` bound for `canonAuCkR.handle`
(`AuthCkSimStepDynXSR`, `#17 PQ-AU-SIM-ck`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only). Re-exports the loop
caps, fuel polynomials, and per-arm `evalCompDXG` certificates from `AuthCkSimStepDynXSRDefs`,
`AuthCkSimStepDynXSend`, `AuthCkSimStepDynXRecvT`, and `AuthCkSimStepDynXRecvF`, and assembles
`canonAuCk_handle_exactX_sr_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSR

open _root_.ReductionDsl (pqAtomicOps)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindHandleC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly.eval evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (FuelPoly.eval_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (BShpOK.mono authQ_bshpOK
  dynX_le_of_certPoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (CkDynStInv auCkOpH auCkOpH_ok
  auCkRawAns auCkRawCH auCkRawCH_ok auCkRawTightSiteD canonAuCk_handle_exactX_le_rawDynX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (ckRecvArmC ckSendArmC
  dynX_dispatch_4 dynX_dispatch_5 dynX_dispatch_6 dynX_dispatch_7 prfCkKindHandleC_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs (ckArmEnvShpQ ckArmEnvShpS
  ckRecvArmQ ckRecvArm_caps ckRecvCaps_ok ckRecvPolyB ckRecvTags ckSendArm_caps ckSendCaps_ok
  ckSendTags)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSend (ckSendArm_cert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvT (ckRecvArmQ_cert_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvF (ckRecvArmQ_cert_false)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs (ckRecvPoly ckRecvPolyT
  ckSendPoly)

theorem ckRecvArmQ_cert (S : Setup) (F : AuthKindFuels) :
    ∀ opk : Bool,
      (evalCompDXG auCkOpH auCkRawCH (ckRecvTags opk) (ckArmEnvShpQ authRecvQAtomicTy)
        (canonAuthPrimC tightWidths (ckRecvArmQ S F opk))).map (·.1) = some (ckRecvPolyB opk)
  | true => ckRecvArmQ_cert_true S F
  | false => ckRecvArmQ_cert_false S F

theorem ckRecvArm_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (evalCompDXG auCkOpH auCkRawCH (ckRecvTags opk) (ckArmEnvShpS S authRecvQAtomicTy)
      (canonAuthPrimC tightWidths (ckRecvArmC S F opk))).map (·.1) = some (ckRecvPolyB opk) :=
  ckRecvArmQ_cert S F opk

/-! ## §3. Dispatch descents to the send/recv arms -/

section Descent

variable (A : AnsPred pqAuthPrimIface) (W : SiteD pqAtomicOps pqAuthPrimIface)
  (S : Setup) (b : QueryBudget) (s : CkStTy.denote)

theorem dynX_ckHandle_sendOPK (x : authSendQAtomicTy.denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckSendArmC S (AuthKindFuels.ofBudget S b) true))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_4 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_sendNoOPK (x : authSendQAtomicTy.denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckSendArmC S (AuthKindFuels.ofBudget S b) false))
        (.cons x (.cons s
          (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_5 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_recvOPK (x : authRecvQAtomicTy.denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))
          .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRecvArmC S (AuthKindFuels.ofBudget S b) true))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl x))))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_6 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

theorem dynX_ckHandle_recvNoOPK (x : authRecvQAtomicTy.denote) :
    dynX A W (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl x)))))))) .nil)) =
      dynX A W (canonAuthPrimC tightWidths (ckRecvArmC S (AuthKindFuels.ofBudget S b) false))
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl x)))))))) .nil))) := by
  show dynX A W (canonAuthPrimC tightWidths (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  rw [prfCkKindHandleC_eq]
  exact dynX_dispatch_7 A W _ _ _ _ _ _ _ _ _ _ _ _ s .nil x

end Descent

/-! ## §4. Send/recv-arm per-step bounds -/

/-- The two send (kind-`0`) queries. -/
@[expose] def IsSendAuthQ {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ => True
  | _ => False

/-- The two recv (kind-`0`) queries. -/
@[expose] def IsRecvAuthQ {S : Setup} : AuthQuery S → Prop
  | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => True
  | _ => False

/-- The four send/recv (kind-`0`) queries. -/
@[expose] def IsSRAuthQ {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => True
  | _ => False

/-- **Send-arm per-step bound, cap-free** (only the `64 ≤ w ≤ 192` frame). -/
theorem canonAuCk_handle_exactX_send_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S) (ht : IsSendAuthQ t)
    (hs : CkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      ckSendPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq := by
  have hQ := BShpOK.mono hq _ _ _ (authQ_bshpOK S t)
  have hOK := auCkOpH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq hw
  have hCH := auCkRawCH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq
    (pos64 hw) hw2
  refine (canonAuCk_handle_exactX_le_rawDynX S b (pos64 hw) _).trans ?_
  cases t with
  | sendOPK u i bu m0 m1 =>
      obtain ⟨x, hx⟩ : ∃ x, (authCodec S).qenc (.sendOPK u i bu m0 m1) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) := ⟨_, rfl⟩
      rw [hx] at hQ ⊢
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        (canonAuthPrimC tightWidths (ckSendArmC S (AuthKindFuels.ofBudget S b) true))
        ckSendTags (ckArmEnvShpS S authSendQAtomicTy) ckSendPoly
        (ckSendArm_cert S (AuthKindFuels.ofBudget S b) true)
        (by rw [ckSendArm_caps]; exact ckSendCaps_ok _ _ _)
      refine (le_of_eq (dynX_ckHandle_sendOPK _ _ S b s x)).trans ?_
      exact h _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
  | sendNoOPK u i bu m0 m1 =>
      obtain ⟨x, hx⟩ : ∃ x, (authCodec S).qenc (.sendNoOPK u i bu m0 m1) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) := ⟨_, rfl⟩
      rw [hx] at hQ ⊢
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        (canonAuthPrimC tightWidths (ckSendArmC S (AuthKindFuels.ofBudget S b) false))
        ckSendTags (ckArmEnvShpS S authSendQAtomicTy) ckSendPoly
        (ckSendArm_cert S (AuthKindFuels.ofBudget S b) false)
        (by rw [ckSendArm_caps]; exact ckSendCaps_ok _ _ _)
      refine (le_of_eq (dynX_ckHandle_sendNoOPK _ _ S b s x)).trans ?_
      exact h _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
  | _ => exact (show False from ht).elim

/-- **Recv-arm per-step bound, cap-free** (only the `64 ≤ w ≤ 192` frame). -/
theorem canonAuCk_handle_exactX_recv_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S) (ht : IsRecvAuthQ t)
    (hs : CkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      ckRecvPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq := by
  have hQ := BShpOK.mono hq _ _ _ (authQ_bshpOK S t)
  have hOK := auCkOpH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq hw
  have hCH := auCkRawCH_ok (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq
    (pos64 hw) hw2
  refine (canonAuCk_handle_exactX_le_rawDynX S b (pos64 hw) _).trans ?_
  cases t with
  | recvOPK k j o msg =>
      obtain ⟨x, hx⟩ : ∃ x, (authCodec S).qenc (.recvOPK k j o msg) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) := ⟨_, rfl⟩
      rw [hx] at hQ ⊢
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        (canonAuthPrimC tightWidths (ckRecvArmC S (AuthKindFuels.ofBudget S b) true))
        (ckRecvTags true) (ckArmEnvShpS S authRecvQAtomicTy) (ckRecvPolyB true)
        (ckRecvArm_cert S (AuthKindFuels.ofBudget S b) true)
        (by rw [ckRecvArm_caps]; exact ckRecvCaps_ok _ _ _ true)
      refine (le_of_eq (dynX_ckHandle_recvOPK _ _ S b s x)).trans ?_
      exact h _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl,
        hs, hQ, trivial⟩
  | recvNoOPK k j l msg =>
      obtain ⟨x, hx⟩ : ∃ x, (authCodec S).qenc (.recvNoOPK k j l msg) =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) :=
        ⟨_, rfl⟩
      rw [hx] at hQ ⊢
      have h := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) _ _ _ hOK hCH
        (canonAuthPrimC tightWidths (ckRecvArmC S (AuthKindFuels.ofBudget S b) false))
        (ckRecvTags false) (ckArmEnvShpS S authRecvQAtomicTy) (ckRecvPolyB false)
        (ckRecvArm_cert S (AuthKindFuels.ofBudget S b) false)
        (by rw [ckRecvArm_caps]; exact ckRecvCaps_ok _ _ _ false)
      refine (le_of_eq (dynX_ckHandle_recvNoOPK _ _ S b s x)).trans ?_
      refine (h (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl x)))))))) .nil)))
        ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.1 _ rfl, hs, hQ, trivial⟩).trans ?_
      exact FuelPoly.eval_mono _ _ _
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | _ => exact (show False from ht).elim

/-- **Send/recv-arm per-step bound, cap-free**: the max of the two per-kind evaluations
(not the coefficient-wise max polynomial, which would overshoot the `ckXS` budget). -/
theorem canonAuCk_handle_exactX_sr_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S) (ht : IsSRAuthQ t)
    (hs : CkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (ckSendPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
        (ckRecvPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq) := by
  cases t with
  | sendOPK a1 a2 a3 a4 a5 =>
      exact (canonAuCk_handle_exactX_send_le S b hw hw2 (.sendOPK a1 a2 a3 a4 a5) trivial hs hq).trans
        (le_max_left _ _)
  | sendNoOPK a1 a2 a3 a4 a5 =>
      exact (canonAuCk_handle_exactX_send_le S b hw hw2 (.sendNoOPK a1 a2 a3 a4 a5) trivial hs hq).trans
        (le_max_left _ _)
  | recvOPK a1 a2 a3 a4 =>
      exact (canonAuCk_handle_exactX_recv_le S b hw hw2 (.recvOPK a1 a2 a3 a4) trivial hs hq).trans
        (le_max_right _ _)
  | recvNoOPK a1 a2 a3 a4 =>
      exact (canonAuCk_handle_exactX_recv_le S b hw hw2 (.recvNoOPK a1 a2 a3 a4) trivial hs hq).trans
        (le_max_right _ _)
  | _ => exact (show False from ht).elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSR
