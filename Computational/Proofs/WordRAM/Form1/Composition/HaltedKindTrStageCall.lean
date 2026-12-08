/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (consolidated HaltedKindV2Dr signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`EpMgmtPost` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves

/-!
# Send-call leaf of the transmit send stage (`HaltedKindTrStageCall`, #67 GENERIC-KOK H3)

Untrusted, proofs only. `trStage_kcok_of_ep` discharges `hEp`, `hRec`, and `hCall` of
`HaltedKindV2Dr.trStage_kcok` via `epMgmt_keok`, `trRec_keok`, and `wk1_drSendStageCallC_kcok_of`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Shp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC e2eSendStageOutTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK
  wk1_drSendStageCallC_kcok_of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves (EpMgmtPost
  epMgmt_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr (SendGuardPre TrP4 trArgE trC0
  trStage_kcok_of_rec)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

/-- **trStage with `hEp`, `hRec` and `hCall` discharged.** -/
theorem trStage_kcok_of_ep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (k L q Δ qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF33 : Fits w (k + 2 ^ 33)) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (hFe : Fits w (qep + Δ + k + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpMax : epMax + 1 ≤ 2 ^ 144)
    (εR : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    (hRG : ∀ ρ, Rs ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1))
    {Qs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ)).denote → Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, TrP4 (MP := MP) Rs
        (fun ρ1 y => EpMgmtPost (Pt := Pt)
          (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
          k ρ1 y)
        (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) ρ →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + 0 + Bds ℓ + 0) :=
  trStage_kcok_of_rec k L q Δ qep hPt hF33 hF εR εT hG
    (epMgmt_keok
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
      rfl k Δ qep hPt hFe fun _ h => (hG _ h.1).1)
    (fun _ s1 h => (h s1 rfl).1.1)
    (wk1_drSendStageCallC_kcok_of hSend hFep hEpMax fun ρ h _ => by
      obtain ⟨⟨h1, hq⟩, heq⟩ := h
      rw [heq]; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      have hs := (hq _ rfl).2
      simp only [trArgE, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get,
        envHd, envTl] at hs ⊢
      rw [hs]; exact hRG _ h1.1)
    hNone hSome

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall
