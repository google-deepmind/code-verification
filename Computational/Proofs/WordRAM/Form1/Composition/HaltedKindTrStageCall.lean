/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindStageAux signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux
-- proof-setup: allow-public-import (`EpMgmtPost` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
-- proof-setup: allow-public-import (`gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported statements)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`e2eGsTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`drTrSendStageC`, `e2eSendStageOutTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
-- proof-setup: allow-public-import (`gsAtomicTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
-- proof-setup: allow-public-import (`liftE2EExpr`, `liftE2ECoinComp` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`liftCtx`, `liftTy` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Send-call leaf of the transmit send stage (`HaltedKindTrStageCall`, #67 GENERIC-KOK H3)

Untrusted, proofs only. `trStage_kcok_of_call` discharges both the `hRec` premise (via
`AutoCompHaltedKindStageAux.trRec_keok`) and the `hCall` premise (via
`HaltedKindDrSendKCOK.wk1_drSendStageCallC_kcok_of`, under `DrSendKCOK`) of
`AutoCompHaltedKindStageAux.trStage_kcok`, leaving only `hEp`, `hNone` and `hSome` (plus the
epoch-management post facts `hQEp` / `hQG`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Ty)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK
  wk1_drSendStageCallC_kcok_of)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

section Call

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **trStage with `hRec` and `hCall` discharged.** Under `DrSendKCOK … Bds Wct`, the transmit
stage has `KCOK` at budget `6 + Bep + Bds ℓ + 0`, given the epoch-management leaf `hEp`, its post
facts (`hQEp`: shape `gsShpK (k+1)`; `hQG`: `GhostSnapWFW epMax` on the ghost half selected by the
direction bit), and the stage-output obligations `hNone` / `hSome`. -/
theorem trStage_kcok_of_call (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpMax : epMax + 1 ≤ 2 ^ 144)
    (εR : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → AutoCompHaltedKindStageAux.SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (AutoCompHaltedKindStageAux.TrP1 Rs)
      (liftE2EExpr (Pt := Pt) (AutoCompHaltedKindStageAux.trEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s1, QEp ρ (some s1) →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1)
    (hQG : ∀ ρ s1, AutoCompHaltedKindStageAux.TrP1 Rs ρ → QEp ρ (some s1) →
      GhostSnapWFW epMax (if (envHd (envTl ρ)).2.1 then s1.1.2 else s1.1.1))
    {Qs : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) →
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote →
        Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, AutoCompHaltedKindStageAux.TrP4 (MP := MP) Rs QEp
        (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) ρ →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + Bep + Bds ℓ + 0) :=
  AutoCompHaltedKindStageAux.trStage_kcok_of_rec k L q Δ qep hPt hF33 hF εR εT hG hEp hQEp
    (wk1_drSendStageCallC_kcok_of hSend hFep hEpMax fun ρ h _ => by
      obtain ⟨⟨h1, hq⟩, heq⟩ := h
      have hg := hQG _ _ h1 hq
      rw [heq]
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      exact hg)
    hNone hSome

/-- **trStage with `hEp`, `hRec` and `hCall` discharged.** As `trStage_kcok_of_call`, with the
epoch-management leaf supplied by `HaltedKindSendStageLeaves.epMgmt_keok` (post `EpMgmtPost`,
budget `0`). Remaining premises: `DrSendKCOK`, the ghost-snapshot well-formedness `hRG` of the
input game state's selected ghost half, and the stage-output obligations `hNone` / `hSome`. -/
theorem trStage_kcok_of_ep (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33)) (hFe : Fits w (qep + Δ + k + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpMax : epMax + 1 ≤ 2 ^ 144)
    (εR : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → AutoCompHaltedKindStageAux.SendGuardPre k εR εT ρ)
    (hRG : ∀ ρ, Rs ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1))
    {Qs : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC0 ℓ)) →
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote →
        Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, AutoCompHaltedKindStageAux.TrP4 (MP := MP) Rs
        (fun ρ1 y => HaltedKindSendStageLeaves.EpMgmtPost (Pt := Pt)
          (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
          k ρ1 y)
        (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) ρ →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + 0 + Bds ℓ + 0) :=
  trStage_kcok_of_call k L q Δ qep hPt hF33 hF hSend hFep hEpMax εR εT hG
    (HaltedKindSendStageLeaves.epMgmt_keok
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
      rfl k Δ qep hPt hFe fun _ h => (hG _ h.1).1)
    (fun _ s1 h => (h s1 rfl).1.1)
    (fun _ s1 h1 h => by
      rw [(h s1 rfl).2]
      exact hRG _ h1.1)
    hNone hSome

end Call

#print axioms trStage_kcok_of_call
#print axioms trStage_kcok_of_ep

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall
