/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindStageAux signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux
-- proof-setup: allow-public-import (`DrSendKCOK`, `GhostSnapWFW` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK

/-!
# Challenge send stage over `DrSendKCOK` (`HaltedKindChStageKCOKDrSend`, #66/#67 GENERIC-KOK)

Untrusted, proofs only.

`chStage_kcok_of_drSend` instantiates `chStage_kcok`'s `hCall` / `hQC` with C7C-PF's
`wk1_drSendStageCallC_kcok_of` (premise `DrSendKCOK … Bds Wct`). The ciphertext cap is `Wct ℓ`
and the budget is `6 + Bep + Bds ℓ`. The only extra premise is `hW`: the epoch-management post on
`some s1` gives `GhostSnapWFW epMax` on the sending party's ghost state in `s1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Ty e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux (ChP1 ChP3
  SendGuardPre chC0 chC1 chEpE chGuardCtx chStage_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK
  wk1_drSendStageCallC_kcok_of)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **Challenge send-stage `KCOK` over `DrSendKCOK`.** -/
theorem chStage_kcok_of_drSend {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpB : epMax + 1 ≤ 2 ^ 144)
    (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (chC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (chC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (ChP1 Rs)
      (liftE2EExpr (Pt := Pt) (chEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) s)
    (hW : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) →
      GhostSnapWFW epMax (if (envHd (envTl ρ)).2.1 then s.1.2 else s.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (6 + Bep + Bds ℓ) :=
  chStage_kcok k L q Δ qep (Wct ℓ) hPt hF εR εT hG hEp hQEp
    (wk1_drSendStageCallC_kcok_of hSend hFep hEpB (Γ := chGuardCtx ℓ)
      (P := ChP3 (MP := MP) Rs QEp) fun ρ h _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
        obtain ⟨⟨h1, hq⟩, he⟩ := h
        rw [he]
        exact hW _ _ h1 hq)
    fun _ _ _ h => h.2

#print axioms chStage_kcok_of_drSend

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend
