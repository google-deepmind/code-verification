/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`haltedDrTrArmC`, `finishHaltedSendBodyC` in statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`FinishSendKCOK`, `FinishPre` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

/-!
# Generic send-arm `KCOK` (`HaltedKindSendArmKCOK`, #67 Tr / Ch)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (BV512 Comp Env Expr PlainT Ty atomicE2EOps atomicSig
  e2eKeyIndTargetIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
  (KCOK.appLiftC KCOK.bind KCOK.conseq KCOK.ret)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy finishHaltedSendBodyC
  haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC drChSendStageC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishPre
  FinishSendKCOK)

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

theorem sendArmKCOK_of_stage
    {Γ : List (Ty (atomicSig ℓ Pt))} {t0 : Ty (atomicSig ℓ Pt)} {a b : Ty (e2eSig ℓ)}
    {stage : Comp EO (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {e0 : Expr KO Γ t0} {argE : Expr KO (t0 :: Γ) (liftTy (Pt := Pt) a)}
    {e2 : Expr KO (liftTy (Pt := Pt) b :: t0 :: Γ) (sendJoinedTy ℓ Pt)} {q : ℕ}
    {P : Env Γ → Prop} {R0 : Env (t0 :: Γ) → Prop} {Rs : Env [liftTy (Pt := Pt) a] → Prop}
    {R2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → Prop}
    {Q0 : Env Γ → t0.denote → Prop} {Qa : Env (t0 :: Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qs : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → (sendJoinedTy ℓ Pt).denote → Prop}
    {FP : (sendJoinedTy ℓ Pt).denote → Prop} {B0 Ba Bs B2 BF : ℕ}
    (h0 : KEOK S ℓ w cap MP hWin qc Q_dom P e0 Q0 B0)
    (hR0 : ∀ ρ x, P ρ → Q0 ρ x → R0 (.cons x ρ))
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom R0 argE Qa Ba)
    (hRs : ∀ ρ x, R0 ρ → Qa ρ x → Rs (.cons x .nil))
    (hStage : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl stage) Qs Bs)
    (hR2 : ∀ ρ x y, R0 ρ → Qa ρ x → Qs (.cons x .nil) y → R2 (.cons y ρ))
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom R2 e2 Q2 B2)
    (hFP : ∀ ρ y, R2 ρ → Q2 ρ y → FP y)
    (hFin : ∀ (R : Env (sendJoinedTy ℓ Pt :: liftTy (Pt := Pt) b :: t0 :: Γ) → Prop),
      (∀ ρ, R ρ → FP (envHd ρ)) →
      KCOK S ℓ w cap MP hWin qc Q_dom R
        (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q
          (Δctx := liftTy (Pt := Pt) b :: t0 :: Γ))
        (fun _ _ => True) BF) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret e0)
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
          (.bind (.ret e2)
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) (B0 + ((Ba + Bs) + (B2 + BF))) := by
  refine KCOK.bind (KCOK.ret h0) ?_
  have hApp : KCOK S ℓ w cap MP hWin qc Q_dom R0
      (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
      (fun ρ y => R0 ρ ∧ ∃ x, Qa ρ x ∧ Qs (.cons x .nil) y) (Ba + Bs) :=
    KCOK.appLiftC harg
      (KCOK.conseq hStage (fun | .cons x .nil, ⟨ρ, hR, hQa⟩, _ => hRs ρ x hR hQa)
        (fun _ _ _ _ h => h) le_rfl)
      (fun _ x _ hR hQa hQs => ⟨hR, x, hQa, hQs⟩)
  refine KCOK.bind
    (KCOK.conseq hApp (fun | .cons x ρ, ⟨hP, hQ0⟩, _ => hR0 ρ x hP hQ0) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq (P := R2)
      (KCOK.bind (Qa := Q2) (KCOK.ret h2) (hFin _ fun _ hρ => hFP _ _ hρ.1 hρ.2))
      (fun | .cons y ρ, ⟨_, hR, x, hQa, hQs⟩, _ => hR2 ρ x y hR hQa hQs)
      (fun _ _ _ _ h => h) le_rfl)

theorem sendArmKCOK_of_finishSend
    {Γ : List (Ty (atomicSig ℓ Pt))} {t0 : Ty (atomicSig ℓ Pt)} {a b : Ty (e2eSig ℓ)}
    {stage : Comp EO (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {e0 : Expr KO Γ t0} {argE : Expr KO (t0 :: Γ) (liftTy (Pt := Pt) a)}
    {e2 : Expr KO (liftTy (Pt := Pt) b :: t0 :: Γ) (sendJoinedTy ℓ Pt)}
    {k q : ℕ} {Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    {P : Env Γ → Prop} {R0 : Env (t0 :: Γ) → Prop} {Rs : Env [liftTy (Pt := Pt) a] → Prop}
    {R2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → Prop}
    {Q0 : Env Γ → t0.denote → Prop} {Qa : Env (t0 :: Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qs : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → (sendJoinedTy ℓ Pt).denote → Prop}
    {B0 Ba Bs B2 : ℕ}
    (h0 : KEOK S ℓ w cap MP hWin qc Q_dom P e0 Q0 B0)
    (hR0 : ∀ ρ x, P ρ → Q0 ρ x → R0 (.cons x ρ))
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom R0 argE Qa Ba)
    (hRs : ∀ ρ x, R0 ρ → Qa ρ x → Rs (.cons x .nil))
    (hStage : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl stage) Qs Bs)
    (hR2 : ∀ ρ x y, R0 ρ → Qa ρ x → Qs (.cons x .nil) y → R2 (.cons y ρ))
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom R2 e2 Q2 B2)
    (hFP : ∀ ρ y, R2 ρ → Q2 ρ y → FinishPre ℓ k (Wct ℓ) y)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hcap : cap ≤ 2 ^ 17) (hk : k + 1 ≤ 2 ^ 144) (hq : Fits w (q + k + 2 ^ 33)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret e0)
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
          (.bind (.ret e2)
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) (B0 + ((Ba + Bs) + (B2 + BFin ℓ q (Wct ℓ)))) :=
  sendArmKCOK_of_stage h0 hR0 harg hRs hStage hR2 h2 hFP (hFin k q hcap hk hq _)

theorem trArmKCOK_of_stage (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    {trArg : Expr KO Γ (.prod .bool (.prod PlainT (.opt BV512)))} {P : Env Γ → Prop} {BArm : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret (.pair gsE (.pair shE trArg)))
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl
            (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)
            (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1)
              (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) BArm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q Δ qep gsE shE trArg)
      (fun _ _ => True) BArm := h

theorem chArmKCOK_of_stage (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    {chArg : Expr KO Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))}
    {P : Env Γ → Prop} {BArm : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret (.pair gsE (.pair shE chArg)))
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl
            (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)
            (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1)
              (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) BArm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q Δ qep gsE shE chArg)
      (fun _ _ => True) BArm := h

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
