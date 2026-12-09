/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedStepFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost
-- proof-setup: allow-public-import (`topE`, `prepE`, `trackE`, `inlRetE`, `finRetE`, `StepArmPre`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk

/-! # Glue fuel statements of the halted DR step (`HaltedKindH7AsmGlue`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open _root_.ReductionDsl (Env Ty atomicSig)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepCtx topT prepOutAT
  trkCtx armCtx stepOutT topE prepE trackE inlRetE finRetE StepArmPre)

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

abbrev inlT : Ty (atomicSig ℓ Pt) :=
  liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT
    CryptoVerification.E2E.Costed.GhostStT)
    (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ))

@[expose] def StepPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (stepCtx S ℓ Pt Γ')) :
    Prop :=
  (m < kindQTot b qStart qs ∧
    KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
      (ρ.get (.succ .zero)) ∧
    ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
    G (ρ.get (.succ .zero))

@[expose] def Pre2 (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  StepPre S ℓ qep w n b qStart qs G m (envTl ρ) ∧
    envHd ρ = (topE (MP := mpArgsOfBundle MP) Γ').eval (envTl ρ)

@[expose] def Pre3 (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  Pre2 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧
    envHd ρ = (prepE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart).eval (envTl ρ)

@[expose] def InlPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (inlT S ℓ :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  Pre3 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ)

@[expose] def TrkPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (trkCtx S ℓ Pt Γ')) :
    Prop :=
  Pre3 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ)

@[expose] def FinPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')) : Prop :=
  StepArmPre (MP := mpArgsOfBundle MP) (StepPre S ℓ qep w n b qStart qs G m) (fun _ _ => True)
    (onlineClampedBudget b) qStart (envTl ρ)

@[expose] def GlueHyps : Prop :=
  (∀ p : Pt, (BitCodec.encode p).length ≤ 768) ∧ ℓ < 10 ^ 6 ∧
    Fits w (qStart + kindQTot b qStart qs + 2 ^ 33) ∧
    Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23))

@[expose] def TopFuel (Btop : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (StepPre S ℓ qep w n b qStart qs G m)
      (topE (MP := mpArgsOfBundle MP) Γ')
      (fun ρ y => y = (topE (MP := mpArgsOfBundle MP) Γ').eval ρ) Btop

@[expose] def PrepFuel (Bprep : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (Pre2 S ℓ MP qep w n b qStart qs G m)
      (prepE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart)
      (fun ρ y => y = (prepE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart).eval ρ)
      Bprep

@[expose] def InlFuel (Binl : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (InlPre S ℓ MP qep w n b qStart qs G m)
      (inlRetE (MP := mpArgsOfBundle MP) Γ') (fun _ _ => True) Binl

@[expose] def TrackFuel (Btrk : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (TrkPre S ℓ MP qep w n b qStart qs G m)
      (trackE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True) Btrk

@[expose] def FinFuel (Bfin : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom (FinPre S ℓ MP qep w n b qStart qs G m)
      (finRetE (MP := mpArgsOfBundle MP) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True) Bfin

end P6

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
