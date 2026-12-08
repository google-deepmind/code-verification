/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`FinishSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK
-- proof-setup: allow-public-import (`trC0`, `drTrSendStageC`, `liftE2ECoinComp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall
-- proof-setup: allow-public-import (`finB`, `NextCandKCOK`, `PostKemKEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm

/-!
# Transmit-arm assembly (`HaltedKindTrArmKCOKProof`, #67 Tr)

Untrusted, proofs only. Exports `TrStgPost`, `trArmB`, and `trArmKCOK_of_slots`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Ty e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishPre
  FinishSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
  (sendArmKCOK_of_finishSend trArmKCOK_of_stage)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr (trC0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB
  finishSend_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK
  PostKemKEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm (trStage_kcok_arm)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC e2eSendStageOutTy)

/-- Post of the transmit stage: the ct of a `some` output fits the cap `W`. -/
@[expose] def TrStgPost (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (W : ℕ)
    (y : (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ)).denote) : Prop :=
  ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ W

/-- Transmit-arm bound from the stage and finish bounds. -/
@[expose] def trArmB (Wct : ℕ → ℕ) (BSt : ℕ → ℕ → ℕ → ℕ) (BFin : ℕ → ℕ → ℕ → ℕ)
    (ℓ q qep : ℕ) : ℕ :=
  BSt ℓ q qep + BFin ℓ q (Wct ℓ)

/-- **Transmit arm** from the three producer slots. -/
theorem trArmKCOK_of_slots {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) :
    TrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ) (finB BCand BPost)) := by
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hq : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF33 : Fits w (k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF : Fits w (q + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFe : Fits w (qep + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFk : Fits w (k + 1) := by simp only [Fits] at hFq ⊢; omega
  let T0 := Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt))
  have hSt : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).1 ∧ GsWFW k (envHd ρ).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => TrStgPost ℓ Pt (Wct ℓ) y) (6 + Bds ℓ) :=
    KCOK.conseq (trStage_kcok_arm k 0 q (2 + 1) qep hPt hF33 hF hFe hSend hFk hk)
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.conseq (trArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k) (q := q) (Ba := 0) (B2 := 0) hin
      (R0 := fun ρ : Env (T0 :: Γ) => P (envTl ρ) ∧ ArmShpIn ℓ k (envHd ρ).1 (envHd ρ).2.1)
      (fun _ _ hp hx => ⟨hp, hx⟩)
      (KEOK.struct
        (Q := fun (ρ : Env (T0 :: Γ)) (y : (Ty.prod (gsAtomicTy ℓ Pt) (trArgAtomicTy ℓ Pt)).denote) =>
          y.1 = (envHd ρ).1)
        (.pair (.fst .v0) (.snd (.snd .v0))) rfl fun (.cons _ _) _ => rfl)
      (fun _ x h hx => by
        show Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1
        rw [hx]; exact h.2.1)
      hSt
      (R2 := fun ρ : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ) =>
        (P (envTl (envTl ρ)) ∧ ArmShpIn ℓ k (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1) ∧
        TrStgPost ℓ Pt (Wct ℓ) (envHd ρ))
      (fun _ _ _ h0 _ hs => ⟨h0, hs⟩)
      (KEOK.struct
        (Q := fun (ρ : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ))
            (y : (sendJoinedTy ℓ Pt).denote) =>
          y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.1 = (envHd (envTl ρ)).2.1)
        (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))) rfl
        fun (.cons _ (.cons _ _)) _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ h ⟨h1, h2, h3⟩ => by
        unfold FinishPre
        exact ⟨by rw [h2, h3]; exact h.1.2, by rw [h1]; exact h.2⟩)
      (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom hℓ hCand hPost Wct) hcap hk hq))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by simp only [trArmB]; omega)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
