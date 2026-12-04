/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ChArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`FinishSendKCOK`, `sendArmKCOK_of_finishSend` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`DrSendKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep

/-!
# Challenge arm `KCOK` (`HaltedKindChArmKCOK`, #67 GENERIC-KOK Ch)

Untrusted, proofs only.

`haltedDrChArmC` is `bind (ret (gs, sh, arg)) (bind (appLiftC stage (gs, arg)) (bind (ret …)
finishHaltedSendBodyC))`. `chArmKCOK_of_stageKCOK` composes, via H3's generic
`sendArmKCOK_of_finishSend`, a `ChStageKCOK` for the lifted `drChSendStageC` (whose post is the
honest-wire ct cap `Wct`) with P3b-2's `FinishSendKCOK … Wct BFin` into `ChArmKCOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishPre
  FinishSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
  (sendArmKCOK_of_finishSend chArmKCOK_of_stage)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC e2eChInTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend
  (chStage_kcok_of_drSend)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves (epMgmt_keok)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy)

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- Stage pre: the input game state has shape `gsShpK k` and both party ghosts are
`GhostSnapWFW k`. -/
@[expose] def ChStagePre (k : ℕ) (ρ : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)]) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ GsWFW k (envHd ρ).1

/-- **Challenge stage `KCOK`.** The lifted `drChSendStageC … q (2 + 1) qep` under `ChStagePre k`;
on a `some (rCoins, (ct, gs'))` output the honest wire `ct` has at most `Wct ℓ` encoded bits. -/
@[expose] def ChStageKCOK (Wct : ℕ → ℕ) (BSt : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
    KCOK S ℓ w cap MP hWin qc Q_dom (ChStagePre ℓ Pt k)
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (BSt ℓ q qep)

end Stmts

section Arm

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- `Fits` is monotone in the bounded quantity. -/
private theorem fits_mono {w a b : ℕ} (hab : a ≤ b) (h : Fits w b) : Fits w a := by
  unfold Fits at h ⊢; omega

/-- **Challenge stage `KCOK` from `DrSendKCOK`.** Instantiates H3-helper's
`chStage_kcok_of_drSend` with the exact-shape guard frame (`εR` = `shpOf` of the slot-0 rest,
`εT` = empty), the epoch-management leaf `epMgmt_keok` (`hEp`), its `EpMgmtShp` post (`hQEp`), and
`hW` from `GsWFW k` on the input ghosts transported by `s1.1 = gs.1` (`epMax := k`). -/
theorem chStageKCOK_of_drSend [DecidableEq Pt] [Zero Pt] {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ChStageKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct (fun ℓ _ _ => 6 + 0 + Bds ℓ) := by
  intro k q qep _ hk hF
  have hF1 : Fits w (q + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  have hF2 : Fits w (qep + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  have hFep : Fits w (k + 1) := by simp only [Fits] at hF ⊢; omega
  refine chStage_kcok_of_drSend hSend hFep hk k 0 q (2 + 1) qep hPt hF1
    (fun ρ => shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (fun _ => .nil) (Rs := ChStagePre ℓ Pt k)
    (fun ρ h => ⟨h.1, sat_shpOf (aEnc ℓ Pt) _ _ rfl, by generalize envTl ρ = e; cases e; trivial⟩)
    (epMgmt_keok (MP := MP) _ rfl k (2 + 1) qep hPt hF2 fun ρ h => h.1.1)
    (fun ρ s _ h => (h s rfl).1.1) (fun ρ s h hq => ?_)
  obtain ⟨_, hs1⟩ := hq s rfl
  rw [hs1]
  obtain ⟨hA, hB⟩ := h.1.2
  split
  · exact hB
  · exact hA

/-- **Challenge arm `KCOK`** from the stage `KCOK` and the shared finish tail. -/
theorem chArmKCOK_of_stageKCOK {Wct : ℕ → ℕ} {BSt : ℕ → ℕ → ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    (hSt : ChStageKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BSt)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ q qep => BSt ℓ q qep + BFin ℓ q (Wct ℓ)) := by
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hFq' : Fits w (q + k + 2 ^ 33) := fits_mono (by omega) hFq
  refine KCOK.conseq (chArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k) (Ba := 0) (B2 := 0)
      (Γ := Γ) (t0 := .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt)))
      (R0 := fun ρ => ArmShpIn ℓ k (envHd ρ).1 (envHd ρ).2.1)
      (Qa := fun ρ x => x.1 = (envHd ρ).1)
      (Rs := ChStagePre ℓ Pt k)
      (R2 := fun ρ => ArmShpIn ℓ k (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1 ∧
        ∀ v, envHd ρ = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (Q2 := fun ρ y => y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧
        y.2.2.1 = (envHd (envTl ρ)).2.1)
      hin (fun ρ x _ hx => hx) (KEOK.struct _ rfl fun ρ _ => match ρ with | .cons _ _ => rfl)
      (fun ρ x hR hx => ?_) (hSt k q qep hcap hk hFq) (fun ρ x y hR _ hy => ⟨hR, hy⟩)
      (KEOK.struct _ rfl fun ρ _ => match ρ with | .cons _ (.cons _ _) => ⟨rfl, rfl, rfl⟩) (fun ρ y hR hy => ?_) hFin hcap hk hFq'))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by beta_reduce; omega)
  · match ρ with
    | .cons a _ =>
      show Sat _ _ _ x.1 ∧ GsWFW k x.1
      rw [hx]
      exact ⟨hR.1.1, hR.1.2⟩
  · match ρ, hR, hy with
    | .cons a (.cons b _), hR, hy =>
      obtain ⟨h1, h2, h3⟩ := hy
      refine ⟨?_, fun v hv => hR.2 v (h1 ▸ hv)⟩
      rw [h2, h3]
      exact hR.1

/-- **Challenge arm `KCOK`** from `DrSendKCOK` and the shared finish tail, at
`BCh ℓ q qep = (6 + 0 + Bds ℓ) + BFin ℓ q (Wct ℓ)`. -/
theorem chArmKCOK_of_drSend [DecidableEq Pt] [Zero Pt] {Bds Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ q _ => (6 + 0 + Bds ℓ) + BFin ℓ q (Wct ℓ)) :=
  chArmKCOK_of_stageKCOK (BSt := fun ℓ _ _ => 6 + 0 + Bds ℓ) (chStageKCOK_of_drSend hSend hPt) hFin

end Arm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmKCOK
