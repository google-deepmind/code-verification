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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm
-- proof-setup: allow-public-import (`finB`, `NextCandKCOK`, `PostKemKEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

/-!
# Transmit-arm assembly (`HaltedKindTrArmKCOKProof`, #67 Tr)

Untrusted. `haltedDrTrArmC … q (2+1) qep` is `ret e0; stage; ret e2; finish`
(`HaltedKindSendArmKCOK.trArmKCOK_of_stage`). The two `ret`s are wire-only. Note that the
joined value `e2` carries the *input* `gs` / `sh` (not the post-stage `gs'`), so the finish
pre `FinishPre k` comes from the arm input `ArmShpIn k`; the stage contributes only the ct
length cap.

* `trArmKCOK_of_parts`: `TrStageKCOK Wct BSt` + `FinishSendKCOK Wct BFin` ⇒
  `TrArmKCOK (BSt + BFin(Wct))`.
* `trStageKCOK_of_drSend`: `DrSendKCOK Bds Wct` ⇒ `TrStageKCOK Wct (6 + Bds)` (H3's
  `trStage_kcok_arm`).
* `trArmKCOK_of_slots`: `DrSendKCOK` + `NextCandKCOK BCand` + `PostKemKEOK BPost` ⇒
  `TrArmKCOK (trArmB Wct (6 + Bds) (finB BCand BPost))`, i.e.
  `BTr ℓ q _ = 6 + Bds ℓ + BCand ℓ q + BPost ℓ q`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig atomicPureOps atomicE2EOps e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK (FinishPre
  FinishSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
  (sendArmKCOK_of_finishSend trArmKCOK_of_stage)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux (SendGuardPre TrP1
  trC0 trC1 trEpE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB
  finishSend_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK
  PostKemKEOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (pureE? pureE?_spec)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly noOpExpr
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC e2eTrInTy
  e2eSendStageOutTy)

set_option hygiene false in
/-- The arm-input tuple type `(gs, sh, trArg)`. -/
local notation "T0" => Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt))

section Pure

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
  {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}

/-- `KEOK` of an op-free pure expression: work `0`. -/
private theorem KEOK.noOp {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e' ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure e hp hfits hq
    (fun ρ _ _ => by rw [exprWork_of_noOpExpr _ _ hn ρ]; exact Nat.zero_le _)

/-- `KEOK` of a wire-only pure expression: work `0`, fits trivially. -/
private theorem KEOK.wire {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hw : isWireOnly e' = true)
    (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.noOp e e' he hn B (fun ρ _ _ => exprFitsW_of_isWireOnly w _ e' hw ρ) hq

/-- Stage-argument wire `(gs, trArg)`. -/
private theorem harg_keok {P0 : Env (T0 :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P0
      (.pair (.fst .v0) (.snd (.snd .v0)) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (T0 :: Γ)
          (Ty.prod (gsAtomicTy ℓ Pt) (trArgAtomicTy ℓ Pt)))
      (fun ρ (y : (Ty.prod (gsAtomicTy ℓ Pt) (trArgAtomicTy ℓ Pt)).denote) =>
        y.1 = (envHd ρ).1) 0 :=
  KEOK.wire _ _ rfl rfl rfl 0 (fun ρ _ _ => by rcases ρ with _ | ⟨x, ρ⟩; rfl)

/-- Joined-value wire `(out, gs, sh, trArg.1)`. -/
private theorem h2_keok {P2 : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P2
      (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ) (sendJoinedTy ℓ Pt))
      (fun ρ (y : (sendJoinedTy ℓ Pt).denote) =>
        y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.1 = (envHd (envTl ρ)).2.1) 0 :=
  KEOK.wire _ _ rfl rfl rfl 0 (fun ρ _ _ => by
    rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact ⟨rfl, rfl, rfl⟩)

end Pure

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- Pre of the transmit stage at step bound `k`: the stage input `(gs, trArg)` has
`gs : gsShpK k` and `GsWFW k gs`. -/
@[expose] def TrStgPre (k : ℕ) (x : (liftTy (Pt := Pt) (e2eTrInTy ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1

/-- Post of the transmit stage: the ct of a `some` output fits the cap `W`. -/
@[expose] def TrStgPost (W : ℕ) (y : (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ)).denote) : Prop :=
  ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ W

/-- **Transmit-stage slot** (`Δ = 2 + 1`). -/
@[expose] def TrStageKCOK (Wct : ℕ → ℕ) (BSt : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ)) => TrStgPre ℓ Pt k (envHd ρ))
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => TrStgPost ℓ Pt (Wct ℓ) y) (BSt ℓ q qep)

/-- Transmit-arm bound from the stage and finish bounds. -/
@[expose] def trArmB (Wct : ℕ → ℕ) (BSt : ℕ → ℕ → ℕ → ℕ) (BFin : ℕ → ℕ → ℕ → ℕ)
    (ℓ q qep : ℕ) : ℕ :=
  BSt ℓ q qep + BFin ℓ q (Wct ℓ)

end Stmts

section Assembly

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **Transmit-arm assembly.** -/
theorem trArmKCOK_of_parts {Wct : ℕ → ℕ} {BSt BFin : ℕ → ℕ → ℕ → ℕ}
    (hSt : TrStageKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BSt)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin) :
    TrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (trArmB Wct BSt BFin) := by
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hq : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  refine KCOK.conseq (trArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k) (q := q) hin
      (R0 := fun ρ : Env (T0 :: Γ) => P (envTl ρ) ∧ ArmShpIn ℓ k (envHd ρ).1 (envHd ρ).2.1)
      (fun _ _ hp hx => ⟨hp, hx⟩)
      harg_keok
      (fun _ x h hx => by
        show Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1
        rw [hx]; exact h.2.1)
      (hSt k q qep hcap hk hFq)
      (R2 := fun ρ : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ) =>
        (P (envTl (envTl ρ)) ∧ ArmShpIn ℓ k (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1) ∧
        TrStgPost ℓ Pt (Wct ℓ) (envHd ρ))
      (fun _ _ _ h0 _ hs => ⟨h0, hs⟩)
      h2_keok
      (fun _ _ h hy => by
        obtain ⟨h1, h2, h3⟩ := hy
        unfold FinishPre
        refine ⟨?_, ?_⟩
        · rw [h2, h3]; exact h.1.2
        · rw [h1]; exact h.2)
      hFin hcap hk hq))
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?_
  simp only [trArmB]
  omega

variable [DecidableEq Pt] [Zero Pt] [Inhabited Pt]

omit [Inhabited Pt] in
/-- **Transmit stage** from `DrSendKCOK` (H3's `trStage_kcok_arm`, `Δ = 2 + 1`). -/
theorem trStageKCOK_of_drSend (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct) :
    TrStageKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct (fun ℓ _ _ => 6 + Bds ℓ) := by
  intro k q qep _ hk hFq
  have hF33 : Fits w (k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF : Fits w (q + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFe : Fits w (qep + (2 + 1) + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFk : Fits w (k + 1) := by simp only [Fits] at hFq ⊢; omega
  exact KCOK.conseq
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm.trStage_kcok_arm k 0 q (2 + 1) qep hPt hF33 hF hFe hSend hFk hk)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by simp)

/-- **Transmit arm** from the three producer slots. -/
theorem trArmKCOK_of_slots (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) :
    TrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ) (finB BCand BPost)) :=
  trArmKCOK_of_parts (trStageKCOK_of_drSend hPt hSend) (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom hℓ hCand hPost Wct)

end Assembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
