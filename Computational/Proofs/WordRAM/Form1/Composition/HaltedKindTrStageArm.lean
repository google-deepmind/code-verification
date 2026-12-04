/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`trStage_kcok_of_ep` result shape in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall
-- proof-setup: allow-public-import (`GsWFW` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`shpOf` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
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
# Arm-facing residuals of the transmit send stage (`HaltedKindTrStageArm`, #67 GENERIC-KOK H3)

Untrusted, proofs only. Fixes the stage pre `TrRs k` (the `gs` half of `ArmShpIn`), the guard
shapes `trεR` (exact) / `trεT` (empty), and the stage post `TrQs W` (the ct-length conjunct of
`FinishPre`), discharges the residual premises `hG`, `hRG`, `hNone`, `hSome` of
`HaltedKindTrStageCall.trStage_kcok_of_ep`, and packages `trStage_kcok_arm`, the `hStage` premise
of `HaltedKindSendArmKCOK.sendArmKCOK_of_finishSend` for the transmit arm (`epMax := k`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm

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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux (trC0 TrP4)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

/-! ## §1. Stage pre / guard shapes / stage post -/

section Defs

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- **Stage pre** at step bound `k`: the stage-input game state has shape `gsShpK k` and both
party ghosts are `GhostSnapWFW k` (the `gs` half of `ArmShpIn ℓ k`). -/
@[expose] def TrRs (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ))) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ GsWFW k (envHd ρ).1

/-- Exact guard shape of the transmit argument `(party, (msg, coins?))`. -/
@[expose] def trεR (ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ))) :
    Shp (liftTy (Pt := Pt) (.prod .bool (.prod (CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ))
      (.opt (CryptoVerification.E2E.Costed.BV512 (ℓ := ℓ)))))) :=
  shpOf (aEnc ℓ Pt) _ (envHd ρ).2

/-- Empty guard tail shape. -/
@[expose] def trεT
    (_ : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))))) :
    AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) :=
  .nil

/-- **Stage post**: any emitted ciphertext has encoded length at most `W` (the ct conjunct of
`FinishPre ℓ k W`). -/
@[expose] def TrQs (W : ℕ) (_ : Env (liftCtx (Pt := Pt) (trC0 ℓ)))
    (y : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote) :
    Prop :=
  ∀ v, y = some v → bLen ℓ Pt v.2.1 ≤ W

/-! ## §2. Residual premises -/

/-- `hG`: `TrRs k` gives the guard pre with `trεR` / `trεT`. -/
theorem trRs_guard (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ))) (h : TrRs k ρ) :
    AutoCompHaltedKindStageAux.SendGuardPre k trεR trεT ρ := by
  match ρ, h with
  | .cons _ .nil, h => exact ⟨h.1, sat_shpOf (aEnc ℓ Pt) _ _ rfl, trivial⟩

/-- `hRG`: `TrRs k` gives `GhostSnapWFW k` on the ghost half selected by the party bit. -/
theorem trRs_ghost (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ))) (h : TrRs k ρ) :
    GhostSnapWFW k (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1) := by
  split
  · exact h.2.2
  · exact h.2.1

/-- `hNone`: the empty stage output satisfies `TrQs W`. -/
theorem trQs_none (W : ℕ) (ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ))) : TrQs W ρ none :=
  fun _ hv => nomatch hv

end Defs

section Arm

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

omit [DecidableEq Pt] [Zero Pt] in
/-- `hSome`: under the call post `bLen ct ≤ W`, the emitted output satisfies `TrQs W`. -/
theorem trQs_some {Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop}
    {QEp : Env (liftCtx (Pt := Pt) (AutoCompHaltedKindStageAux.trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop}
    (epMax W : ℕ) (ρ) (g)
    (h : TrP4 (MP := MP) Rs QEp
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ W) ρ) :
    TrQs W (envTl (envTl (envTl (envTl ρ))))
      (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g))) := by
  intro v hv
  cases hv
  exact h.2.2

/-- **Transmit stage, arm-ready.** Under `DrSendKCOK … Bds Wct` (with `epMax := k`), the lifted
`drTrSendStageC q Δ qep` has `KCOK` from `TrRs k` to `TrQs (Wct ℓ)` at budget `6 + 0 + Bds ℓ + 0`:
the `hStage` premise of `sendArmKCOK_of_finishSend`. -/
theorem trStage_kcok_arm (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33)) (hFe : Fits w (qep + Δ + k + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hFk : Fits w (k + 1)) (hk : k + 1 ≤ 2 ^ 144) :
    KCOK S ℓ w cap MP hWin qc Q_dom (TrRs k)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (TrQs (Wct ℓ)) (6 + 0 + Bds ℓ + 0) :=
  HaltedKindTrStageCall.trStage_kcok_of_ep k L q Δ qep hPt hF33 hF hFe hSend hFk hk trεR trεT
    (trRs_guard k) (trRs_ghost k) (fun ρ _ => trQs_none (Wct ℓ) ρ)
    (fun ρ g h => trQs_some (MP := MP) k (Wct ℓ) ρ g h)

end Arm

#print axioms trRs_guard
#print axioms trRs_ghost
#print axioms trQs_none
#print axioms trQs_some
#print axioms trStage_kcok_arm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm
