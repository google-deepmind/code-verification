/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst

/-!
# Lower Bound on the Halted Handshake Handler Cost

Proves that the static cost of the `kindRed.handle` program of `redsHalted` is at least
`8 * (ℓ / 32) + 42`, by following the local-SM `transmit` arm down to the `signalMsgEncode` site
inside `drSendPostE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB

open _root_.ReductionDsl (Ty Iface Expr Comp)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp)

section Generic

variable {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}

private theorem le_ret {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t) :
    e.cost ≤ (Comp.ret (I := I₀) e).cost := by
  simp only [Comp.cost]; omega

private theorem le_bind_left {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : c.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem le_bind_right {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem le_ite_right {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O₀ Γ .bool)
    (c d : Comp O₀ I₀ Γ t) : d.cost ≤ (Comp.ite b c d).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseOpt_some {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) : s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseSum_left {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    l.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseSum_right {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    r.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega

end Generic

section Send

open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE)

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem drSendPostE_cost_ge {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (gE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.GhostStT)
    (mE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.PlainT)
    (partsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.IdKey)
    (pqOutE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32)
        (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)))) :
    8 * (ℓ / 32) + 42 ≤ (drSendPostE gE mE partsE scE remIdE pqOutE).cost := by
  simp only [drSendPostE, Expr.cost, cost_e2eCryptoOp,
    CryptoVerification.E2E.Costed.E2ECryptoOp.cost]
  omega

private theorem drSendC_cost_ge (hooks : Computational.Proofs.E2E.Dsl.DrSessionSimHooks.SpqrDslHooks
      ℓ P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))) :
    8 * (ℓ / 32) + 42 ≤ (drSendC hooks I e).cost := by
  unfold drSendC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_ret _)
  exact drSendPostE_cost_ge _ _ _ _ _ _

end Send

section Stage

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drSendInOracleCtx drSendStageCallC
  drTrSendStageC)

variable {ℓ : ℕ} {Pt : Type}

private theorem drSendStageCallC_cost_ge (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    8 * (ℓ / 32) + 42 ≤ (drSendStageCallC (ℓ := ℓ) P C K decT encT).cost := by
  unfold drSendStageCallC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost]
  unfold drSendInOracleCtx
  exact drSendC_cost_ge _ _ _

private theorem drTrSendStageC_cost_ge (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (q Δ qep : ℕ) :
    8 * (ℓ / 32) + 42 ≤ (drTrSendStageC (ℓ := ℓ) P C K decT encT q Δ qep).cost := by
  unfold drTrSendStageC
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp_cost]
  exact drSendStageCallC_cost_ge P C K decT encT

end Stage


section Top

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)

private theorem haltedDrStepOps_trArmC_cost_ge {Pt : Type} (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    ∀ {ι : Type} {T : OracleSpec ι} (I : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T) hsmp q qep
      {Γ} gsE shE argE,
      8 * (ℓ / 32) + 42 ≤
        ((CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT).trArmC
          I hsmp q qep (Γ := Γ) gsE shE argE).cost := by
  intro ι T I hsmp q qep Γ gsE shE argE
  show 8 * (ℓ / 32) + 42 ≤
    (HaltedDrSessionSimSteps.haltedDrTrArmC I hsmp q (2 + 1) qep gsE shE argE).cost
  unfold HaltedDrSessionSimSteps.haltedDrTrArmC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  unfold appLiftC
  refine le_trans ?_ (le_bind_right _ _)
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp_cost,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp_cost]
  exact drTrSendStageC_cost_ge P C K decT encT _ _ _

private theorem haltedStepLocalSmGenC_cost_ge {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrSessionSim.HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
    (σHE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (HaltedDrSessionSim.drvTy S ℓ Pt) (.list (HaltedDrSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT) Γ
      (HaltedDrSessionSim.atomicSmQT ℓ Pt))
    (hTr : ∀ {ι : Type} {T : OracleSpec ι} (I : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T) hsmp
      q qep {Γ} gsE shE argE,
      8 * (ℓ / 32) + 42 ≤ (ops.trArmC I hsmp q qep (Γ := Γ) gsE shE argE).cost) :
    8 * (ℓ / 32) + 42 ≤
      (HaltedDrSessionSim.haltedStepLocalSmGenC ops I₀ hsmp b qStart qInst qep σHE idxE
        sqE).cost := by
  unfold HaltedDrSessionSim.haltedStepLocalSmGenC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  refine le_trans ?_ (le_caseSum_left _ _ _)
  exact hTr _ _ _ _ _ _ _

end Top

/-- The `kindRed.handle` program of `redsHalted` has static cost at least `8 * (ℓ / 32) + 42`
(witnessed by the `signalMsgEncode` site on the local-SM `transmit` path). -/
theorem redsHalted_kindRed_handle_cost_ge {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst : ℕ) :
    8 * (ℓ / 32) + 42 ≤
      (CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR
        qInst).kindRed.handle.cost := by
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  exact haltedStepLocalSmGenC_cost_ge _ _ _ _ _ _ _ _ _ _
    (haltedDrStepOps_trArmC_cost_ge ℓ P C K decT encT)

end Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB
