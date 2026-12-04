/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.MacroLift

/-!
# Key-Index-Arm Lower Bound on the Halted Handshake Handler Cost

Proves `151 * min b.q_on b.q_total ≤ (redsHalted …).kindRed.handle.cost` by following the
`kiQueryOk` guard of the key-index arm (`kiQueryOkClampedE`, charged on the clamped budget
`q_total := min q_on q_total`) down to the per-principal walks of `bhDrvInitiateIkOkE` /
`bhDrvKiQueryOkE`, each of which costs at least `151` per principal slot.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi

open _root_.ReductionDsl (Ty Var Env Ops Iface Expr Comp bits)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig bundleT hdrT keyIndQT E2EPureOp E2ECryptoOp e2eOps)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp cost_e2ePureOp e2eCryptoOp cost_e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v cost_v
  eLet eCaseOpt eAny orE isSomeE isNoneE optMapE bndIkB bndOpkB)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvInitiateIkOkE mbPrins bhDrvKiQueryOkE kqAcceptHdr? kqAsTestSession?
  kqAsRevealDhSecrets? kqAsInitiateOPK? kqAsInitiateNoOPK? kqAsAcceptOPK? kqAsAcceptNoOPK?
  kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 kqR10 cost_sumRight? cost_optSumLeft?
  cost_optSumRight? drvBase e2eMirrorBaseTy)

private theorem p32 : (32 : ℕ+).val = 32 := rfl

private theorem lb_initIk {ℓ : ℕ} {S : SignalPqxdh.Setup} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins : ℕ) {Γ}
    (dsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eMirrorBaseTy S ℓ))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ bundleT) :
    151 * nPrins ≤ (bhDrvInitiateIkOkE nPrins dsE bndE).cost := by
  simp only [bhDrvInitiateIkOkE, mbPrins, bndIkB, eLet, eAny, v, Ext.wk,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, p32, Nat.reduceAdd]
  omega

private theorem lb_drvKi {ℓ : ℕ} {S : SignalPqxdh.Setup} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins : ℕ) {Γ}
    (dsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eMirrorBaseTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    151 * nPrins ≤ (bhDrvKiQueryOkE nPrins dsE kqE).cost := by
  let Δ0 := (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γ
  let uibOpkT : Ty (e2eSig ℓ) := (CryptoVerification.E2E.Costed.FinT S.N_id).prod
    ((CryptoVerification.E2E.Costed.FinT S.N_send_opk).prod bundleT)
  have hInit1 := lb_initIk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := uibOpkT :: Δ0) nPrins
    (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero)))
  unfold bhDrvKiQueryOkE
  simp only [kqAcceptHdr?, kqAsTestSession?, kqAsRevealDhSecrets?, kqAsInitiateOPK?,
    kqAsInitiateNoOPK?, kqAsAcceptOPK?, kqAsAcceptNoOPK?,
    kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10,
    cost_sumRight?, cost_optSumLeft?, cost_optSumRight?,
    orE, isSomeE, isNoneE, optMapE, bndOpkB,
    eLet, eCaseOpt, v, Ext.wk, Expr.cost, Nat.reduceAdd]
  omega

private theorem lb_kiOk {ℓ : ℕ} {S : SignalPqxdh.Setup} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins qStart : ℕ) {Γ}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (keyIndQT S)) :
    151 * nPrins ≤ (Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE nPrins qStart σE kqE).cost := by
  let Δ0 := (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ).prod (keyIndQT S) :: Γ
  have h1 := lb_drvKi (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Δ0) nPrins
    (drvBase (.fst (.var .zero))) (.snd (.var .zero))
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.kiQueryOkE
  simp only [eLet, Expr.cost, v, Ext.wk] at h1 ⊢
  omega


section Generic
variable {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}
private theorem le_ite_cond {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O₀ Γ .bool)
    (c d : Comp O₀ I₀ Γ t) : b.cost ≤ (Comp.ite b c d).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseSum_left {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    l.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega
end Generic

private theorem liftLet1E_cost' {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
    (argE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) argTy))
    (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) :
    (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) argE bodyE).cost = argE.cost + bodyE.cost + 1 := by
  simp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.cost, Expr.wkTop1,
    _root_.ReductionDsl.Expr.renameM_cost,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr_cost]

/-- Key-index arm lower bound on the halted handshake handler cost: the `kiQueryOk` guard walks
the mirror-base principal list once per principal slot, `min q_on q_total` slots. -/
theorem redsHalted_kindRed_handle_cost_ge_ki {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst : ℕ) :
    151 * min b.q_on b.q_total ≤
      (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR
        qInst).kindRed.handle.cost := by
  refine le_trans ?_ (le_caseSum_left _ _ _)
  refine le_trans ?_ (le_caseSum_left _ _ _)
  refine le_trans ?_ (le_ite_cond _ _ _)
  dsimp only [Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkE]
  refine le_trans ?_ (le_of_eq (liftLet1E_cost' _ _).symm)
  have h := lb_kiOk (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (Pt := Pt) (decT := decT) (encT := encT)
    (Γ := [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (keyIndQT S)])
    (min b.q_on b.q_total) (min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (.fst (.var .zero)) (.snd (.var .zero))
  omega

end Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
