/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`liftLet1E`, `liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`renComp`, `liftTy`, `liftCtx` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

/-!
# NF lift / rename transports (`HaltedKindKSuppLiftRen`, #66 Track B)

Untrusted, proofs only. These are fits-free transports of NF support triples
(`KSuppNF` / `KESuppNF`):

* `KESuppNF.renameM_pull`: expression-level renaming with a pull-back witness.
* `KESuppNF.wkTop1`: a unary `[u]`-closed expression specialized to the head of `u :: Γ`.
* `KESuppNF.liftLet1E`: `liftLet1E argE bodyE` from facts for `argE` and the lifted body
  (used by P3a's hFin walk through `finishStartSpkHaltedClampedE`).

All statements are generic in the answer predicate `A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLiftRen

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp atomicSig atomicE2EOps
  e2eKeyIndTargetIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx renComp)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF
  kSuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindC_renameM)

section Kind

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
  {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- **(c0) Expression renaming with a pull-back witness.** -/
theorem KESuppNF.renameM_pull {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (h : KESuppNF S ℓ MP w hw A P e R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    KESuppNF S ℓ MP w hw A P' (e.renameM ξ) R' := by
  have hc : KSuppNF S ℓ MP w hw A P'
      ((Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e).renameM ξ) R' := by
    refine kSuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindC_renameM]
    exact HaltedKindKSuppRen.CSuppNF.renameM_pull (kSuppNF_iff_cSuppNF.1 h) ξ hpull
  exact hc

/-- **(c1) `Expr.wkTop1`**: a `[u]`-closed expression run at the head of `u :: Γ`. -/
theorem KESuppNF.wkTop1 {u t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {Q : Env [u] → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [u] t}
    {R : Env [u] → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A Q e R) :
    KESuppNF S ℓ MP w hw A (Γ := u :: Γ) (fun ρ => Q (.cons (envHd ρ) .nil)) (Expr.wkTop1 e)
      (fun ρ y => R (.cons (envHd ρ) .nil) y) := by
  refine KESuppNF.renameM_pull h _ fun ρ' hp => ?_
  cases ρ' with
  | cons x ρ =>
      refine ⟨.cons x .nil, hp, ?_, fun _ hy => hy⟩
      intro _ v
      cases v with
      | zero => rfl
      | succ v' => exact nomatch v'

/-- **(c2) `liftLet1E`** (P3a's hFin lift site). -/
theorem KESuppNF.liftLet1E {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [argTy] retTy}
    {Ra : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Q : Env [liftTy (Pt := Pt) argTy] → Prop}
    {Rb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P argE Ra)
    (hb : KESuppNF S ℓ MP w hw A Q (liftE2EExpr (Pt := Pt) bodyE) Rb)
    (hQ : ∀ ρ x, P ρ → Ra ρ x → Q (.cons x .nil))
    (hR : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KESuppNF S ℓ MP w hw A P
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E argE bodyE) R := by
  unfold Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E
  refine HaltedKindKSuppExpr.KESuppNF.letE ha ?_
  have hb' := KESuppNF.wkTop1 (u := liftTy (Pt := Pt) argTy) (Γ := Γ)
    (e := liftE2EExpr (Pt := Pt) bodyE) hb
  refine HaltedKindKSupp.KESuppNF.conseq hb' ?_ ?_
  · intro ρ' hp
    cases ρ' with
    | cons x ρ => exact hQ ρ x hp.1 hp.2
  · intro ρ' y hp hy
    cases ρ' with
    | cons x ρ => exact hR ρ x y hp.1 hp.2 hy

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLiftRen
