/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`IjArmShp` in the exported statement)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`DrReceiveSemNF` as a hypothesis of the exported theorem)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen

/-!
# Inject arm shape (`IjArmShp`, #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos compKindIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK IjArmShp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrIjArmC
  ijCoreUnlifted runLiftedIjCore wk6Ren e2eDlArgT e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsSt e2eGsSetWin
  recvResultRejE e2eGsMk e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx e2eGsTL e2eGsTrans e2eGsChall
  e2eGsComp e2eGsMaxAcc e2eGsLeaks e2eGsCorrs)
open _root_.CryptoGames.SM (pGet)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx liftVar)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW recv_reachNF
  get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr (sat_gsShpK_succ
  sat_kindSessHShp_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (pair_armShpIn_reassoc
  sat_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

section Ij

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem ijCore_shp (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
          GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨⟨_, hx⟩, _⟩, _ => sat_gsShpK_succ hx.1) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun
      | .cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => by
        dsimp only [liftE2EExpr, Expr.eval, pGet, e2eGsSt, Expr.v1, liftVar, Env.get]
        cases p <;> [exact hx.2.1; exact hx.2.2]) ?_
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (Re := fun _ (o : (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvOutT ℓ)).denote) => ∀ v, o = some v →
      GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hy⟩ => hy)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _ => sat_gsShpK_succ hx.1) ?_
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _ =>
        sat_gsShpK_succ hx.1) ?_
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons v (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, hv⟩, _⟩, _⟩, hW => ?_
    obtain ⟨-, hv2, hv3⟩ := hv v rfl
    exact sat_e2eAcceptE (MP := MP) hk q _ _ _ _ _ hx.1
      (Nat.le_trans hv2 (Nat.le_add_right _ _)) (Nat.le_trans hv3 (Nat.le_add_left _ _)) hW
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _ => ?_
    dsimp only [liftE2EExpr, Expr.eval, recvResultRejE, e2eGsSetWin, e2eGsSt, e2eGsMk, e2eGsB,
      e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
      e2eGsLeaks, e2eGsCorrs, liftVar, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    have h' := sat_gsShpK_succ hx.1; exact ⟨h'.1, h'.2.1, trivial, h'.2.2.2⟩

private theorem runLiftedIjCore_shp (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {ijArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))}
    (hgs : KESuppNF S ℓ MP w hw A P gsE
      (fun _ gs => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  unfold runLiftedIjCore
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs (fun _ _ _ _ => trivial) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  iterate 4
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  exact HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (ijCore_shp hRecv k q qep hk) fun
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
      ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
        get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

end Ij

theorem ijArmShp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
    {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    IjArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrIjArmC
  refine HaltedKindKSupp.KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedIjCore_shp hRecv k q qep hk
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1)) ?_
  exact HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => ⟨hy, fun _ => sat_kindSessHShp_succ hx.2.1⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj
