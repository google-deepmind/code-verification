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

Untrusted, proofs only. Proves `HaltedKindStepShp.IjArmShp` from `DrReceiveSemNF` (the same
hypothesis as `HaltedKindDrRecvTailSem.drIjArmReachNF`). The inject arm keeps the session handle;
its lifted core returns the input game state (refusals / receive failure / epoch overflow), the
input state with `win := true`, or `e2eAcceptE` of the input state at the received position
`(t', i')`. `DrReceiveSemNF` at `epMax = k` bounds `t' ≤ k + 1` and `i' ≤ 2 ^ 32`, which is what
the accept step needs for the `k + 1` shape. The walk mirrors `drIjArmReachNF`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig smRT GhostStT B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos compKindIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le kindSessHShp kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK ArmShpIn
  ArmShpPost IjArmShp)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrIjArmC
  ijCoreUnlifted runLiftedIjCore wk6Ren e2eDlArgT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW recv_reachNF
  get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr (sat_gsShpK_succ
  sat_kindSessHShp_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (pair_armShpIn_reassoc
  sat_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-- Evaluation simp set for the receive-arm bookkeeping expressions. -/
local macro "ijs_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] $(loc)?)

/-- `simpa` with the receive-arm evaluation simp set. -/
local macro "ijs_simpa" " using " e:term : tactic =>
  `(tactic| simpa [liftE2EExpr, Expr.eval, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultAccE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin, CryptoGames.SM.pGet, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMk, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsB, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsIdx, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsComp, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsLeaks, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs, GsWFW, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ReductionDsl.Env.get] using $e)

/-- Setting the `win` flag keeps the shape (stepping `k` to `k + 1`). -/
theorem sat_gsShpK_setWin {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {g : (gsAtomicTy ℓ Pt).denote} (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) g) (wv : Bool) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) (g.1, g.2.1, wv, g.2.2.2) :=
  have h' := sat_gsShpK_succ h
  ⟨h'.1, h'.2.1, trivial, h'.2.2.2⟩

section Ij

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option linter.unusedSimpArgs false in
/-- The `win`-flag reject leaf of the inject arm (`(rej, setWin gs3 true)`). -/
theorem ijWinRej_shp (k : ℕ) {a b c d : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (a :: b :: c ::
      .prod (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ) d :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1) :
    KESuppNF S ℓ MP w hw A P
      (liftE2EExpr (Pt := Pt) (Expr.pair
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.smRRecvE
          (.some Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.recvResultRejE))
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSetWin (.fst .v3) (.bool true)) :
          Expr (drOO ℓ MP) _ (.prod (CryptoVerification.E2E.Costed.smRT
            CryptoVerification.E2E.Costed.GhostStT)
            (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ))))
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) :=
  HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => by
    match ρ, hP ρ h with
    | .cons _ (.cons _ (.cons _ (.cons ⟨g, _⟩ _))), hx =>
      intro _
      exact sat_gsShpK_setWin hx true

set_option linter.unusedSimpArgs false in
/-- The lifted inject core preserves the game-state shape (under the `GsWFW (k + 1)` antecedent),
stepping `k` to `k + 1`. -/
theorem ijCore_shp (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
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
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => exact h
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ _, ⟨⟨_, hx⟩, _⟩ =>
      intro _
      exact sat_gsShpK_succ hx.1
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256,
      .prod (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ (.cons ⟨⟨⟨gA, gB⟩, _⟩, p, _⟩ _), ⟨⟨⟨_, hx⟩, _⟩, _⟩ =>
      have hw := hx.2
      simp only [GsWFW] at hw
      cases p
      · ijs_simpa using hw.1
      · ijs_simpa using hw.2
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (Re := fun _ (o : (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvOutT ℓ)).denote) => ∀ v, o = some v →
      GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_ ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hy⟩ => exact hy
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩ =>
      intro _
      exact sat_gsShpK_succ hx.1
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      intro _
      exact sat_gsShpK_succ hx.1
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons v (.cons r1 (.cons r2 (.cons g3 ρr))),
        ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, hv⟩, _⟩, _⟩ =>
      obtain ⟨-, hv2, hv3⟩ := hv v rfl
      intro hW
      exact sat_e2eAcceptE (MP := MP) hk q _ _ _ _ _ hx.1
        (Nat.le_trans hv2 (Nat.le_add_right _ _))
        (Nat.le_trans hv3 (Nat.le_add_left _ _)) hW
  · exact ijWinRej_shp k fun ρ h => match ρ, h with
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => hx.1

/-- `runLiftedIjCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`ijCore_shp`. -/
theorem runLiftedIjCore_shp (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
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
  have htr : KESuppNF S ℓ MP w hw A P ijArgE (fun _ _ => True) := fun _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs htr fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (ijCore_shp hRecv k q qep hk)
    fun ρ' h => ?_
  match ρ', h with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
    exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
      get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

end Ij

section Arm

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

/-- **Inject arm shape** (`IjArmShp`), given the DR receive semantics. -/
theorem ijArmShp
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    IjArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrIjArmC
  refine HaltedKindKSupp.KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedIjCore_shp hRecv k q qep hk
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx.1
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => exact ⟨hy, fun _ => sat_kindSessHShp_succ hx.2.1⟩

end Arm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj
