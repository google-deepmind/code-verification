/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CrArmShp` in the exported statement)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl

/-!
# Corr arm shape (`CrArmShp`, #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le kindSessHShp kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK CrArmShp)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrCrArmC
  crCoreUnlifted runLiftedCrCore wk6Ren e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRCorrE e2eGsSt e2eAfterCorrAllowedE
  e2eLeakE e2eGsMk e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx e2eGsTL e2eGsTrans e2eGsChall e2eGsComp
  e2eGsMaxAcc e2eGsLeaks e2eGsCorrs)
open _root_.CryptoGames.SM (pGet maxOptE maxN leN)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftVar)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (pair_armShpIn_reassoc)

theorem sat_gsShpK_succ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {gs : (gsAtomicTy ℓ Pt).denote} (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) gs :=
  sat_mono (aEnc ℓ Pt) _ _ _ gs
    (kindUniformShp_le le_rfl le_rfl (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) _) _) h

theorem sat_kindSessHShp_succ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {sh : (sessHTy ℓ Pt).denote} (h : Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh) :
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh :=
  sat_mono (aEnc ℓ Pt) _ _ _ sh (kindSessHShp_le ℓ (Nat.le_succ k)) h

section Cr

private theorem sat_gsShpK_afterCorr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {g : (gsAtomicTy ℓ Pt).denote} (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) g) {m e : ℕ} (pb : Bool)
    (hm : m ≤ k + 1 + 2 ^ 32) (he : e ≤ k + 1 + 2 ^ 32) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1))
      (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, some m, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1,
        g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1, m :: g.2.2.2.2.2.2.2.2.2.2.1,
        (pb, e) :: g.2.2.2.2.2.2.2.2.2.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, -, -⟩ := sat_gsShpK_succ h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨hl1, hl2⟩, ⟨hc1, hc2⟩⟩ := h
  refine ⟨h1, h2, h3, h4, h5, hm, h7, h8, h9, h10, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals dsimp only [gsShpK, kindUniformShp] at hl1 hl2 hc1 hc2 ⊢
  · simp only [List.length_cons]; omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm
    · exact Nat.le_trans (hl2 x hx) (by omega : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32)
  · simp only [List.length_cons]; omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨trivial, he⟩
    · exact ⟨trivial, Nat.le_trans (hc2 x hx).2 (by omega : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32)⟩

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem crCore_shp (k q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · exact HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨⟨_, hx⟩, _⟩ => sat_gsShpK_succ hx
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_
    match ρ, h with
    | .cons ⟨⟨⟨gA, gB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, trs, chall, comp, mx, leaks, corrs⟩, p⟩ _,
        ⟨⟨_, hx⟩, _⟩ =>
      simp only [liftE2EExpr, Expr.eval, smRCorrE, pGet, e2eGsSt, Expr.v0, Expr.v1,
        e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
        e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftVar, Env.get,
        maxOptE, maxN, leN]
      obtain ⟨hA, hB⟩ : eA ≤ k + 2 ^ 32 ∧ eB ≤ k + 2 ^ 32 := hx.2.2.2.1
      have hk1 : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32 := Nat.add_le_add_right (Nat.le_succ k) _
      have hA' : (eA : ℕ) ≤ k + 1 + 2 ^ 32 := Nat.le_trans hA hk1
      have hB' : (eB : ℕ) ≤ k + 1 + 2 ^ 32 := Nat.le_trans hB hk1
      refine sat_gsShpK_afterCorr hx p ?_ ?_
      · rcases tL with _ | x
        · dsimp only; split <;> first | exact hA' | exact hB'
        · have hX : (x : ℕ) ≤ k + 1 + 2 ^ 32 := Nat.le_trans hx.2.2.2.2.2.1 hk1
          dsimp only; split_ifs <;> first | exact hA' | exact hB' | exact hX
      · split <;> first | exact hA' | exact hB'

private theorem runLiftedCrCore_shp (k q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {crArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      .bool}
    (hgs : HaltedKindKSupp.KESuppNF S ℓ MP w hw A P gsE
      (fun _ gs => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs)) :
    KSuppNF S ℓ MP w hw A P (runLiftedCrCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE crArgE)
      (fun _ y => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  unfold runLiftedCrCore
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs (fun _ _ _ _ => trivial) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  iterate 4
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  exact HaltedKindKSuppRen.KSuppNF.renComp wk6Ren (crCore_shp k q) fun
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
      ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
        get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

end Cr

theorem crArmShp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
    {hWin : RAMWordWindow w} {cap : ℕ} : CrArmShp S ℓ Pt MP w hWin cap := by
  intro k q _ _ Γ P gsE shE argE hin
  unfold haltedDrCrArmC
  refine HaltedKindKSupp.KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (runLiftedCrCore_shp k q (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1.1)) ?_
  exact HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => ⟨fun _ => hy, fun _ => sat_kindSessHShp_succ hx.2.1⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr
