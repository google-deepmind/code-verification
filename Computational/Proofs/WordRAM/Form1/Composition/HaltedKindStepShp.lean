/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`GsWFW`, `ShTrackWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`haltedDrTrArmC`, `haltedDrChArmC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`kindUniformShp`, `kindSessHShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

/-! # Shape arms of the halted DR step (`HaltedKindStepShp`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig smRT GhostStT B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (ghostSnapWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy smRecvTailTy
  haltedDrDlArmC haltedDrIjArmC haltedDrCrArmC haltedDrRecvTailC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (haltedDrTrArmC haltedDrChArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy chArgAtomicTy)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)

@[expose] def gsShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (gsAtomicTy ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _

@[expose] def ArmShpIn (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (gs : (gsAtomicTy ℓ Pt).denote) (sh : (sessHTy ℓ Pt).denote) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs) ∧
    (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh)

@[expose] def ArmShpPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (y : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) : Prop :=
  (GsWFW (k + 1) y.2.1 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2.1) ∧
    (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) y.2.2)

theorem gsWFW_sat_ghostSt {ℓ k : ℕ} {Pt : Type} [BitCodec Pt] (hk : k ≤ 2 ^ 144)
    {g : GhostState Bytes} (hg : GhostSnapWFW k g) :
    Sat (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g :=
  sat_mono (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 20, 2 ^ 25)
    (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g
    (show 2 ^ 20 ≤ 2 * ℓ + 2 ^ 21 ∧ 2 ^ 25 ≤ 18 * ℓ + 2 ^ 25 by omega)
    (ghostSnapWFW_sat_ghostSt hk hg)

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ)

set_option hygiene false in
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

@[expose] def TrArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (trArgAtomicTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

@[expose] def ChArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (chArgAtomicTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

@[expose] def DlArmShp : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

@[expose] def IjArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

@[expose] def CrArmShp : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ .bool),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

@[expose] def RecvTailShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (tailE : Expr KO Γ (smRecvTailTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => ArmShpPost ℓ k y)

end Stmts

theorem recvTailShp_of_arms {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    (hDl : DlArmShp S ℓ Pt MP w hWin cap) (hIj : IjArmShp S ℓ Pt MP w hWin cap)
    (hCr : CrArmShp S ℓ Pt MP w hWin cap) :
    RecvTailShp S ℓ Pt MP w hWin cap := by
  intro k q qep hcap hk Γ P gsE shE tailE hin
  unfold haltedDrRecvTailC
  refine HaltedKindKSupp.KSuppNF.bind (HaltedKindKSuppCong.KESuppNF.pair hin
    (fun _ _ _ _ => trivial)
    (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote) =>
      ArmShpIn ℓ k x.1.1 x.1.2) fun _ _ _ _ h _ => h) ?_
  refine HaltedKindKSupp.KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0])
    (hDl k q hcap hk _ _ _ _ _ (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => hx)) ?_
  exact HaltedKindKSupp.KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
    (hIj k q qep hcap hk _ _ _ _ _ (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx))
    (hCr k q hcap hk _ _ _ _ _ (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx))

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
