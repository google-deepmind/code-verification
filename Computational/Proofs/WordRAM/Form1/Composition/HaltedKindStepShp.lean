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

/-!
# Shape arms of the halted DR step (`HaltedKindStepShp`, #66 Track B)

Untrusted, proofs only. Step `stepC_shp_le` (the `hStepShp` premise of
`HaltedKindArmShp.kindHandleShpNF`) is reduced, via `HaltedKindStepWalk.stepGenC_KSuppNF_of_arms`
and the post trick (walk `KindReachSem m y.2 → Sat (kindReachShp (qTot - m)) y.2`, then conjoin
with the semantic step triple), to five **arm shape statements**:

* `TrArmShp` (`haltedDrTrArmC`), `ChArmShp` (`haltedDrChArmC`),
* `DlArmShp` / `IjArmShp` / `CrArmShp` (`haltedDrDlArmC` / `haltedDrIjArmC` / `haltedDrCrArmC`),
  combined into `RecvTailShp` by `recvTailShp_of_arms`.

Each arm statement is generic over the context (`Γ`, `P`, `gsE`, `shE`, `argE`), in the style of
`HaltedKindDrRecvTailSem`:

* **pre** (`ArmShpIn k`): the input game state `gs` has shape `gsShpK k` and `GsWFW k`; the input
  session handle `sh` has shape `kindSessHShp ℓ k` and `ShTrackWF ℓ`;
* **post** (`ArmShpPost k`): *if* the output `gs'` is `GsWFW (k + 1)`, it has shape
  `gsShpK (k + 1)`; *if* the output `sh'` is `ShTrackWF ℓ`, it has shape `kindSessHShp ℓ (k + 1)`.
  The antecedents are provided by the semantic step triple at the call site, so the arm walks need
  only size/list-length reasoning plus these semantic facts.
-/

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

/-! ## Arm shape pre / post -/

/-- Shape of the atomic game state `gs` after `k` steps (the `gsShp` slot of
`HaltedKindReachSplit.kindDrvShpK`). -/
@[expose] def gsShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (gsAtomicTy ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _

/-- **Arm pre** at step bound `k`: shape and semantic facts of the input `gs` and `sh`. -/
@[expose] def ArmShpIn (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (gs : (gsAtomicTy ℓ Pt).denote) (sh : (sessHTy ℓ Pt).denote) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs) ∧
    (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh)

/-- **Arm post** at step bound `k`: the output `gs'` / `sh'` have the `k + 1` shapes, each under
its semantic antecedent (supplied at the call site by the semantic step triple). -/
@[expose] def ArmShpPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (y : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) : Prop :=
  (GsWFW (k + 1) y.2.1 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2.1) ∧
    (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) y.2.2)

/-- **Ghost-slot shape from `GhostSnapWFW`**: below the `2 ^ 144` epoch ceiling, a well-formed
ghost fits the `gsShpK` base slot `(2 ℓ + 2 ^ 21, 18 ℓ + 2 ^ 25)` (shared by all arm walks). -/
theorem gsWFW_sat_ghostSt {ℓ k : ℕ} {Pt : Type} [BitCodec Pt] (hk : k ≤ 2 ^ 144)
    {g : GhostState Bytes} (hg : GhostSnapWFW k g) :
    Sat (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g :=
  sat_mono (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 20, 2 ^ 25)
    (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g
    (show 2 ^ 20 ≤ 2 * ℓ + 2 ^ 21 ∧ 2 ^ 25 ≤ 18 * ℓ + 2 ^ 25 by omega)
    (ghostSnapWFW_sat_ghostSt hk hg)

/-! ## The five arm statements -/

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ)

set_option hygiene false in
/-- Local abbreviation for the E2E op set. -/
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the answer predicate. -/
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Transmit arm** shape statement (`trArmC` of the step ops is `haltedDrTrArmC … q (2 + 1) qep`). -/
@[expose] def TrArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (trArgAtomicTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

/-- **Challenge arm** shape statement (`chArmC` of the step ops is `haltedDrChArmC … q (2 + 1) qep`). -/
@[expose] def ChArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (chArgAtomicTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

/-- **Deliver arm** shape statement. -/
@[expose] def DlArmShp : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

/-- **Inject arm** shape statement. -/
@[expose] def IjArmShp : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (B 32))),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

/-- **Corr arm** shape statement. -/
@[expose] def CrArmShp : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ .bool),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => ArmShpPost ℓ k y)

/-- **Receive tail** shape statement (the recvTail obligation of the step skeleton). -/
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

/-! ## The receive tail from its arms -/

section Tail

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

/-- **`RecvTailShp` from the three receive-arm statements.** -/
theorem recvTailShp_of_arms (hDl : DlArmShp S ℓ Pt MP w hWin cap)
    (hIj : IjArmShp S ℓ Pt MP w hWin cap) (hCr : CrArmShp S ℓ Pt MP w hWin cap) :
    RecvTailShp S ℓ Pt MP w hWin cap := by
  intro k q qep hcap hk Γ P gsE shE tailE hin
  have htl : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      tailE (fun _ _ => True) :=
    fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair hin htl
    (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) => ArmShpIn ℓ k x.1.1 x.1.2)
    fun _ _ _ _ h _ => h
  unfold haltedDrRecvTailC
  refine HaltedKindKSupp.KSuppNF.bind h0 ?_
  refine HaltedKindKSupp.KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_ ?_
  · refine hDl k q hcap hk _ _ _ _ _
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
    match ρ, h with
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx
  · refine HaltedKindKSupp.KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine hIj k q qep hcap hk _ _ _ _ _
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx
    · refine hCr k q hcap hk _ _ _ _ _
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx

end Tail

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
