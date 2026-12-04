/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eRecTy`, `e2eTrivialE`, `e2eAcceptE`, `e2eChallContainsE`, `e2eRecPos`, `smRRecvE`, `recvResultAccE` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`gsAtomicTy`, `e2eDlArgT`, `e2eR1T`, `e2eR2T`, `e2eR3T`, `e2eTTop` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
-- proof-setup: allow-public-import (`liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`liftCtx`, `liftVar` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported statements)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Pure bookkeeping leaves for `Ij` and `Dl` `KCOK` (`HaltedKindIjLeavesKEOK`, `#66` GENERIC-KOK)

Untrusted, proofs only. Certifies the op-free (`B = 0`) pure `e2eOps` leaves shared by the inject
and deliver `KCOK` arms:
* `ijTriv_keok_gen` / `ijTriv_keok` (`e2eTrivialE` leaf of `drIjArmC`, `B = 0`);
* `ijAcc_keok_gen` / `ijAcc_keok` (accept return leaf of `drIjArmC`, `B = 0`);
* `dlAcc_keok_gen` / `dlAcc_keok` (accept return leaf of `drDlArmC`, `B = 0`).

Each leaf is proved on a minimal 2- or 3-variable frame (avoiding any `EnvSat` assumption on
unread `.tbl` slots of the outer arm frames) via `KEOK.pure_aExpr_cost_dep` with `C = 0`, and
pulled back to arbitrary frames via `KEOK.renExpr` + `liftE2EExpr_renExpr`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Sig Ty Var atomicPureOps atomicSig)
open _root_.CryptoGames.SM (boolEq healedByE leN maxAccGet maxAccSet maxN orE otherE pGet pSet
  posEpoch posEq posIdx posSender)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get_succ AEnv.get_zero EnvSat
  OpHooks Sat Shp aExpr loopOk)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessPureHooks sessPureHooks_sound)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eDeleteE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx
  e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecPos e2eRecTy
  e2eTrivialE recvResultAccE smRRecvE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eDlArgT e2eR1T e2eR2T e2eR3T
  e2eTTop gsAtomicTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep
  sat_shpOf shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KEOK.renExpr
  isPure_liftE2E liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (liftE2EExpr_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)

/-! ## §1. Shape algebra and `loopOk` for filter `foldrB` loops (`e2eDeleteE`) -/

section LoopFilter

private theorem shp_max_zero_right {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s (Shp.zero t) = s
  | .base _, (a, b) => Prod.ext (Nat.max_zero a) (Nat.max_zero b)
  | .unit, () => rfl
  | .bool, () => rfl
  | .nat, a => Nat.max_zero a
  | .opt t, s => shp_max_zero_right t s
  | .prod t u, (a, b) => Prod.ext (shp_max_zero_right t a) (shp_max_zero_right u b)
  | .sum t u, (a, b) => Prod.ext (shp_max_zero_right t a) (shp_max_zero_right u b)
  | .list t, (n, s) => Prod.ext (Nat.max_zero n) (shp_max_zero_right t s)
  | .tbl t, s => shp_max_zero_right t s

private theorem shp_max_zero_left {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t (Shp.zero t) s = s
  | .base _, (a, b) => Prod.ext (Nat.zero_max a) (Nat.zero_max b)
  | .unit, () => rfl
  | .bool, () => rfl
  | .nat, a => Nat.zero_max a
  | .opt t, s => shp_max_zero_left t s
  | .prod t u, (a, b) => Prod.ext (shp_max_zero_left t a) (shp_max_zero_left u b)
  | .sum t u, (a, b) => Prod.ext (shp_max_zero_left t a) (shp_max_zero_left u b)
  | .list t, (n, s) => Prod.ext (Nat.zero_max n) (shp_max_zero_left t s)
  | .tbl t, s => shp_max_zero_left t s

private theorem shp_max_idem {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s s = s
  | .base _, (a, b) => Prod.ext (Nat.max_self a) (Nat.max_self b)
  | .unit, () => rfl
  | .bool, () => rfl
  | .nat, a => Nat.max_self a
  | .opt t, s => shp_max_idem t s
  | .prod t u, (a, b) => Prod.ext (shp_max_idem t a) (shp_max_idem u b)
  | .sum t u, (a, b) => Prod.ext (shp_max_idem t a) (shp_max_idem u b)
  | .list t, (n, s) => Prod.ext (Nat.max_self n) (shp_max_idem t s)
  | .tbl t, s => shp_max_idem t s

private theorem shp_sub_self {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.sub t s s = Shp.zero t
  | .base _, (a, b) => Prod.ext (Nat.sub_self a) (Nat.sub_self b)
  | .unit, () => rfl
  | .bool, () => rfl
  | .nat, a => Nat.sub_self a
  | .opt t, s => shp_sub_self t s
  | .prod t u, (a, b) => Prod.ext (shp_sub_self t a) (shp_sub_self u b)
  | .sum t u, (a, b) => Prod.ext (shp_sub_self t a) (shp_sub_self u b)
  | .list t, (n, s) => Prod.ext (Nat.sub_self n) (shp_sub_self t s)
  | .tbl t, s => shp_sub_self t s

private theorem shp_addMul_zero {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t) (j : ℕ), Shp.addMul t s j (Shp.zero t) = s
  | .base _, (a, b), j => by
    show (a + j * 0, b + j * 0) = (a, b)
    simp
  | .unit, (), _ => rfl
  | .bool, (), _ => rfl
  | .nat, a, j => by show a + j * 0 = a; simp
  | .opt t, s, j => shp_addMul_zero t s j
  | .prod t u, (a, b), j => Prod.ext (shp_addMul_zero t a j) (shp_addMul_zero u b j)
  | .sum t u, (a, b), j => Prod.ext (shp_addMul_zero t a j) (shp_addMul_zero u b j)
  | .list t, (n, s), j => Prod.ext (by show n + j * 0 = n; simp) (shp_addMul_zero t s j)
  | .tbl t, s, j => shp_addMul_zero t s j

/-- Discharges `loopOk` (via the `K·δ` growth branch `Or.inr`) on a filter-style `foldrB` loop
`.foldrB K l .nil (.ite condE (.cons .v0 .v1) .v1)` whose accumulator grows by at most `1` element
per step while preserving element shape `elemShp`. -/
private theorem loopOk_filter_list {S₀ : Sig} {w : ℕ} (t : Ty S₀) (elemShp : Shp t)
    (m : ℕ) (hm : Fits w (m + 1))
    (Pcond : Shp (.list t) → Prop) (hcond : ∀ s, Pcond s) :
    loopOk (.list t)
      (fun s : Shp (.list t) =>
        (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
         Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True))
      ((0 : ℕ), Shp.zero t) m (fun _ => True) := by
  let B : Shp (.list t) → Shp (.list t) × Prop := fun s =>
    (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
     Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True)
  have hBz : (B ((0 : ℕ), Shp.zero t)).1 = ((1 : ℕ), elemShp) := by
    show (Max.max 1 0, Shp.max t (Shp.max t elemShp (Shp.zero t)) (Shp.zero t)) = (1, elemShp)
    rw [shp_max_zero_right, shp_max_zero_right]
    rfl
  have hInv : Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1 =
      ((1 : ℕ), elemShp) := by
    rw [hBz]
    show (Max.max 0 1, Shp.max t (Shp.zero t) elemShp) = (1, elemShp)
    rw [shp_max_zero_left]
    rfl
  have hBInv : (B ((1 : ℕ), elemShp)).1 = ((2 : ℕ), elemShp) := by
    show (Max.max 2 1, Shp.max t (Shp.max t elemShp elemShp) elemShp) = (2, elemShp)
    rw [shp_max_idem, shp_max_idem]
    rfl
  have hSub : Shp.sub (.list t) (B ((1 : ℕ), elemShp)).1 ((1 : ℕ), elemShp) =
      ((1 : ℕ), Shp.zero t) := by
    rw [hBInv]
    show (2 - 1, Shp.sub t elemShp elemShp) = (1, Shp.zero t)
    rw [shp_sub_self]
  have hAdd : ∀ r : ℕ, Shp.addMul (.list t) ((1 : ℕ), elemShp) r ((1 : ℕ), Shp.zero t) =
      (1 + r, elemShp) := fun r => by
    show (1 + r * 1, Shp.addMul t elemShp r (Shp.zero t)) = (1 + r, elemShp)
    rw [Nat.mul_one, shp_addMul_zero]
  refine Or.inr ⟨trivial, fun j hj => ?_⟩
  change (B (Shp.addMul (.list t)
        (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1) j
        (Shp.sub (.list t)
          (B (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)).1
          (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)))).2 ∧
      Shp.Le (.list t)
        (B (Shp.addMul (.list t)
          (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1) j
          (Shp.sub (.list t)
            (B (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)).1
            (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)))).1
        (Shp.addMul (.list t)
          (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1) (j + 1)
          (Shp.sub (.list t)
            (B (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)).1
            (Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1)))
  rw [hInv, hSub, hAdd j, hAdd (j + 1)]
  refine ⟨⟨hcond _, ⟨trivial, trivial, by simp only [Fits] at hm ⊢; omega⟩, trivial⟩, ?_⟩
  show Max.max ((1 + j) + 1) (1 + j) ≤ 1 + (j + 1) ∧
    Shp.Le t (Shp.max t (Shp.max t elemShp elemShp) elemShp) elemShp
  rw [shp_max_idem, shp_max_idem]
  exact ⟨by omega, Computational.Proofs.WordRAM.Compile.NatRange.le_refl t elemShp⟩

end LoopFilter

/-! ## §2. Frame definitions and lifted pure/renaming helpers -/

/-- Receive output tuple `GhostStT × (nat × (nat × PlainT))` bound at `.v0` in `Dl` and `Ij`. -/
abbrev e2eRecvOutT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

/-- The 10-slot `e2eSig ℓ` frame at the `triv` and `acc` leaves of `ijCore_kcok`. -/
abbrev ijLeafCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), CryptoVerification.E2E.Costed.BV256,
   .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

/-- The 10-slot `e2eSig ℓ` frame at the `acc` leaf of `dlCore_kcok`. -/
abbrev dlAccCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), CryptoVerification.E2E.Costed.BV256,
   e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem envFitsW_get {S₀ : Sig} {w₀ : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (ρ : Env Γ),
      EnvFitsW w₀ enc ρ → ∀ v : Var Γ t, ValFitsW w₀ enc t (ρ.get v)
  | _ :: _, _, .cons _ _, h, .zero => h.1
  | _ :: _, _, .cons _ ρ, h, .succ v => envFitsW_get ρ h.2 v

private theorem keok_liftPure_zero (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ t)
    (hp : ExprOps IsInlE2EOp e)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps
      (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) (fun _ _ => True) 0 := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ)
    (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le)
    (fun _ _ _ _ => trivial)

/-! ### Minimal 2-variable and 3-variable frames & renaming pullbacks -/

private abbrev ijMinCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private abbrev dlMinCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private def ren2 {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))) :
    ∀ {u}, Var (ijMinCtx ℓ) u → Var Γ u := fun v => by
  cases v with
  | zero => exact vOut
  | succ v => cases v with
    | zero => exact vGsArg
    | succ v => exact nomatch v

private def lren2 {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))) :
    ∀ {u}, Var (liftCtx (Pt := Pt) (ijMinCtx ℓ)) u → Var (liftCtx (Pt := Pt) Γ) u := fun v => by
  cases v with
  | zero => exact liftVar vOut
  | succ v => cases v with
    | zero => exact liftVar vGsArg
    | succ v => exact nomatch v

private def ren3 {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vRec : Var Γ (e2eRecTy ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))) :
    ∀ {u}, Var (dlMinCtx ℓ) u → Var Γ u := fun v => by
  cases v with
  | zero => exact vOut
  | succ v => cases v with
    | zero => exact vRec
    | succ v => cases v with
      | zero => exact vGsArg
      | succ v => exact nomatch v

private def lren3 {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vRec : Var Γ (e2eRecTy ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))) :
    ∀ {u}, Var (liftCtx (Pt := Pt) (dlMinCtx ℓ)) u → Var (liftCtx (Pt := Pt) Γ) u := fun v => by
  cases v with
  | zero => exact liftVar vOut
  | succ v => cases v with
    | zero => exact liftVar vRec
    | succ v => cases v with
      | zero => exact liftVar vGsArg
      | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem lren2_liftVar {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {u} (v : Var (ijMinCtx ℓ) u) :
    lren2 (Pt := Pt) vOut vGsArg (liftVar v) = liftVar (ren2 vOut vGsArg v) := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem lren2_get {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    (ρ' : Env (liftCtx (Pt := Pt) Γ))
    ⦃u⦄ (v : Var (liftCtx (Pt := Pt) (ijMinCtx ℓ)) u) :
    ρ'.get (lren2 vOut vGsArg v) =
      (Env.cons (ρ'.get (liftVar vOut)) (.cons (ρ'.get (liftVar vGsArg)) .nil)).get v := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem lren3_liftVar {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vRec : Var Γ (e2eRecTy ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {u} (v : Var (dlMinCtx ℓ) u) :
    lren3 (Pt := Pt) vOut vRec vGsArg (liftVar v) = liftVar (ren3 vOut vRec vGsArg v) := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem lren3_get {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vRec : Var Γ (e2eRecTy ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    (ρ' : Env (liftCtx (Pt := Pt) Γ))
    ⦃u⦄ (v : Var (liftCtx (Pt := Pt) (dlMinCtx ℓ)) u) :
    ρ'.get (lren3 vOut vRec vGsArg v) =
      (Env.cons (ρ'.get (liftVar vOut))
        (.cons (ρ'.get (liftVar vRec)) (.cons (ρ'.get (liftVar vGsArg)) .nil))).get v := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => exact nomatch v

private def ijMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (ijMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2) .nil)

private def dlMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (dlMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)))
      (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))).2) .nil))

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_ijMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)))
    (hgs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    EnvSat (aEnc ℓ Pt) (ijMinEps k ρ) ρ := by
  match ρ, hgs with
  | .cons _ (.cons _ .nil), hgs =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_dlMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ)))
    (hgs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1) :
    EnvSat (aEnc ℓ Pt) (dlMinEps k ρ) ρ := by
  match ρ, hgs with
  | .cons _ (.cons _ (.cons _ .nil)), hgs =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

/-! ## §3. Base 2-slot / 3-slot `KEOK` proofs -/

private theorem ijTriv_min_keok (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt)
        (e2eTrivialE (O' := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := ijMinCtx ℓ) q (2 + 1) (.fst .v1)
          (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (ijMinEps k) _ ?hp ?henv ?hok ?hcw
  case hp =>
    simp only [ExprOps, orE, otherE, boolEq, posSender, posEpoch, posIdx, posEq, healedByE, leN,
      e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL, e2eRecPos,
      Expr.v0, Expr.v1, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, orE, otherE, boolEq, posSender, posEpoch, posIdx,
      posEq, healedByE, leN, e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL,
      e2eRecPos, Expr.v0, Expr.v1, and_self]
  case henv =>
    intro ρ hgs _
    exact envSat_ijMinEps k ρ hgs
  case hok =>
    intro ρ _ _
    dsimp only [orE, otherE, boolEq, posSender, posEpoch, posIdx, posEq, healedByE, leN,
      e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL, e2eRecPos,
      Expr.v0, Expr.v1, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
      ijMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
    and_intros
    all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega)

private theorem ijAcc_min_keok (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := ijMinCtx ℓ)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.some (.snd (.snd (.snd .v0)))))))
          (e2eAcceptE q (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (ijMinEps k) _ ?hp ?henv ?hok ?hcw
  case hp =>
    simp only [ExprOps, otherE, boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch, posIdx,
      maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eAcceptE, e2eDeleteE, e2eRecPos, e2eGsMk,
      e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp,
      e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, otherE, boolEq, posSender, pGet, pSet, maxN, leN,
      posEq, posEpoch, posIdx, maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eAcceptE,
      e2eDeleteE, e2eRecPos, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, and_self]
  case henv =>
    intro ρ hgs _
    exact envSat_ijMinEps k ρ hgs
  case hok =>
    have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
    intro ρ _ _
    dsimp only [otherE, boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch, posIdx,
      maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eAcceptE, e2eDeleteE, e2eRecPos, e2eGsMk,
      e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp,
      e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2, liftPureAtomicExpr,
      aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, ijMinEps, gsShpK, kindUniformShp,
      liftCtx, liftVar, liftTy]
    and_intros
    all_goals first
      | trivial
      | (simp only [Fits] at hFq ⊢; omega)
      | exact loopOk_filter_list _ _ (min q k) hm _ (fun _ => by and_intros <;> trivial)

private theorem dlAcc_min_keok (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1)
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := dlMinCtx ℓ)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst .v2) (e2eRecPos .v1))
                .none (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v2) (.fst (.snd .v2)) (.fst .v0) (e2eRecPos .v1))))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (dlMinEps k) _ ?hp ?henv ?hok ?hcw
  case hp =>
    simp only [ExprOps, boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch, posIdx,
      maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eChallContainsE, e2eAcceptE, e2eDeleteE,
      e2eRecPos, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, boolEq, posSender, pGet, pSet, maxN, leN, posEq,
      posEpoch, posIdx, maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eChallContainsE,
      e2eAcceptE, e2eDeleteE, e2eRecPos, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
      e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, and_self]
  case henv =>
    intro ρ hgs _
    exact envSat_dlMinEps k ρ hgs
  case hok =>
    have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
    intro ρ _ _
    dsimp only [boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch, posIdx, maxAccSet,
      maxAccGet, smRRecvE, recvResultAccE, e2eChallContainsE, e2eAcceptE, e2eDeleteE, e2eRecPos,
      e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
      e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2,
      liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, dlMinEps, gsShpK,
      kindUniformShp, liftCtx, liftVar, liftTy]
    and_intros
    all_goals first
      | trivial
      | (simp only [Fits] at hFq ⊢; omega)
      | exact loopOk_filter_list _ _ (min q k) hm _ (fun _ => by and_intros <;> trivial)

/-! ## §4. Frame-generic and specialized leaf theorems (`B = 0`) -/

/-- **Frame-generic `e2eTrivialE` leaf (`B = 0`)** for `drIjArmC`. -/
theorem ijTriv_keok_gen (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (e2eTrivialE (O' := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          q (2 + 1) (.fst (.var vGsArg))
          (.pair (otherE (.fst (.snd (.var vGsArg))))
            (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut))))))))
      (fun _ _ => True) 0 := by
  have hren :
      e2eTrivialE (O' := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        q (2 + 1) (.fst (.var vGsArg))
        (.pair (otherE (.fst (.snd (.var vGsArg))))
          (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut)))))) =
      renExpr (ren2 vOut vGsArg)
        (e2eTrivialE q (2 + 1) (.fst .v1)
          (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))) :=
    rfl
  rw [hren, liftE2EExpr_renExpr _ (ren2 vOut vGsArg) (lren2 vOut vGsArg)
    (lren2_liftVar vOut vGsArg)]
  refine KEOK.renExpr (lren2 vOut vGsArg) (ijTriv_min_keok k q hPt hFq) fun ρ' hp' hρ' => ?_
  refine ⟨.cons (ρ'.get (liftVar vOut)) (.cons (ρ'.get (liftVar vGsArg)) .nil), hP ρ' hp',
    ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
    lren2_get vOut vGsArg ρ', fun _ _ => trivial⟩

/-- **Frame-generic accept leaf (`B = 0`)** for `drIjArmC`. -/
theorem ijAcc_keok_gen (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd (.var vOut)))
              (.fst (.snd (.snd (.var vOut)))) (.some (.snd (.snd (.snd (.var vOut))))))))
          (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
            (.pair (otherE (.fst (.snd (.var vGsArg))))
              (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut)))))))))
      (fun _ _ => True) 0 := by
  have hren :
      Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
          (.some (recvResultAccE (.fst (.snd (.var vOut)))
            (.fst (.snd (.snd (.var vOut)))) (.some (.snd (.snd (.snd (.var vOut))))))))
        (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
          (.pair (otherE (.fst (.snd (.var vGsArg))))
            (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut))))))) =
      renExpr (ren2 vOut vGsArg)
        (.pair
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.some (.snd (.snd (.snd .v0)))))))
          (e2eAcceptE q (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v1)))
              (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))) :=
    rfl
  rw [hren, liftE2EExpr_renExpr _ (ren2 vOut vGsArg) (lren2 vOut vGsArg)
    (lren2_liftVar vOut vGsArg)]
  refine KEOK.renExpr (lren2 vOut vGsArg) (ijAcc_min_keok k q hPt hFq) fun ρ' hp' hρ' => ?_
  refine ⟨.cons (ρ'.get (liftVar vOut)) (.cons (ρ'.get (liftVar vGsArg)) .nil), hP ρ' hp',
    ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
    lren2_get vOut vGsArg ρ', fun _ _ => trivial⟩

/-- **Frame-generic accept leaf (`B = 0`)** for `drDlArmC`. -/
theorem dlAcc_keok_gen (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ))
    (vRec : Var Γ (e2eRecTy ℓ))
    (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd (.var vOut)))
              (.fst (.snd (.snd (.var vOut))))
              (.ite (e2eChallContainsE q (.fst (.var vGsArg)) (e2eRecPos (.var vRec)))
                .none (.some (.snd (.snd (.snd (.var vOut)))))))))
          (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
            (e2eRecPos (.var vRec)))))
      (fun _ _ => True) 0 := by
  have hren :
      Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
          (.some (recvResultAccE (.fst (.snd (.var vOut)))
            (.fst (.snd (.snd (.var vOut))))
            (.ite (e2eChallContainsE q (.fst (.var vGsArg)) (e2eRecPos (.var vRec)))
              .none (.some (.snd (.snd (.snd (.var vOut)))))))))
        (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
          (e2eRecPos (.var vRec))) =
      renExpr (ren3 vOut vRec vGsArg)
        (.pair
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst .v2) (e2eRecPos .v1))
                .none (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v2) (.fst (.snd .v2)) (.fst .v0) (e2eRecPos .v1))) :=
    rfl
  rw [hren, liftE2EExpr_renExpr _ (ren3 vOut vRec vGsArg) (lren3 vOut vRec vGsArg)
    (lren3_liftVar vOut vRec vGsArg)]
  refine KEOK.renExpr (lren3 vOut vRec vGsArg) (dlAcc_min_keok k q hPt hFq) fun ρ' hp' hρ' => ?_
  refine ⟨.cons (ρ'.get (liftVar vOut))
      (.cons (ρ'.get (liftVar vRec)) (.cons (ρ'.get (liftVar vGsArg)) .nil)),
    hP ρ' hp',
    ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
    lren3_get vOut vRec vGsArg ρ', fun _ _ => trivial⟩

/-- **Inject `e2eTrivialE` leaf (`B = 0`)** on the 10-slot `ijLeafCtx ℓ` frame. -/
theorem ijTriv_keok (k q qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (ijLeafCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1 ∧
        (envHd ρ).2.1 ≤ k + 1 ∧ (envHd ρ).2.2.1 ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (e2eTrivialE (O' := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := ijLeafCtx ℓ) q (2 + 1) (.fst .v3)
          (.pair (otherE (.fst (.snd .v3)))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))))
      (fun _ _ => True) 0 := by
  have hFq' : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  refine ijTriv_keok_gen k q hPt hFq' .zero (.succ (.succ (.succ .zero))) fun ρ hp => ?_
  have hg := (hP ρ hp).1
  match ρ, hg with
  | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg

/-- **Inject accept leaf (`B = 0`)** on the 10-slot `ijLeafCtx ℓ` frame. -/
theorem ijAcc_keok (k q qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (_hk : k + 1 ≤ 2 ^ 144)
    (hFq : Fits w (q + qep + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (ijLeafCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1 ∧
        Computational.Proofs.WordRAM.Session.SpkSessOKLib.GhostSnapWFW (k + 1) (envHd ρ).1 ∧
        (envHd ρ).2.1 ≤ k + 1 ∧ (envHd ρ).2.2.1 ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := ijLeafCtx ℓ)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.some (.snd (.snd (.snd .v0)))))))
          (e2eAcceptE q (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3)))
              (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))))
      (fun _ _ => True) 0 := by
  have hFq' : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  refine ijAcc_keok_gen k q hPt hFq' .zero (.succ (.succ (.succ .zero))) fun ρ hp => ?_
  have hg := (hP ρ hp).1
  match ρ, hg with
  | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg

/-- **Deliver accept leaf (`B = 0`)** on the 10-slot `dlAccCtx ℓ` frame (`HaltedKindDlArmKCOK`). -/
theorem dlAcc_keok (k q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (dlAccCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
        (envHd (envTl (envTl (envTl (envTl ρ))))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT)
          (Γ := dlAccCtx ℓ)
          (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3))
                .none (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3))))
      (fun _ _ => True) 0 := by
  refine dlAcc_keok_gen k q hPt hFq .zero (.succ (.succ (.succ .zero)))
    (.succ (.succ (.succ (.succ .zero)))) fun ρ hp => ?_
  have hg := hP ρ hp
  match ρ, hg with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), hg => exact hg

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK
