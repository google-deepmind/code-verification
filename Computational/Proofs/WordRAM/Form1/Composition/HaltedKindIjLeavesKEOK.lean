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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Pure bookkeeping leaves for `Ij` and `Dl` `KCOK` (`HaltedKindIjLeavesKEOK`, `#66` GENERIC-KOK)

Untrusted, proofs only. Certifies the op-free (`B = 0`) pure `e2eOps` leaves `ijTriv_keok`,
`ijAcc_keok_gen`, `ijAcc_keok`, and `dlAcc_keok` on minimal 2- or 3-variable frames pulled back via
`KEOK.renExpr`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.Costed (BV256 GhostStT PlainT e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp Env Expr Sig Ty Var atomicPureOps atomicSig)
open _root_.CryptoGames.SM (boolEq healedByE leN maxAccGet maxAccSet maxN orE otherE pGet pSet
  posEpoch posEq posIdx posSender)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.ExtAssembleC (QueryCode)
open WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open WordRAM.Compile.NatRange (AEnv AEnv.get AEnv.get_succ AEnv.get_zero EnvSat OpHooks
  OpHooks.Sound Sat Shp Shp.Le Shp.addMul Shp.max Shp.sub Shp.zero aExpr le_refl loopOk)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open WordRAM.Session.SessLiftSOK (sessPureHooks sessPureHooks_sound)
open WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar renExpr)
open E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE e2eCompContainsE e2eDeleteE
  e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecPos e2eRecTy e2eTrivialE recvResultAccE
  smRRecvE)
open E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_cost)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy)
open HaltedCompPureKit (compPureGateHooks)
open HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep sat_shpOf shpOf)
open HaltedKindDrRecvSem (noOpE noOpE_exprOps)
open HaltedKindDrSimSOKD (IsInlE2EOp KEOK.ite KEOK.renExpr isPure_liftE2E liftPureAtomicExpr
  pureifyExpr_liftE2EExpr)
open HaltedKindKSuppLift (liftE2EExpr_renExpr)
open HaltedKindSimExpr (KCOK KCOK.ite KEOK KEOK.pair KEOK.pure KEOK.pure_aExpr_cost
  kindUniformShp)
open HaltedKindStepShp (gsShpK)
open Inst1 (compKindIface hwPos)

section LoopFilter

private theorem shp_max_zero_right {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s (Shp.zero t) = s := by
  intro t; induction t <;> intro s <;> simp [Shp.max, Shp.zero, *]

private theorem shp_max_zero_left {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t (Shp.zero t) s = s := by
  intro t; induction t <;> intro s <;> simp [Shp.max, Shp.zero, *]

private theorem shp_max_idem {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s s = s := by
  intro t; induction t <;> intro s <;> simp [Shp.max, *]

private theorem shp_sub_self {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.sub t s s = Shp.zero t := by
  intro t; induction t <;> intro s <;> simp [Shp.sub, Shp.zero, *]

private theorem shp_addMul_zero {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t) (j : ℕ), Shp.addMul t s j (Shp.zero t) = s := by
  intro t; induction t <;> intro s j <;> simp [Shp.addMul, Shp.zero, *]

private theorem loopOk_filter_list {S₀ : Sig} {w : ℕ} (t : Ty S₀) (elemShp : Shp t)
    (m : ℕ) (hm : Fits w (m + 1)) (Pcond : Shp (.list t) → Prop) (hcond : ∀ s, Pcond s) :
    loopOk (.list t)
      (fun s : Shp (.list t) =>
        (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
         Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True))
      ((0 : ℕ), Shp.zero t) m (fun _ => True) := by
  let B : Shp (.list t) → Shp (.list t) × Prop := fun s =>
    (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
     Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True)
  have hInv : Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1 = (1, elemShp) := by
    show (Max.max 0 (Max.max 1 0),
      Shp.max t (Shp.zero t) (Shp.max t (Shp.max t elemShp (Shp.zero t)) (Shp.zero t))) = _
    simp [shp_max_zero_right, shp_max_zero_left]
  have hSub : Shp.sub (.list t) (B ((1 : ℕ), elemShp)).1 ((1 : ℕ), elemShp) = (1, Shp.zero t) := by
    show (Max.max 2 1 - 1, Shp.sub t (Shp.max t (Shp.max t elemShp elemShp) elemShp) elemShp) = _
    simp [shp_max_idem, shp_sub_self]
  have hAdd : ∀ r : ℕ, Shp.addMul (.list t) ((1 : ℕ), elemShp) r ((1 : ℕ), Shp.zero t) =
      (1 + r, elemShp) := fun r => by
    show (1 + r * 1, Shp.addMul t elemShp r (Shp.zero t)) = _; simp [shp_addMul_zero]
  refine Or.inr ⟨trivial, fun j hj => ?_⟩
  change (B (Shp.addMul (.list t) _ j (Shp.sub (.list t) (B _).1 _))).2 ∧
    Shp.Le (.list t) (B (Shp.addMul (.list t) _ j (Shp.sub (.list t) (B _).1 _))).1
      (Shp.addMul (.list t) _ (j + 1) (Shp.sub (.list t) (B _).1 _))
  rw [hInv, hSub, hAdd j, hAdd (j + 1)]
  refine ⟨⟨hcond _, ⟨trivial, trivial, by simp only [Fits] at hm ⊢; omega⟩, trivial⟩, ?_⟩
  show Max.max ((1 + j) + 1) (1 + j) ≤ 1 + (j + 1) ∧
    Shp.Le t (Shp.max t (Shp.max t elemShp elemShp) elemShp) elemShp
  rw [shp_max_idem, shp_max_idem]
  exact ⟨by omega, Computational.Proofs.WordRAM.Compile.NatRange.le_refl t elemShp⟩

end LoopFilter

/-- Receive output tuple `GhostStT × (nat × (nat × PlainT))` bound at `.v0` in `Dl` and `Ij`. -/
abbrev e2eRecvOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod GhostStT (.prod .nat (.prod .nat PlainT))

/-- The 10-slot `e2eSig ℓ` frame at the `triv` and `acc` leaves of `ijCore_kcok`. -/
abbrev ijLeafCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), BV256,
   .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

/-- The 10-slot `e2eSig ℓ` frame at the `acc` leaf of `dlCore_kcok`. -/
abbrev dlAccCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), BV256,
   e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

set_option hygiene false in
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem envFitsW_get {S₀ : Sig} {w₀ : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (ρ : Env Γ),
      EnvFitsW w₀ enc ρ → ∀ v : Var Γ t, ValFitsW w₀ enc t (ρ.get v)
  | _ :: _, _, .cons _ _, h, .zero => h.1
  | _ :: _, _, .cons _ ρ, h, .succ v => envFitsW_get ρ h.2 v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem exprOps_liftPure_of_noOp {P : AtomicPureOp → Prop} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (e : Expr EO Γ t) (hno : noOpE e = true)
    (hp : ExprOps IsInlE2EOp e) :
    ExprOps P (liftPureAtomicExpr (Pt := Pt) e hp) := by
  induction e with
  | op _ _ _ => cases hno
  | _ => dsimp only [noOpE, ExprOps, liftPureAtomicExpr] at hno hp ⊢; try simp_all

private theorem keok_liftNoOp_zero (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ)) (e : Expr EO Γ t)
    (hno : noOpE e = true)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ (hp : ExprOps IsInlE2EOp e) ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) (fun _ _ => True) 0 := by
  have hp : ExprOps IsInlE2EOp e := noOpE_exprOps e hno
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok hp ρ h0 hρ)
    (by rw [heq]; exact exprOps_liftPure_of_noOp e hno hp)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le) (fun _ _ _ _ => trivial)

private abbrev ijMinCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private abbrev dlMinCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private def ren2G {S₀ : Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (v0 : Var Γ a) (v1 : Var Γ b) : ∀ {u}, Var [a, b] u → Var Γ u
  | _, .zero => v0
  | _, .succ .zero => v1

private def ren3G {S₀ : Sig} {a b c : Ty S₀} {Γ : List (Ty S₀)}
    (v0 : Var Γ a) (v1 : Var Γ b) (v2 : Var Γ c) : ∀ {u}, Var [a, b, c] u → Var Γ u
  | _, .zero => v0
  | _, .succ .zero => v1
  | _, .succ (.succ .zero) => v2

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_ren2 {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {k : ℕ}
    (vOut : Var Γ (e2eRecvOutT ℓ)) (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1)
    {eMin : Expr EO (ijMinCtx ℓ) t}
    (hMin : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) eMin) (fun _ _ => True) 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (renExpr (ren2G vOut vGsArg) eMin)) (fun _ _ => True) 0 := by
  rw [liftE2EExpr_renExpr _ (ren2G vOut vGsArg) (ren2G (liftVar vOut) (liftVar vGsArg))
    (fun {_} v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)]
  refine KEOK.renExpr (ren2G (liftVar vOut) (liftVar vGsArg)) hMin fun ρ' hp' hρ' =>
    ⟨.cons (ρ'.get (liftVar vOut)) (.cons (ρ'.get (liftVar vGsArg)) .nil), hP ρ' hp',
      ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
      (fun {_} v => by rcases v with _ | _ | v <;> first | rfl | nomatch v),
      fun _ _ => trivial⟩

private def ijMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (ijMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2) .nil)

omit [DecidableEq Pt] [Zero Pt] in
private theorem ijMinEps_sat {k : ℕ} (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)))
    (hgs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    EnvSat (aEnc ℓ Pt) (ijMinEps k ρ) ρ := by
  match ρ, hgs with
  | .cons _ (.cons _ .nil), hgs =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

private def dlMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (dlMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)))
      (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))).2) .nil))

private abbrev ijTrivMinE (q : ℕ) : Expr EO (ijMinCtx ℓ) .bool :=
  e2eTrivialE (O' := EO) (Γ := ijMinCtx ℓ) q (2 + 1) (.fst .v1)
    (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))

private abbrev ijAccMinE (q : ℕ) :=
  Expr.pair (O := EO) (Γ := ijMinCtx ℓ)
    (smRRecvE (stT := GhostStT)
      (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.some (.snd (.snd (.snd .v0)))))))
    (e2eAcceptE q (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
      (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))

private abbrev dlAccMinE (q : ℕ) :=
  Expr.pair (O := EO) (Γ := dlMinCtx ℓ)
    (smRRecvE (stT := GhostStT)
      (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.ite (e2eChallContainsE q (.fst .v2) (e2eRecPos .v1))
          .none (.some (.snd (.snd (.snd .v0))))))))
    (e2eAcceptE q (.fst .v2) (.fst (.snd .v2)) (.fst .v0) (e2eRecPos .v1))

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_lift_eq {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    {e₁ e₂ : Expr EO Γ t} (h : e₁ = e₂)
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e₂) Q B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e₁) Q B :=
  h ▸ h2

private theorem ijTriv_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (ijTrivMinE (MP := MP) q)) (fun _ _ => True) 0 :=
  keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (ijMinEps k) _ rfl
    (fun ρ hgs _ => ijMinEps_sat ρ hgs)
    (fun _ _ _ _ => by
      dsimp only [ijTrivMinE, orE, otherE, boolEq, posSender, posEpoch, posIdx, posEq, healedByE,
        leN, e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL, e2eRecPos, Expr.v0,
        Expr.v1, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, ijMinEps,
        gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros
      all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega))

private theorem ijAcc_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (ijAccMinE (MP := MP) q)) (fun _ _ => True) 0 := by
  have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
  exact keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (ijMinEps k) _ rfl
    (fun ρ hgs _ => ijMinEps_sat ρ hgs)
    (fun _ _ _ _ => by
      dsimp only [ijAccMinE, otherE, boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch,
        posIdx, maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eAcceptE, e2eDeleteE, e2eRecPos,
        e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
        e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, ijMinEps, gsShpK,
        kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros
      all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega) |
        exact loopOk_filter_list _ _ (min q k) hm _ (fun _ => by and_intros <;> trivial))

private theorem dlAcc_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1)
      (liftE2EExpr (Pt := Pt) (dlAccMinE (MP := MP) q)) (fun _ _ => True) 0 := by
  have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
  exact keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (dlMinEps k) _ rfl
    (fun ρ hgs _ => by
      match ρ, hgs with
      | .cons _ (.cons _ (.cons _ .nil)), hgs =>
        exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
          ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩)
    (fun _ _ _ _ => by
      dsimp only [dlAccMinE, boolEq, posSender, pGet, pSet, maxN, leN, posEq, posEpoch, posIdx,
        maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eChallContainsE, e2eAcceptE, e2eDeleteE,
        e2eRecPos, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, dlMinEps, gsShpK,
        kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros
      all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega) |
        exact loopOk_filter_list _ _ (min q k) hm _ (fun _ => by and_intros <;> trivial))

/-- **Frame-generic accept leaf (`B = 0`)** for `drIjArmC`. -/
theorem ijAcc_keok_gen (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {Γ : List (Ty (e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ)) (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := EO)
          (smRRecvE (stT := GhostStT)
            (.some (recvResultAccE (.fst (.snd (.var vOut)))
              (.fst (.snd (.snd (.var vOut)))) (.some (.snd (.snd (.snd (.var vOut))))))))
          (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
            (.pair (otherE (.fst (.snd (.var vGsArg))))
              (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut)))))))))
      (fun _ _ => True) 0 :=
  keok_lift_eq (e₂ := renExpr (ren2G vOut vGsArg) (ijAccMinE (MP := MP) q)) rfl
    (keok_ren2 vOut vGsArg hP (ijAcc_min_keok k q hPt hFq))

/-- **Inject `e2eTrivialE` leaf (`B = 0`)** on the 10-slot `ijLeafCtx ℓ` frame. -/
theorem ijTriv_keok (k q qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (ijLeafCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1 ∧
        (envHd ρ).2.1 ≤ k + 1 ∧ (envHd ρ).2.2.1 ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (e2eTrivialE (O' := EO) (Γ := ijLeafCtx ℓ) q (2 + 1) (.fst .v3)
          (.pair (otherE (.fst (.snd .v3)))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))))
      (fun _ _ => True) 0 :=
  keok_lift_eq (e₂ := renExpr (ren2G (Γ := ijLeafCtx ℓ) .zero (.succ (.succ (.succ .zero))))
      (ijTrivMinE (MP := MP) q)) rfl
    (keok_ren2 (Γ := ijLeafCtx ℓ) .zero (.succ (.succ (.succ .zero)))
      (fun ρ hp => by
        have hg := (hP ρ hp).1
        match ρ, hg with | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg)
      (ijTriv_min_keok k q hPt (by simp only [Fits] at hFq ⊢; omega)))

/-- **Inject accept leaf (`B = 0`)** on the 10-slot `ijLeafCtx ℓ` frame. -/
theorem ijAcc_keok (k q qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (_hk : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + qep + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (ijLeafCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1 ∧
        GhostSnapWFW (k + 1) (envHd ρ).1 ∧
        (envHd ρ).2.1 ≤ k + 1 ∧ (envHd ρ).2.2.1 ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := EO) (Γ := ijLeafCtx ℓ)
          (smRRecvE (stT := GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.some (.snd (.snd (.snd .v0)))))))
          (e2eAcceptE q (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3)))
              (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))))
      (fun _ _ => True) 0 :=
  ijAcc_keok_gen k q hPt (by simp only [Fits] at hFq ⊢; omega) .zero (.succ (.succ (.succ .zero)))
    fun ρ hp => by
      have hg := (hP ρ hp).1
      match ρ, hg with | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg

/-- **Deliver accept leaf (`B = 0`)** on the 10-slot `dlAccCtx ℓ` frame (`HaltedKindDlArmKCOK`). -/
theorem dlAcc_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (dlAccCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
        (envHd (envTl (envTl (envTl (envTl ρ))))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := EO) (Γ := dlAccCtx ℓ)
          (smRRecvE (stT := GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3))
                .none (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3))))
      (fun _ _ => True) 0 := by
  let v0 : Var (dlAccCtx ℓ) (e2eRecvOutT ℓ) := .zero
  let v3 : Var (dlAccCtx ℓ) (e2eRecTy ℓ) := .succ (.succ (.succ .zero))
  let v4 : Var (dlAccCtx ℓ) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)) := .succ (.succ (.succ (.succ .zero)))
  refine keok_lift_eq (e₂ := renExpr (ren3G v0 v3 v4) (dlAccMinE (MP := MP) q)) rfl ?_
  rw [liftE2EExpr_renExpr _ (ren3G v0 v3 v4) (ren3G (liftVar v0) (liftVar v3) (liftVar v4))
    (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)]
  refine KEOK.renExpr (ren3G (liftVar v0) (liftVar v3) (liftVar v4)) (dlAcc_min_keok k q hPt hFq)
    fun ρ' hp' hρ' =>
    ⟨.cons (ρ'.get (liftVar v0)) (.cons (ρ'.get (liftVar v3)) (.cons (ρ'.get (liftVar v4)) .nil)),
      by have hg := hP ρ' hp'; match ρ', hg with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), hg => exact hg,
      ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
      (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
      fun _ _ => trivial⟩

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK
