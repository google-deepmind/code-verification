/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`shpOf` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
-- proof-setup: allow-public-import (`drOO` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`gsAtomicTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps

/-!
# Shared send-stage pure leaves (`HaltedKindSendStageLeaves`, #67 Tr / Ch)

Untrusted, proofs only. Proves the shared op-free `KEOK` leaf `epMgmt_keok` for `e2eEpMgmtE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open _root_.ReductionDsl (AtomicPureOp Env Expr Ty atomicE2EOps atomicPureOps atomicSig)
open _root_.CryptoGames.SM (healedByE leN maxN maxOptE pGet pSet)
open WordRAM.Compile.ExtAssembleC (QueryCode)
open WordRAM.Compile.NatRange (AEnv AEnv.get AEnv.get_succ AEnv.get_zero OpHooks Sat Shp
  Shp.max Shp.zero aExpr)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open WordRAM.Session.SessLiftSOK (sessPureHooks sessPureHooks_sound)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_cost)
open E2E.Dsl.DrSessionSimBookkeeping (e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs
  e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy
  e2eGsWin e2eLeakE e2eSafeChE)
open E2E.Dsl.HaltedDrSessionSimStepsAux (e2eCoinsBadT)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Inst1 (compKindIface hwPos)
open HaltedKindSimExpr (KEOK KEOK.letE KEOK.pure KEOK.pure_aExpr_cost)
open HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep noTbl sat_shpOf shpOf)
open HaltedKindStepShp (gsShpK)
open HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open HaltedKindDrRecvSem (drOO noOpE noOpE_exprOps)
open HaltedKindKSupp (env_eta_cons)

/-- Shape of the intermediate game state `s1` produced by `e2eEpMgmtE` from a `gsShpK ℓ Pt k`
input: `epoch`, `tL`, and `leaks` advance to `k + 1`, while `idx` stays `≤ k + 2 ^ 32` and
`trans`, `chall`, `comp` stay at length `≤ k`. -/
@[expose] def EpMgmtShp (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (s1 : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1 ∧
    (s1.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s1.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s1.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ k

section EpMgmt

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Frame of the `e2eEpMgmtE` scrutinee. -/
abbrev epCtx (ℓ : ℕ) (Pt : Type) (R : Ty (e2eSig ℓ)) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]

private def epEps (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : AEnv (epCtx ℓ Pt R) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, ((), shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2.2)) .nil)

/-- Pre of `epCtx`: the game state has shape `gsShpK k`. -/
@[expose] def EpPre (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl ρ)).1

set_option hygiene false in
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- The `e2eEpMgmtE` scrutinee of both send stages, lifted. -/
abbrev epMgmtLE (R : Ty (e2eSig ℓ)) (Δ qep : ℕ) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (epCtx ℓ Pt R) (liftTy (Pt := Pt) (.opt (e2eGsTy ℓ))) :=
  liftE2EExpr (Pt := Pt)
    (e2eEpMgmtE (O' := EO) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) Δ qep
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0))

/-- Post of the epoch-management leaf. -/
@[expose] def EpMgmtPost (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R))
    (y : Option (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ s1, y = some s1 → EpMgmtShp ℓ k s1 ∧ s1.1 = (envHd (envTl ρ)).1.1

private theorem exprOps_liftPure_of_noOp {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {P : AtomicPureOp → Prop} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (drOO ℓ MP) Γ t) (hno : ExprOps (fun _ => False) e) (hp : ExprOps IsInlE2EOp e) :
    ExprOps P (liftPureAtomicExpr (Pt := Pt) e hp) := by
  induction e with
  | op _ _ _ => exact hno.1.elim
  | _ => dsimp only [ExprOps, liftPureAtomicExpr] at hno hp ⊢; try simp_all

private theorem aExpr_lift_letE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) (a :: Γ) b)
    (hp : ExprOps IsInlE2EOp (.letE ea eb)) {sa : Shp (liftTy (Pt := Pt) a)}
    (hsa : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 = sa)
    (ha : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2)
    (hb : (aExpr w H (.cons sa ε) (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.letE ea eb) hp)).2 := by
  change (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2 ∧
    (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2
  rw [hsa]; exact ⟨ha, hb⟩

private theorem aExpr_epMgmt_body2_ok {ℓ w k : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} (s1Shp s0Shp : Shp (gsAtomicTy ℓ Pt))
    (hp : ExprOps IsInlE2EOp
      (e2eGsMk (O' := drOO ℓ MP) (Γ := [e2eGsTy ℓ, .prod (e2eGsTy ℓ) (.prod .bool .bool)] ++ Γ)
        (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
        (pSet (e2eGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
        (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0)) (e2eGsTL .v0) (e2eGsTrans .v0)
        (e2eGsChall .v0) (e2eGsComp .v0) (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0)))
    (hs1Ep : s1Shp.2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32)) (hF : Fits w (k + 2 ^ 32 + 1)) :
    (aExpr w H (.cons s1Shp (.cons (s0Shp, ((), ())) ε)) (liftPureAtomicExpr (Pt := Pt) _ hp)).2 := by
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pGet, pSet, Expr.v0, Expr.v1,
    liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
  rw [hs1Ep]; simp only [Shp.max, Nat.max_self, true_and, and_true]
  repeat' apply And.intro
  all_goals (unfold Fits at hF ⊢; omega)

private theorem aExpr_leak_ep_ok {ℓ w k : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} (s0 : Shp (gsAtomicTy ℓ Pt))
    (epE : Expr (drOO ℓ MP) (.prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ) .nat)
    (hp : ExprOps IsInlE2EOp (e2eLeakE (.fst .v0) epE))
    (hs0Ep : s0.2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32)) (hs0Lk : s0.2.2.2.2.2.2.2.2.2.2.1.1 = k)
    (hepOk : (aExpr w H (.cons (s0, ((), ())) ε) (liftPureAtomicExpr (Pt := Pt) epE hp.1.2)).2)
    (hFk1 : Fits w (k + 1)) :
    (aExpr w H (.cons (s0, ((), ())) ε)
        (liftPureAtomicExpr (Pt := Pt) (e2eLeakE (.fst .v0) epE) hp)).1.2.2.2.1 =
      (k + 2 ^ 32, k + 2 ^ 32) ∧
    (aExpr w H (.cons (s0, ((), ())) ε)
        (liftPureAtomicExpr (Pt := Pt) (e2eLeakE (.fst .v0) epE) hp)).2 := by
  unfold e2eLeakE; refine ⟨?_, ?_⟩
  · dsimp only [e2eGsMk, e2eGsEpoch, Expr.v0, Expr.v1, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
    exact hs0Ep
  · refine ⟨⟨trivial, hepOk⟩, ?_, ?_⟩
    · dsimp only [maxOptE, maxN, leN, e2eGsTL, Expr.v0, Expr.v1, liftPureAtomicExpr, aExpr,
        AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      simp only [and_true]
    · dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      rw [hs0Lk]
      simp only [true_and, and_true]
      exact hFk1

private theorem aExpr_epMgmt_ok {ℓ w k Δ qep : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (hp : ExprOps IsInlE2EOp (e2eEpMgmtE Δ qep sE pE badE))
    (hs1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) sE hp.1.1)).1 = gsShpK ℓ Pt k)
    (hs2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) sE hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) pE hp.1.2.1)).2)
    (hbad2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) badE hp.1.2.2)).2)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE) hp)).2 := by
  have hFle : ∀ m, m ≤ qep + Δ + k + 2 ^ 33 → Fits w m := fun m hm => by
    unfold Fits at hF ⊢; omega
  unfold e2eEpMgmtE
  refine aExpr_lift_letE_ok (sa := (gsShpK ℓ Pt k, ((), ()))) _ _ hp
    (by show ((aExpr w H ε _).1, ((), ())) = _; rw [hs1]) ⟨hs2, hp2, hbad2⟩ ?_
  have hep : (gsShpK ℓ Pt k).2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32) := rfl
  have htl : (gsShpK ℓ Pt k).2.2.2.2.2.1 = k + 2 ^ 32 := rfl
  have hlk : (gsShpK ℓ Pt k).2.2.2.2.2.2.2.2.2.2.1.1 = k := rfl
  have hEpNext : ∀ hpN : ExprOps IsInlE2EOp
      (.add (pGet (O' := drOO ℓ MP) (Γ := .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)
        (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)),
      (aExpr w H (.cons (gsShpK ℓ Pt k, ((), ())) ε) (liftPureAtomicExpr (Pt := Pt) _ hpN)).2 := by
    intro hpN
    dsimp only [pGet, e2eGsEpoch, Expr.v0, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    rw [hep]; simp only [Shp.max, Nat.max_self, true_and, and_true]
    exact ⟨hFle 1 (by omega), hFle (k + 2 ^ 32 + 1) (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨trivial, hEpNext _⟩, ?_⟩
    dsimp only [Expr.v0, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    simp only [true_and, and_true]
    exact ⟨⟨hFle 2 (by omega), hFle 0 (by omega)⟩, hFle 2 (by omega), hFle 1 (by omega)⟩
  · refine ⟨⟨hFle qep (by omega), hEpNext _⟩, trivial, ?_⟩
    have hLeak := aExpr_leak_ep_ok (H := H) (ε := ε) (gsShpK ℓ Pt k) _
      hp.2.2.1.2.2.1.2.1 hep hlk (hEpNext _) (hFle (k + 1) (by omega))
    refine ⟨?_, aExpr_epMgmt_body2_ok (k := k) _ (gsShpK ℓ Pt k) _ ?_
      (hFle (k + 2 ^ 32 + 1) (by omega))⟩
    · refine ⟨⟨trivial, ?_⟩, hLeak.2, trivial⟩
      dsimp only [e2eSafeChE, healedByE, pGet, e2eGsEpoch, e2eGsTL, leN, Expr.v0, Expr.v1,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      rw [htl]; simp only [true_and, and_true]
      exact ⟨hFle Δ (by omega), hFle (k + 2 ^ 32 + Δ) (by omega)⟩
    · have hmax : ∀ a b : Shp (gsAtomicTy ℓ Pt),
          (Shp.max (gsAtomicTy ℓ Pt) a b).2.2.2.1 =
            (max a.2.2.2.1.1 b.2.2.2.1.1, max a.2.2.2.1.2 b.2.2.2.1.2) := fun _ _ => rfl
      change (Shp.max (gsAtomicTy ℓ Pt) _ (gsShpK ℓ Pt k)).2.2.2.1 = _
      rw [hmax, hLeak.1, hep]; simp only [Nat.max_self]
  · refine ⟨?_, trivial, trivial⟩
    dsimp only [pGet, e2eGsEpoch, Expr.v0, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    simp only [and_true]; exact hFle qep (by omega)

/-- **Epoch-management leaf.** The lifted `e2eEpMgmtE` scrutinee of both send stages is `KEOK`
at budget `0` (op-free) under `EpPre R k`, given `Fits w (qep + Δ + k + 2 ^ 33)`. -/
theorem epMgmt_keok (R : Ty (e2eSig ℓ)) (hR : noTbl (liftTy (Pt := Pt) R) = true)
    (k Δ qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) {P : Env (epCtx ℓ Pt R) → Prop}
    (hP : ∀ ρ, P ρ → EpPre R k ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (epMgmtLE (MP := MP) R Δ qep)
      (fun ρ y => EpMgmtPost (Pt := Pt) R k ρ y) 0 := by
  let Γ0 := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]
  have hno : noOpE (e2eEpMgmtE (O' := EO) (Γ := Γ0) Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) =
      true := rfl
  have hp : ExprOps IsInlE2EOp
      (e2eEpMgmtE (O' := EO) (Γ := Γ0) Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) :=
    noOpE_exprOps _ hno
  have hp' := isPure_liftE2E (Pt := Pt) _ hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) _ hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 (sessPureHooks ℓ Pt)
    (sessPureHooks_sound ℓ Pt hPt) (epEps R k) _ hp'
    (fun ρ h _ => by
      have hg := hP ρ h
      match ρ, hg with
      | .cons _ (.cons _ .nil), hg =>
        exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨hg, trivial, sat_shpOf (aEnc ℓ Pt) _ _ hR⟩, trivial⟩)
    (fun _ _ _ => by
      rw [heq]
      exact aExpr_epMgmt_ok (k := k) (.fst .v1) (.fst (.snd .v1)) (.snd .v0) hp rfl trivial
        trivial trivial hF)
    (by rw [heq]; exact exprOps_liftPure_of_noOp _ (noOpE_exprOps _ hno) hp)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le)
    (fun ρ h _ _ s1 hs => by
      have hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) (.fst (.v1 : Expr (drOO ℓ MP) Γ0 _))).eval ρ) := by
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]; exact hP ρ h
      refine ⟨HaltedKindStepShpCh.sat_e2eEpMgmtE (MP := MP) Δ qep (Γ := Γ0)
          (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 hs, ?_⟩
      have hst := HaltedKindDrTrChReach.epMgmt_st (MP := MP) Δ qep
        (Γ := Γ0) (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ s1 hs
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ)] at hst ⊢
      exact hst)

end EpMgmt

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
