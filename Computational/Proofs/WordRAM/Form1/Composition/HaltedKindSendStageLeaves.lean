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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (`drOO` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`gsAtomicTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps

/-!
# Shared send-stage pure leaves (`HaltedKindSendStageLeaves`, #67 Tr / Ch)

Untrusted, proofs only.

Pure `KEOK` leaves shared by the lifted transmit / challenge send stages
(`drTrSendStageC` / `drChSendStageC`): the epoch-management scrutinee `e2eEpMgmtE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eSig)
open _root_.ReductionDsl (B Env Expr Sig Ty Var atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get_succ AEnv.get_zero EnvSat OpHooks
  Sat Shp aExpr sat_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf noTbl
  KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp
  e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy
  e2eGsWin e2eLeakE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (e2eCoinsBadT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp
  isPure_liftE2E liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open _root_.CryptoGames.SM (leN maxN maxOptE pGet pSet)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (env_eta_cons)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)

/-! ## §1. Value-level shape of `e2eEpMgmtE`

Vendored verbatim from `HaltedKindStepShpCh` (`origin/swarat/ch-gkok-drarm-base`, §1), which is
not on this branch's ancestry. -/

section SendBookkeepingShp

/-- Monotonicity of `gsShpK` in the step bound `k` (vendored from `HaltedKindStepShpDl`). -/
private theorem sat_gsShpK_mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {gs : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₁) gs) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₂) gs :=
  sat_mono (aEnc ℓ Pt) _ _ _ gs
    (kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _) h

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem eval_lift_letE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a)
    (body : Expr (drOO ℓ MP) (a :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE ea body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) a) ((liftE2EExpr (Pt := Pt) ea).eval ρ) ρ) := rfl

private theorem eval_lift_letE_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b c : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

/-- Shape of the intermediate game state `s1` produced by `e2eEpMgmtE` from a `gsShpK ℓ Pt k`
input: `epoch`, `tL`, and `leaks` advance to `k + 1`, while `idx` stays `≤ k + 2 ^ 32` and
`trans`, `chall`, `comp` stay at length `≤ k` (so `e2eRecordE` can increment `idx` by `1` and
prepend one entry to `trans`, `chall`, `comp` within `gsShpK ℓ Pt (k + 1)`). -/
@[expose] def EpMgmtShp (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (s1 : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1 ∧
    (s1.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s1.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s1.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ k

private theorem epMgmtShp_of_gsShpK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {k : ℕ}
    {s0 : (gsAtomicTy ℓ Pt).denote}
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) s0) :
    EpMgmtShp ℓ k s0 :=
  ⟨sat_gsShpK_mono (Nat.le_succ k) hgs0,
   ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩,
   hgs0.2.2.2.2.2.2.1.1,
   hgs0.2.2.2.2.2.2.2.1.1,
   hgs0.2.2.2.2.2.2.2.2.1.1⟩

private theorem cond_ite_cases {α : Type} {P : α → Prop} (c : Bool) (a b : α)
    (ha : P a) (hb : P b) : P (if c = true then a else b) := by
  cases c
  · exact hb
  · exact ha

private theorem ite_none_some_eq {α : Type} (c : Bool) (a b : α)
    (h : (if c = true then none else some a) = some b) : a = b := by
  cases c
  · exact Option.some.inj h
  · cases h

private theorem ite_epMgmt_cases {α β : Type} {P : α → Prop}
    (c1 c2 c3 c4 : Bool) (f : β → α) (s0 sOut : α) (bLeak b0 : β)
    (hLeak : P (f bLeak)) (h0f : P (f b0)) (h0 : P s0)
    (heval : (if c1 = true then
        if c2 = true then none else some (f (if c3 = true then bLeak else b0))
      else
        if c4 = true then none else some s0) = some sOut) :
    P sOut := by
  cases c1
  · rw [← ite_none_some_eq c4 s0 sOut heval]; exact h0
  · rw [← ite_none_some_eq c2 _ sOut heval]
    cases c3
    · exact h0f
    · exact hLeak

private theorem succ_le_succ_k32 {x k : ℕ} (h : x ≤ k + 2 ^ 32) :
    x + 1 ≤ (k + 1) + 2 ^ 32 := by
  simpa only [Nat.add_right_comm k 1 (2 ^ 32)] using Nat.succ_le_succ h

private theorem le_succ_k32 {x k : ℕ} (h : x ≤ k + 2 ^ 32) :
    x ≤ (k + 1) + 2 ^ 32 :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32))

private theorem eval_lift_maxOptE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (oE : Expr (drOO ℓ MP) Γ (.opt .nat)) (nE : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {k : ℕ}
    (ho : Sat (aEnc ℓ Pt) (.opt .nat) (k + 2 ^ 32) ((liftE2EExpr (Pt := Pt) oE).eval ρ))
    (hn : (liftE2EExpr (Pt := Pt) nE).eval ρ ≤ (k + 1) + 2 ^ 32) :
    (liftE2EExpr (Pt := Pt) (maxOptE oE nE)).eval ρ ≤ (k + 1) + 2 ^ 32 := by
  unfold maxOptE
  rw [eval_lift_letE_pair]
  have hoVal : ∃ o : Option ℕ, (liftE2EExpr (Pt := Pt) oE).eval ρ = o := ⟨_, rfl⟩
  have hnVal : ∃ n : ℕ, (liftE2EExpr (Pt := Pt) nE).eval ρ = n := ⟨_, rfl⟩
  rcases hoVal with ⟨_ | t0, hoEq⟩ <;> rcases hnVal with ⟨n, hnEq⟩ <;>
    (rw [hoEq] at ho ⊢; rw [hnEq] at hn ⊢)
  · dsimp only [liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero]
    exact hn
  · dsimp only [maxN, leN, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1,
      liftVar, env_get_zero, env_get_succ]
    exact cond_ite_cases (P := fun x : ℕ => x ≤ (k + 1) + 2 ^ 32) _ n t0 hn (le_succ_k32 ho)

private theorem sat_e2eLeakE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (lE : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
      ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hl : (liftE2EExpr (Pt := Pt) lE).eval ρ ≤ (k + 1) + 2 ^ 32) :
    let sL := (liftE2EExpr (Pt := Pt) (e2eLeakE sE lE)).eval ρ
    EpMgmtShp ℓ k sL ∧ sL.2.2.2.1 = ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.1 := by
  dsimp only
  unfold e2eLeakE
  rw [eval_lift_letE_pair]
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 ⊢
  generalize (liftE2EExpr (Pt := Pt) lE).eval ρ = l0 at hl ⊢
  rw [eval_lift_letE]
  have hs0_k1 := sat_gsShpK_mono (Nat.le_succ k) hgs0
  have hm : (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ) ≤
      (k + 1) + 2 ^ 32 :=
    eval_lift_maxOptE (MP := MP) (e2eGsTL (.fst .v0)) (.snd .v0)
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ)
      hgs0.2.2.2.2.2.1 hl
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .nat)) (s0, l0) ρ) = m at hm ⊢
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  refine ⟨⟨?_, ⟨hgs0.2.2.2.2.1.1, hgs0.2.2.2.2.1.2⟩,
    hgs0.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.1.1, hgs0.2.2.2.2.2.2.2.2.1.1⟩, rfl⟩
  refine ⟨hs0_k1.1, hs0_k1.2.1, hs0_k1.2.2.1, hs0_k1.2.2.2.1, hs0_k1.2.2.2.2.1,
    hm, hs0_k1.2.2.2.2.2.2.1, hs0_k1.2.2.2.2.2.2.2.1, hs0_k1.2.2.2.2.2.2.2.2.1,
    hs0_k1.2.2.2.2.2.2.2.2.2.1, ?_, hs0_k1.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨Nat.succ_le_succ hgs0.2.2.2.2.2.2.2.2.2.2.1.1, fun z hz => ?_⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · exact hm
  · exact hs0_k1.2.2.2.2.2.2.2.2.2.2.1.2 z hz

/-- `e2eEpMgmtE` maps `Sat (gsShpK ℓ Pt k)` on `sE` to `EpMgmtShp ℓ k` on every `some sOut`. -/
theorem sat_e2eEpMgmtE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {k : ℕ} (Δ qep : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    {sOut : (gsAtomicTy ℓ Pt).denote}
    (heval : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE)).eval ρ = some sOut) :
    EpMgmtShp ℓ k sOut := by
  have hp2 : (liftE2EExpr (Pt := Pt) (.pair pE badE)).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ, (liftE2EExpr (Pt := Pt) badE).eval ρ) := rfl
  unfold e2eEpMgmtE at heval
  rw [eval_lift_letE_pair, hp2] at heval
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 heval
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at heval
  generalize (liftE2EExpr (Pt := Pt) badE).eval ρ = bad0 at heval
  have hepNext :
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))).eval
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
          (s0, (p0, bad0)) ρ) ≤ (k + 1) + 2 ^ 32 := by
    have hepA : s0.2.2.2.1.1 ≤ k + 2 ^ 32 := hgs0.2.2.2.1.1
    have hepB : s0.2.2.2.1.2 ≤ k + 2 ^ 32 := hgs0.2.2.2.1.2
    dsimp only [pGet, e2eGsEpoch, liftE2EExpr, liftCtx, liftTy, Expr.eval,
      Expr.v0, liftVar, env_get_zero]
    cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact succ_le_succ_k32 hepA
    · exact succ_le_succ_k32 hepB
  have hLeak := sat_e2eLeakE (MP := MP) (.fst .v0)
    (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
    (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
      (s0, (p0, bad0)) ρ) hgs0 hepNext
  dsimp only [liftCtx, liftTy, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero] at hLeak
  have mkPost : ∀ sB : (gsAtomicTy ℓ Pt).denote,
      EpMgmtShp ℓ k sB → sB.2.2.2.1 = s0.2.2.2.1 →
      EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
          (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
            (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
          (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
          (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
          (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))).eval
        (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB
          (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
            (s0, (p0, bad0)) ρ))) := by
    intro sB ⟨hsB, ⟨hidxA, hidxB⟩, htrL, hchL, hcpL⟩ hepEq
    have hep0A : sB.2.2.2.1.1 ≤ k + 2 ^ 32 := by rw [hepEq]; exact hgs0.2.2.2.1.1
    have hep0B : sB.2.2.2.1.2 ≤ k + 2 ^ 32 := by rw [hepEq]; exact hgs0.2.2.2.1.2
    dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      pGet, pSet, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1, liftVar,
      env_get_zero, env_get_succ]
    refine ⟨?_, ?_, htrL, hchL, hcpL⟩
    · refine ⟨hsB.1, hsB.2.1, hsB.2.2.1, ?_, ?_, hsB.2.2.2.2.2.1, hsB.2.2.2.2.2.2.1,
        hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.1,
        hsB.2.2.2.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2.2.2.2⟩
      · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨succ_le_succ_k32 hep0A, le_succ_k32 hep0B⟩
        · exact ⟨le_succ_k32 hep0A, succ_le_succ_k32 hep0B⟩
      · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨Nat.zero_le _, le_succ_k32 hidxB⟩
        · exact ⟨le_succ_k32 hidxA, Nat.zero_le _⟩
    · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨Nat.zero_le _, hidxB⟩
      · exact ⟨hidxA, Nat.zero_le _⟩
  dsimp only [liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero] at heval
  exact ite_epMgmt_cases _ _ _ _
    (fun sB => (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
        (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
          (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
        (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
        (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
        (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
          (s0, (p0, bad0)) ρ)))
    s0 sOut _ s0 (mkPost _ hLeak.1 hLeak.2) (mkPost s0 (epMgmtShp_of_gsShpK hgs0) rfl)
    (epMgmtShp_of_gsShpK hgs0) heval

/-- `e2eEpMgmtE` never touches the party-ghost component: every `some sOut` has the input's `.1`. -/
theorem st_e2eEpMgmtE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    (Δ qep : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {sOut : (gsAtomicTy ℓ Pt).denote}
    (heval : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE)).eval ρ = some sOut) :
    sOut.1 = ((liftE2EExpr (Pt := Pt) sE).eval ρ).1 := by
  have hp2 : (liftE2EExpr (Pt := Pt) (.pair pE badE)).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ, (liftE2EExpr (Pt := Pt) badE).eval ρ) := rfl
  unfold e2eEpMgmtE at heval
  rw [eval_lift_letE_pair, hp2] at heval
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at heval ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at heval
  generalize (liftE2EExpr (Pt := Pt) badE).eval ρ = bad0 at heval
  dsimp only [liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, liftVar, env_get_zero] at heval
  exact ite_epMgmt_cases (P := fun s : (gsAtomicTy ℓ Pt).denote => s.1 = s0.1) _ _ _ _
    (fun sB => (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
        (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
          (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
        (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
        (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
        (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))).eval
      (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) sB
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
          (s0, (p0, bad0)) ρ)))
    s0 sOut _ s0 rfl rfl rfl heval

end SendBookkeepingShp

section EpMgmtCompositional

private theorem exprOps_mono {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), ExprOps P e → ExprOps Q e
  | _, _, .var _, _ => trivial
  | _, _, .unit, _ => trivial
  | _, _, .bool _, _ => trivial
  | _, _, .nat _, _ => trivial
  | _, _, .add a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .sub a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .mulK _ a, h => exprOps_mono hPQ a h
  | _, _, .divK _ a, h => exprOps_mono hPQ a h
  | _, _, .modK _ a, h => exprOps_mono hPQ a h
  | _, _, .lt a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .eqN a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .not a, h => exprOps_mono hPQ a h
  | _, _, .and a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .ite c a b, h =>
      ⟨exprOps_mono hPQ c h.1, exprOps_mono hPQ a h.2.1, exprOps_mono hPQ b h.2.2⟩
  | _, _, .pair a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .fst a, h => exprOps_mono hPQ a h
  | _, _, .snd a, h => exprOps_mono hPQ a h
  | _, _, .inl a, h => exprOps_mono hPQ a h
  | _, _, .inr a, h => exprOps_mono hPQ a h
  | _, _, .none, _ => trivial
  | _, _, .some a, h => exprOps_mono hPQ a h
  | _, _, .caseOpt e n s, h =>
      ⟨exprOps_mono hPQ e h.1, exprOps_mono hPQ n h.2.1, exprOps_mono hPQ s h.2.2⟩
  | _, _, .caseSum e l r, h =>
      ⟨exprOps_mono hPQ e h.1, exprOps_mono hPQ l h.2.1, exprOps_mono hPQ r h.2.2⟩
  | _, _, .letE a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_mono hPQ a h.2⟩
  | _, _, .nil, _ => trivial
  | _, _, .cons x xs, h => ⟨exprOps_mono hPQ x h.1, exprOps_mono hPQ xs h.2⟩
  | _, _, .len xs, h => exprOps_mono hPQ xs h
  | _, _, .take n xs, h => ⟨exprOps_mono hPQ n h.1, exprOps_mono hPQ xs h.2⟩
  | _, _, .appendL _ a b, h => ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .findB _ l p, h => ⟨exprOps_mono hPQ l h.1, exprOps_mono hPQ p h.2⟩
  | _, _, .anyB _ l p, h => ⟨exprOps_mono hPQ l h.1, exprOps_mono hPQ p h.2⟩
  | _, _, .mapB _ l f, h => ⟨exprOps_mono hPQ l h.1, exprOps_mono hPQ f h.2⟩
  | _, _, .foldrB _ l z f, h =>
      ⟨exprOps_mono hPQ l h.1, exprOps_mono hPQ z h.2.1, exprOps_mono hPQ f h.2.2⟩
  | _, _, .tconst d, h => exprOps_mono hPQ d h
  | _, _, .tget m i, h => ⟨exprOps_mono hPQ m h.1, exprOps_mono hPQ i h.2⟩
  | _, _, .tset m i v, h =>
      ⟨exprOps_mono hPQ m h.1, exprOps_mono hPQ i h.2.1, exprOps_mono hPQ v h.2.2⟩

private theorem exprOps_liftPureAtomicExpr_of_noOp {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Q : (_root_.ReductionDsl.atomicPureOps ℓ Pt).Op → Prop} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t),
      ExprOps (fun _ => False) e → (hp : ExprOps IsInlE2EOp e) →
      ExprOps Q (liftPureAtomicExpr (Pt := Pt) e hp)
  | _, _, .var _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .bool _, _, _ => trivial
  | _, _, .nat _, _, _ => trivial
  | _, _, .add a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .sub a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .mulK _ a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .divK _ a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .modK _ a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .lt a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .eqN a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .not a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .and a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .ite c a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp c hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp a hno.2.1 hp.2.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2.2 hp.2.2⟩
  | _, _, .pair a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .fst a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .snd a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .inl a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .inr a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .none, _, _ => trivial
  | _, _, .some a, hno, hp => exprOps_liftPureAtomicExpr_of_noOp a hno hp
  | _, _, .caseOpt e n s, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp e hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp n hno.2.1 hp.2.1,
       exprOps_liftPureAtomicExpr_of_noOp s hno.2.2 hp.2.2⟩
  | _, _, .caseSum e l r, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp e hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp l hno.2.1 hp.2.1,
       exprOps_liftPureAtomicExpr_of_noOp r hno.2.2 hp.2.2⟩
  | _, _, .letE a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .op _ _, hno, _ => nomatch hno.1
  | _, _, .nil, _, _ => trivial
  | _, _, .cons x xs, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp x hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp xs hno.2 hp.2⟩
  | _, _, .len xs, hno, hp => exprOps_liftPureAtomicExpr_of_noOp xs hno hp
  | _, _, .take n xs, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp n hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp xs hno.2 hp.2⟩
  | _, _, .appendL _ a b, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp a hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp b hno.2 hp.2⟩
  | _, _, .findB _ l p, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp l hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp p hno.2 hp.2⟩
  | _, _, .anyB _ l p, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp l hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp p hno.2 hp.2⟩
  | _, _, .mapB _ l f, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp l hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp f hno.2 hp.2⟩
  | _, _, .foldrB _ l z f, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp l hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp z hno.2.1 hp.2.1,
       exprOps_liftPureAtomicExpr_of_noOp f hno.2.2 hp.2.2⟩
  | _, _, .tconst d, hno, hp => exprOps_liftPureAtomicExpr_of_noOp d hno hp
  | _, _, .tget m i, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp m hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp i hno.2 hp.2⟩
  | _, _, .tset m i v, hno, hp =>
      ⟨exprOps_liftPureAtomicExpr_of_noOp m hno.1 hp.1,
       exprOps_liftPureAtomicExpr_of_noOp i hno.2.1 hp.2.1,
       exprOps_liftPureAtomicExpr_of_noOp v hno.2.2 hp.2.2⟩

private theorem exprOps_noOp_pGet {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {t : Ty S₀} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool}
    (hm : ExprOps (fun _ => False) m) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (pGet m p) :=
  ⟨⟨hm, hp⟩, trivial, trivial, trivial⟩

private theorem exprOps_noOp_pSet {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {Γ : List (Ty S₀)} {t : Ty S₀} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool}
    {v : Expr O Γ t}
    (hm : ExprOps (fun _ => False) m) (hp : ExprOps (fun _ => False) p)
    (hv : ExprOps (fun _ => False) v) :
    ExprOps (fun _ => False) (pSet m p v) :=
  ⟨⟨hm, hp, hv⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

private theorem exprOps_noOp_sendsInE {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {Γ : List (Ty S₀)} {p : Expr O Γ .bool} {t : Expr O Γ .nat}
    (hp : ExprOps (fun _ => False) p) (ht : ExprOps (fun _ => False) t) :
    ExprOps (fun _ => False) (CryptoGames.SM.sendsInE p t) :=
  ⟨⟨hp, ht⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

private theorem exprOps_noOp_healedByE {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {Γ : List (Ty S₀)} {Δ : ℕ}
    {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat}
    (htL : ExprOps (fun _ => False) tL) (ht : ExprOps (fun _ => False) t) :
    ExprOps (fun _ => False) (CryptoGames.SM.healedByE tL Δ t) :=
  ⟨⟨htL, ht⟩, trivial, trivial, ⟨trivial, trivial, trivial⟩⟩

private theorem exprOps_noOp_maxOptE {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {Γ : List (Ty S₀)}
    {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat}
    (htL : ExprOps (fun _ => False) tL) (ht : ExprOps (fun _ => False) t) :
    ExprOps (fun _ => False) (maxOptE tL t) :=
  ⟨⟨htL, ht⟩, trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩⟩

private theorem exprOps_noOp_e2eGsMk {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {st b win epoch idx tL trans chall comp maxAcc leaks corrs}
    (h1 : ExprOps (fun _ => False) st) (h2 : ExprOps (fun _ => False) b)
    (h3 : ExprOps (fun _ => False) win) (h4 : ExprOps (fun _ => False) epoch)
    (h5 : ExprOps (fun _ => False) idx) (h6 : ExprOps (fun _ => False) tL)
    (h7 : ExprOps (fun _ => False) trans) (h8 : ExprOps (fun _ => False) chall)
    (h9 : ExprOps (fun _ => False) comp) (h10 : ExprOps (fun _ => False) maxAcc)
    (h11 : ExprOps (fun _ => False) leaks) (h12 : ExprOps (fun _ => False) corrs) :
    ExprOps (fun _ => False)
      (e2eGsMk (O' := O) (Γ := Γ) (ℓ := ℓ) st b win epoch idx tL trans chall comp maxAcc leaks
        corrs) :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem exprOps_noOp_e2eSafeChE {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {Δ : ℕ} {s : Expr O Γ (e2eGsTy ℓ)} {p : Expr O Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False)
      (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeChE Δ s p) :=
  ⟨⟨hs, hp⟩, exprOps_noOp_healedByE trivial (exprOps_noOp_pGet trivial trivial)⟩

private theorem exprOps_noOp_e2eLeakE {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {s : Expr O Γ (e2eGsTy ℓ)} {l : Expr O Γ .nat}
    (hs : ExprOps (fun _ => False) s) (hl : ExprOps (fun _ => False) l) :
    ExprOps (fun _ => False) (e2eLeakE s l) :=
  ⟨⟨hs, hl⟩, exprOps_noOp_maxOptE trivial trivial,
    exprOps_noOp_e2eGsMk trivial trivial trivial trivial trivial trivial trivial trivial trivial
      trivial ⟨trivial, trivial⟩ trivial⟩

private theorem exprOps_noOp_e2eEpMgmtE {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {Δ qep : ℕ} {s : Expr O Γ (e2eGsTy ℓ)}
    {p bad : Expr O Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p)
    (hbad : ExprOps (fun _ => False) bad) :
    ExprOps (fun _ => False) (e2eEpMgmtE Δ qep s p bad) :=
  ⟨⟨hs, hp, hbad⟩,
    exprOps_noOp_sendsInE trivial ⟨exprOps_noOp_pGet trivial trivial, trivial⟩,
    ⟨⟨trivial, exprOps_noOp_pGet trivial trivial, trivial⟩, trivial,
      ⟨⟨trivial, exprOps_noOp_e2eSafeChE trivial trivial⟩,
        exprOps_noOp_e2eLeakE trivial ⟨exprOps_noOp_pGet trivial trivial, trivial⟩,
        trivial⟩,
      exprOps_noOp_e2eGsMk trivial trivial trivial
        (exprOps_noOp_pSet trivial trivial ⟨exprOps_noOp_pGet trivial trivial, trivial⟩)
        (exprOps_noOp_pSet trivial trivial trivial)
        trivial trivial trivial trivial trivial trivial trivial⟩,
    ⟨⟨trivial, exprOps_noOp_pGet trivial trivial⟩, trivial, trivial⟩⟩

private theorem aExpr_lift_letE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) (a :: Γ) b)
    (hp : ExprOps IsInlE2EOp (.letE ea eb))
    {sa : Shp (liftTy (Pt := Pt) a)}
    (hsa : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 = sa)
    (ha : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2)
    (hb : (aExpr w H (.cons sa ε) (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.letE ea eb) hp)).2 := by
  change (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2 ∧
    (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2
  rw [hsa]
  exact ⟨ha, hb⟩

private theorem aExpr_lift_letE_both {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) (a :: Γ) b)
    (hp : ExprOps IsInlE2EOp (.letE ea eb))
    {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    (hsa : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 = sa)
    (ha : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2)
    (hsb : (aExpr w H (.cons sa ε) (liftPureAtomicExpr (Pt := Pt) eb hp.2)).1 = sb)
    (hb : (aExpr w H (.cons sa ε) (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.letE ea eb) hp)).1 = sb ∧
      (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.letE ea eb) hp)).2 := by
  change (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) eb hp.2)).1 = sb ∧
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2 ∧
    (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2
  rw [hsa]
  exact ⟨hsb, ha, hb⟩

private theorem aExpr_lift_pGet_nat {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (m : Expr (drOO ℓ MP) Γ (.prod .nat .nat)) (p : Expr (drOO ℓ MP) Γ .bool)
    (hp : ExprOps IsInlE2EOp (pGet m p))
    {n1 n2 : ℕ}
    (hm1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) m hp.1.1)).1 = (n1, n2))
    (hm2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) m hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (pGet m p) hp)).1 = max n2 n1 ∧
      (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (pGet m p) hp)).2 := by
  refine aExpr_lift_letE_both (.pair m p) _ hp
    (sa := ((n1, n2), ())) (by show ((aExpr w H ε _).1, (aExpr w H ε _).1) = _; rw [hm1])
    ⟨hm2, hp2⟩ rfl ⟨trivial, trivial, trivial⟩

private theorem aExpr_lift_pSet_nat_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (m : Expr (drOO ℓ MP) Γ (.prod .nat .nat)) (p : Expr (drOO ℓ MP) Γ .bool)
    (v : Expr (drOO ℓ MP) Γ .nat) (hp : ExprOps IsInlE2EOp (pSet m p v))
    (hm2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) m hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.2.1)).2)
    (hv2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) v hp.1.2.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (pSet m p v) hp)).2 :=
  ⟨⟨hm2, hp2, hv2⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

private theorem aExpr_lift_sendsInE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (p : Expr (drOO ℓ MP) Γ .bool) (t : Expr (drOO ℓ MP) Γ .nat)
    (hp : ExprOps IsInlE2EOp (CryptoGames.SM.sendsInE p t))
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.1)).2)
    (ht2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) t hp.1.2)).2)
    (hF0 : Fits w 0) (hF1 : Fits w 1) (hF2 : Fits w 2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (CryptoGames.SM.sendsInE p t) hp)).2 :=
  ⟨⟨hp2, ht2⟩, trivial, ⟨⟨hF2, trivial⟩, hF0⟩, ⟨⟨hF2, trivial⟩, hF1⟩⟩

private theorem aExpr_lift_healedByE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {Δ : ℕ} (tL : Expr (drOO ℓ MP) Γ (.opt .nat)) (t : Expr (drOO ℓ MP) Γ .nat)
    (hp : ExprOps IsInlE2EOp (CryptoGames.SM.healedByE tL Δ t))
    {nL : ℕ}
    (htL1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) tL hp.1.1)).1 = nL)
    (htL2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) tL hp.1.1)).2)
    (ht2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) t hp.1.2)).2)
    (hFΔ : Fits w Δ) (hFadd : Fits w (nL + Δ)) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (CryptoGames.SM.healedByE tL Δ t) hp)).2 := by
  refine aExpr_lift_letE_ok (.pair tL t) _ hp
    (sa := (nL, (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) t hp.1.2)).1))
    (by show ((aExpr w H ε _).1, _) = _; rw [htL1]) ⟨htL2, ht2⟩ ?_
  exact ⟨trivial, trivial, trivial, trivial, hFΔ, hFadd⟩

private theorem aExpr_lift_e2eSafeChE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {Δ : ℕ} (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (hp : ExprOps IsInlE2EOp
      (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeChE Δ s p))
    {sShp : Shp (gsAtomicTy ℓ Pt)} {nL : ℕ}
    (hs1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).1 = sShp)
    (hs2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.2)).2)
    (hnL : sShp.2.2.2.2.2.1 = nL) (hFΔ : Fits w Δ) (hFadd : Fits w (nL + Δ)) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeChE Δ s p) hp)).2 := by
  refine aExpr_lift_letE_ok (.pair s p) _ hp (sa := (sShp, ()))
    (by show ((aExpr w H ε _).1, (aExpr w H ε _).1) = _; rw [hs1]) ⟨hs2, hp2⟩ ?_
  refine aExpr_lift_healedByE_ok _ _ hp.2 (nL := nL) hnL trivial ?_ hFΔ hFadd
  exact (aExpr_lift_pGet_nat _ _ hp.2.1.2 rfl trivial trivial).2

private theorem aExpr_lift_maxOptE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (tL : Expr (drOO ℓ MP) Γ (.opt .nat)) (t : Expr (drOO ℓ MP) Γ .nat)
    (hp : ExprOps IsInlE2EOp (maxOptE tL t))
    (htL2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) tL hp.1.1)).2)
    (ht2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) t hp.1.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (maxOptE tL t) hp)).2 :=
  ⟨⟨htL2, ht2⟩, trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩⟩

private theorem aExpr_lift_e2eLeakE_ep {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (l : Expr (drOO ℓ MP) Γ .nat)
    (hp : ExprOps IsInlE2EOp (e2eLeakE s l))
    {sShp : Shp (gsAtomicTy ℓ Pt)} {kLeaks : ℕ}
    (hs1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).1 = sShp)
    (hs2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).2)
    (hl2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) l hp.1.2)).2)
    (hkL : sShp.2.2.2.2.2.2.2.2.2.2.1.1 = kLeaks) (hFk : Fits w (kLeaks + 1)) :
    ((aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (e2eLeakE s l) hp)).1).2.2.2.1 =
        sShp.2.2.2.1 ∧
      (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (e2eLeakE s l) hp)).2 := by
  have hpair1 :
      (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.pair s l) hp.1)).1 =
        (sShp, (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) l hp.1.2)).1) := by
    change ((aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).1,
      (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) l hp.1.2)).1) = _
    rw [hs1]
  have hmain :
      ((aExpr w H (.cons (sShp, (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) l hp.1.2)).1) ε)
          (liftPureAtomicExpr (Pt := Pt)
            (.letE (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))
              (e2eGsMk (e2eGsSt (.fst .v1)) (e2eGsB (.fst .v1)) (e2eGsWin (.fst .v1))
                (e2eGsEpoch (.fst .v1)) (e2eGsIdx (.fst .v1)) (.some .v0)
                (e2eGsTrans (.fst .v1)) (e2eGsChall (.fst .v1)) (e2eGsComp (.fst .v1))
                (e2eGsMaxAcc (.fst .v1)) (.cons .v0 (e2eGsLeaks (.fst .v1)))
                (e2eGsCorrs (.fst .v1)))) hp.2)).1).2.2.2.1 = sShp.2.2.2.1 ∧
        (aExpr w H (.cons (sShp, (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) l hp.1.2)).1) ε)
          (liftPureAtomicExpr (Pt := Pt)
            (.letE (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))
              (e2eGsMk (e2eGsSt (.fst .v1)) (e2eGsB (.fst .v1)) (e2eGsWin (.fst .v1))
                (e2eGsEpoch (.fst .v1)) (e2eGsIdx (.fst .v1)) (.some .v0)
                (e2eGsTrans (.fst .v1)) (e2eGsChall (.fst .v1)) (e2eGsComp (.fst .v1))
                (e2eGsMaxAcc (.fst .v1)) (.cons .v0 (e2eGsLeaks (.fst .v1)))
                (e2eGsCorrs (.fst .v1)))) hp.2)).2 := by
    refine ⟨rfl, aExpr_lift_maxOptE_ok _ _ hp.2.1 trivial trivial, ?_⟩
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, hkL.symm ▸ hFk⟩, trivial⟩
  change ((aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.pair s l) hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) _ hp.2)).1).2.2.2.1 = sShp.2.2.2.1 ∧
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.pair s l) hp.1)).2 ∧
    (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.pair s l) hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) _ hp.2)).2
  rw [hpair1]
  exact ⟨hmain.1, ⟨hs2, hl2⟩, hmain.2⟩

private theorem aExpr_lift_epMgmt_body2_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (s1 : Shp (gsAtomicTy ℓ Pt)) (s0 : Shp (gsAtomicTy ℓ Pt))
    (hp : ExprOps IsInlE2EOp
      (Expr.some (O := drOO ℓ MP)
        (Γ := e2eGsTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)
        (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
          (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
            (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
          (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
          (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
          (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))))
    {n : ℕ} (hep : s1.2.2.2.1 = (n, n))
    (hF0 : Fits w 0) (hF1 : Fits w 1) (hFn1 : Fits w (n + 1)) :
    (aExpr w H
      (.cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) s1
        (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool))) (s0, ((), ())) ε))
      (liftPureAtomicExpr (Pt := Pt)
        (Expr.some (O := drOO ℓ MP)
          (Γ := e2eGsTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)
          (e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
            (pSet (e2eGsEpoch .v0) (.fst (.snd .v1))
              (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
            (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
            (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0)
            (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0))) hp)).2 := by
  let Γ2 : List (Ty (e2eSig ℓ)) := e2eGsTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ
  let ε2 : AEnv (liftCtx (Pt := Pt) Γ2) :=
    .cons (t := liftTy (Pt := Pt) (e2eGsTy ℓ)) s1
      (.cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool))) (s0, ((), ())) ε)
  have hpGet := aExpr_lift_pGet_nat (H := H) (w := w) (Γ := Γ2) (ε := ε2)
    (e2eGsEpoch .v0) (.fst (.snd .v1)) hp.2.2.2.1.1.2.2.1 hep trivial trivial
  have hEpAdd :
      (aExpr w H ε2
        (liftPureAtomicExpr (Pt := Pt)
          (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1))
          hp.2.2.2.1.1.2.2)).2 := by
    refine ⟨hpGet.2, hF1, ?_⟩
    change Fits w ((aExpr w H ε2
      (liftPureAtomicExpr (Pt := Pt) (pGet (e2eGsEpoch .v0) (.fst (.snd .v1)))
        hp.2.2.2.1.1.2.2.1)).1 + 1)
    rw [hpGet.1, max_self]
    exact hFn1
  have hSetEp := aExpr_lift_pSet_nat_ok (H := H) (Γ := Γ2) (ε := ε2) _ _ _ hp.2.2.2.1 trivial trivial hEpAdd
  have hSetIdx := aExpr_lift_pSet_nat_ok (H := H) (Γ := Γ2) (ε := ε2) _ _ _ hp.2.2.2.2.1 trivial trivial hF0
  exact ⟨trivial, trivial, trivial, hSetEp, hSetIdx,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem gsShpK_epoch (ℓ : ℕ) (Pt : Type) (k : ℕ) :
    (gsShpK ℓ Pt k).2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32) := rfl

private theorem gsShpK_tL (ℓ : ℕ) (Pt : Type) (k : ℕ) :
    (gsShpK ℓ Pt k).2.2.2.2.2.1 = k + 2 ^ 32 := rfl

private theorem gsShpK_leaks_len (ℓ : ℕ) (Pt : Type) (k : ℕ) :
    (gsShpK ℓ Pt k).2.2.2.2.2.2.2.2.2.2.1.1 = k := rfl

private theorem aExpr_lift_e2eEpMgmtE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {k Δ qep : ℕ}
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (hp : ExprOps IsInlE2EOp (e2eEpMgmtE Δ qep s p bad))
    (hs1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).1 = gsShpK ℓ Pt k)
    (hs2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.2.1)).2)
    (hbad2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) bad hp.1.2.2)).2)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad) hp)).2 := by
  have hF0 : Fits w 0 := by simp only [Fits] at hF ⊢; omega
  have hF1 : Fits w 1 := by simp only [Fits] at hF ⊢; omega
  have hF2 : Fits w 2 := by simp only [Fits] at hF ⊢; omega
  have hFqep : Fits w qep := by simp only [Fits] at hF ⊢; omega
  have hFΔ : Fits w Δ := by simp only [Fits] at hF ⊢; omega
  have hFk1 : Fits w (k + 1) := by simp only [Fits] at hF ⊢; omega
  have hFn1 : Fits w (k + 2 ^ 32 + 1) := by simp only [Fits] at hF ⊢; omega
  have hFnΔ : Fits w (k + 2 ^ 32 + Δ) := by simp only [Fits] at hF ⊢; omega
  refine aExpr_lift_letE_ok (.pair s (.pair p bad)) _ hp (sa := (gsShpK ℓ Pt k, ((), ())))
    (by
      change ((aExpr w H ε (liftPureAtomicExpr (Pt := Pt) s hp.1.1)).1,
        ((aExpr w H ε (liftPureAtomicExpr (Pt := Pt) p hp.1.2.1)).1,
         (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) bad hp.1.2.2)).1)) = _
      rw [hs1])
    ⟨hs2, hp2, hbad2⟩ ?_
  let Γ1 : List (Ty (e2eSig ℓ)) := .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ
  let ε1 : AEnv (liftCtx (Pt := Pt) Γ1) :=
    .cons (t := liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool)))
      (gsShpK ℓ Pt k, ((), ())) ε
  let epPE : Expr (drOO ℓ MP) Γ1 .nat := pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))
  let epNextE : Expr (drOO ℓ MP) Γ1 .nat := .add epPE (.nat 1)
  let leakE : Expr (drOO ℓ MP) Γ1 (e2eGsTy ℓ) := e2eLeakE (.fst .v0) epNextE
  let s1E : Expr (drOO ℓ MP) Γ1 (e2eGsTy ℓ) :=
    .ite (.and (.snd (.snd .v0))
        (.not (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeChE Δ (.fst .v0)
          (.fst (.snd .v0)))))
      leakE (.fst .v0)
  have hEpP : ∀ hpP : ExprOps IsInlE2EOp epPE,
      (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) epPE hpP)).1 = k + 2 ^ 32 ∧
        (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) epPE hpP)).2 := by
    intro hpP
    have h := aExpr_lift_pGet_nat (H := H) (w := w) (Γ := Γ1) (ε := ε1)
      (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0)) hpP (gsShpK_epoch ℓ Pt k) trivial trivial
    rw [max_self] at h
    exact h
  have hEpNext : ∀ hpN : ExprOps IsInlE2EOp epNextE,
      (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) epNextE hpN)).2 := by
    intro hpN
    have hP := hEpP hpN.1
    refine ⟨hP.2, hF1, ?_⟩
    change Fits w ((aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) epPE hpN.1)).1 + 1)
    rw [hP.1]
    exact hFn1
  have hSends := aExpr_lift_sendsInE_ok (H := H) (w := w) (Γ := Γ1) (ε := ε1) _ _ hp.2.1
    trivial (hEpNext hp.2.1.1.2) hF0 hF1 hF2
  have hElse :
      (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) _ hp.2.2.2)).2 :=
    ⟨⟨hFqep, (hEpP hp.2.2.2.1.2).2⟩, trivial, trivial⟩
  have hSafe := aExpr_lift_e2eSafeChE_ok (H := H) (w := w) (Γ := Γ1) (ε := ε1) _ _
    hp.2.2.1.2.2.1.1.2 rfl trivial trivial (gsShpK_tL ℓ Pt k) hFΔ hFnΔ
  have hLeak := aExpr_lift_e2eLeakE_ep (H := H) (w := w) (Γ := Γ1) (ε := ε1) (.fst .v0) epNextE
    hp.2.2.1.2.2.1.2.1 rfl trivial (hEpNext hp.2.2.1.2.2.1.2.1.1.2)
    (gsShpK_leaks_len ℓ Pt k) hFk1
  have hs1Ep :
      ((aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) s1E hp.2.2.1.2.2.1)).1).2.2.2.1 =
        (k + 2 ^ 32, k + 2 ^ 32) := by
    change (Shp.max (.prod .nat .nat)
      ((aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) leakE hp.2.2.1.2.2.1.2.1)).1).2.2.2.1
      (gsShpK ℓ Pt k).2.2.2.1) = _
    rw [hLeak.1, gsShpK_epoch]
    change (max (k + 2 ^ 32) (k + 2 ^ 32), max (k + 2 ^ 32) (k + 2 ^ 32)) = _
    rw [max_self]
  have hBody2 := aExpr_lift_epMgmt_body2_ok (H := H) (w := w) (ε := ε)
    (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) s1E hp.2.2.1.2.2.1)).1 (gsShpK ℓ Pt k)
    hp.2.2.1.2.2.2 hs1Ep hF0 hF1 hFn1
  have hThen :
      (aExpr w H ε1 (liftPureAtomicExpr (Pt := Pt) _ hp.2.2.1)).2 :=
    ⟨⟨hFqep, hEpNext hp.2.2.1.1.2⟩, trivial,
      ⟨⟨⟨trivial, hSafe⟩, hLeak.2, trivial⟩, hBody2⟩⟩
  exact ⟨hSends, hThen, hElse⟩

end EpMgmtCompositional

section EpMgmt

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Frame of the `e2eEpMgmtE` scrutinee: the `(coins, bad)` pair over the stage input
`(gs, (party, rest))`. -/
abbrev epCtx (ℓ : ℕ) (Pt : Type) (R : Ty (e2eSig ℓ)) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]

/-- Abstract environment of `epCtx`: symbolic `gsShpK k` on the game state, exact elsewhere. -/
@[expose] def epEps (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : AEnv (epCtx ℓ Pt R) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, ((), shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2.2)) .nil)

/-- Pre of `epCtx`: the game state has shape `gsShpK k`. -/
@[expose] def EpPre (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl ρ)).1

omit [DecidableEq Pt] [Zero Pt] in
theorem envSat_epEps (R : Ty (e2eSig ℓ)) (hR : noTbl (liftTy (Pt := Pt) R) = true) (k : ℕ)
    (ρ : Env (epCtx ℓ Pt R)) (h : EpPre R k ρ) : EnvSat (aEnc ℓ Pt) (epEps R k ρ) ρ := by
  match ρ, h with
  | .cons _ (.cons _ .nil), h =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨h, trivial, sat_shpOf (aEnc ℓ Pt) _ _ hR⟩, trivial⟩

set_option hygiene false in
/-- Local abbreviation for the unlifted E2E op set. -/
local notation "EO" => CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT
  MP.sp.encT

/-- The `e2eEpMgmtE` scrutinee of both send stages, lifted. -/
abbrev epMgmtLE (R : Ty (e2eSig ℓ)) (Δ qep : ℕ) :
    Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (epCtx ℓ Pt R) (liftTy (Pt := Pt) (.opt (e2eGsTy ℓ))) :=
  liftE2EExpr (Pt := Pt)
    (e2eEpMgmtE (O' := EO) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) Δ qep
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0))

/-- Op-free lifted pure leaf at budget `0` (mirrors `HaltedKindChStageLeaves`). -/
private theorem keok_liftPure_zero_post (H : OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr EO Γ t) (hp : ExprOps IsInlE2EOp e)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps
      (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (_root_.ReductionDsl.atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hpost : ∀ ρ, P ρ → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q 0 := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ)
    (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le)
    (fun ρ hp0 _ _ => hpost ρ hp0)

/-- Post of the epoch-management leaf: every `some s1` output has `EpMgmtShp ℓ k` (in particular
`Sat (gsShpK (k + 1)) s1`, `idx ≤ k + 2 ^ 32`, and `trans`/`chall`/`comp` lengths `≤ k`) and keeps
the input party ghosts (`s1.1 = gs.1`), so ghost invariants such as `GhostSnapWFW` transfer. -/
@[expose] def EpMgmtPost (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R))
    (y : Option (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ s1, y = some s1 → EpMgmtShp ℓ k s1 ∧ s1.1 = (envHd (envTl ρ)).1.1

/-- **Epoch-management leaf.** The lifted `e2eEpMgmtE` scrutinee of both send stages is `KEOK`
at budget `0` (op-free) under `EpPre R k`, given `Fits w (qep + Δ + k + 2 ^ 33)`. -/
theorem epMgmt_keok (R : Ty (e2eSig ℓ)) (hR : noTbl (liftTy (Pt := Pt) R) = true)
    (k Δ qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) {P : Env (epCtx ℓ Pt R) → Prop}
    (hP : ∀ ρ, P ρ → EpPre R k ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (epMgmtLE (MP := MP) R Δ qep)
      (fun ρ y => EpMgmtPost (Pt := Pt) R k ρ y) 0 := by
  have hno : ExprOps (fun _ => False)
      (e2eEpMgmtE (O' := EO) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) Δ qep
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) :=
    exprOps_noOp_e2eEpMgmtE trivial trivial trivial
  have hp : ExprOps IsInlE2EOp
      (e2eEpMgmtE (O' := EO) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) Δ qep
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) :=
    exprOps_mono (fun _ h => nomatch h) _ hno
  refine keok_liftPure_zero_post
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
    (epEps R k) _ hp (fun ρ h _ => envSat_epEps R hR k ρ (hP ρ h)) ?ok ?hcw ?post
  case hcw =>
    exact exprOps_liftPureAtomicExpr_of_noOp _ hno hp
  case post =>
    intro ρ h s1 hs
    have hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
        ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]
            (.prod (e2eGsTy ℓ) (.prod .bool R))))).eval ρ) := by
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]
      exact hP ρ h
    refine ⟨sat_e2eEpMgmtE (MP := MP) Δ qep
      (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 hs, ?_⟩
    rw [st_e2eEpMgmtE (MP := MP) Δ qep
      (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hs, env_eta_cons ρ, env_eta_cons (envTl ρ)]
    rfl
  case ok =>
    intro ρ _ _
    exact aExpr_lift_e2eEpMgmtE_ok _ _ _ hp rfl trivial trivial trivial hF

end EpMgmt

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
