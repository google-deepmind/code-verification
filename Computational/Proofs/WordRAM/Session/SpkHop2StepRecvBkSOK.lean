/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported Hop-2 receive bookkeeping theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK  -- proof-setup: allow-public-import Hop2GsCoreInv and op-free e2eGsMk helpers appear in exported Hop-2 receive bookkeeping theorems
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT Iface Ops PlainT Sig Ty Var
  atomicPureOps atomicSessionOps atomicSig bits smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE cost_e2eChallContainsE_le
  cost_e2eTrivialE_le cost_recvResultAccE cost_smRRecvE e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eDeleteE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks
  e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE
  e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy e2eSafeInjE e2eTrivialE
  ratchetKeyAdmissibleE recvResultAccE recvResultRejE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftExpr
  liftOpExpr liftPureOpExpr liftTy liftVar sessCurveOp sessPureOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (dlPostE2EE dlPreE2EE
  ijPostHop2E2EE ijPreE2EE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqE_liftExpr ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_caseOptE ok_notE)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (fpcPowLe isNoGrowFixedPureE
  liftExpr_caseOpt liftExpr_e2ePureOp liftExpr_ite liftExpr_letE liftExpr_pair ok_eval20
  ok_iteE_plain ok_letE_lift ok_pairE_lift ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx noPtEqE
  spkPureOnlyE)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (
  Hop2GsCoreInv fits_of_lt64 hop2GsCoreInv_mono)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (
  env_get_succ env_get_zero eval_liftExpr_pGet eval_liftExpr_pSet exprFitsW_liftExpr_pGet
  exprFitsW_liftExpr_pSet isOpFreeE loopX_le_of_mem ok_liftOpFree ok_liftOpFreeC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK (
  cost_e2eGsMk eval_liftExpr_e2eGsMk exprFitsW_liftExpr_e2eGsMk if_bool_both if_true_true
  isOpFreeE_e2eGsMk)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK

section Helpers

private theorem bits_le_193_of_fits' {w k : ℕ} (hw192 : w ≤ 192) (hk : Fits w k) :
    bits k ≤ 193 := by
  have hlt : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw192)
  unfold bits
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · decide
  · have hlog : Nat.log 2 k < 192 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt; omega

private theorem foldr_ite_cons_len_mem {α : Type} (p : α → Bool) :
    ∀ (ys : List α),
      (ys.foldr (fun y acc => if p y = true then y :: acc else acc) []).length ≤ ys.length ∧
      (∀ z ∈ ys.foldr (fun y acc => if p y = true then y :: acc else acc) [], z ∈ ys)
  | [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | y :: ys => by
      obtain ⟨ihL, ihM⟩ := foldr_ite_cons_len_mem p ys
      dsimp only [List.foldr, List.length_cons]
      by_cases hp : p y = true
      · simp only [hp, ↓reduceIte, List.length_cons, List.mem_cons]
        exact ⟨Nat.succ_le_succ ihL, fun z hz => hz.elim Or.inl (fun h => Or.inr (ihM z h))⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ihL.trans (Nat.le_succ _), fun z hz => List.mem_cons_of_mem y (ihM z hz)⟩

private theorem ite_cons_len_le {α : Type} (c : Bool) (y : α) (acc : List α) :
    (if c = true then y :: acc else acc).length ≤ acc.length + 1 := by cases c <;> simp

private theorem foldr_step_len_le {α : Type} {f : α → List α → List α} :
    ∀ (ys : List α), (∀ y acc, (f y acc).length ≤ acc.length + 1) → (ys.foldr f []).length ≤ ys.length
  | [], _ => le_rfl
  | y :: ys, hf => (hf y (ys.foldr f [])).trans (Nat.succ_le_succ (foldr_step_len_le ys hf))

private theorem foldr_filter_fits {α : Type} {w q : ℕ} (hq1Fit : Fits w (q + 1))
    {f : α → List α → List α} (hf : ∀ y acc, (f y acc).length ≤ acc.length + 1)
    (xs : List α) (j : ℕ) :
    Fits w ((((xs.take q).drop (j + 1)).foldr f []).length + 1) := by
  have hdrop : ((xs.take q).drop (j + 1)).length ≤ q := by
    rw [List.length_drop]; have := List.length_take_le q xs; omega
  exact lt_of_le_of_lt (Nat.add_le_add_right ((foldr_step_len_le _ hf).trans hdrop) 1) hq1Fit

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" e:max => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) e

@[simp] private theorem exprWork_liftExpr_boolEq
    (opX : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    {Γ : List (Ty ESig)} (a b : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprWork opX (LE (CryptoGames.SM.boolEq a b)) ρ =
    exprWork opX (LE a) ρ + exprWork opX (LE b) ρ := by
  dsimp only [CryptoGames.SM.boolEq, liftExpr, exprWork]; rw [Nat.max_self]

@[simp] private theorem exprFitsW_liftExpr_boolEq {w : ℕ} [BitCodec Pt] {Γ : List (Ty ESig)}
    (a b : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (CryptoGames.SM.boolEq a b)) ρ ↔
    (exprFitsW w (aEnc ℓ Pt) (LE a) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE b) ρ) := by
  dsimp only [CryptoGames.SM.boolEq, liftExpr, exprFitsW, Expr.eval]; split_ifs <;> simp

private theorem ok_evL {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {t : Ty ESig} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (e : Expr EOps Γ t)
    (hQ : ∀ ρ, P ρ → Q ρ ((LE e).eval ρ))
    (hfix : isNoGrowFixedPureE (LE e) = true := by rfl)
    (hBp : fpcPowLe 20 (LE e) = true := by rfl) :
    ctx.OK P (.ret (LE e)) Q (2 ^ 20) :=
  (ok_eval20 ctx (LE e) hfix hBp).conseq (fun _ h => h) (fun ρ _ hp hv => by rw [hv]; exact hQ ρ hp) le_rfl

private theorem ok_orEL {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a b : Expr EOps Γ .bool) {Ba Bb B : ℕ}
    (ha : ctx.OK P (.ret (LE a)) (fun _ _ => True) Ba)
    (hb : ctx.OK P (.ret (LE b)) (fun _ _ => True) Bb)
    (hB : Ba + max (2 ^ 20) Bb ≤ B) :
    ctx.OK P (.ret (LE (CryptoGames.SM.orE a b))) (fun _ _ => True) B := by
  dsimp only [CryptoGames.SM.orE]; rw [liftExpr_ite]
  exact (ok_iteE_plain (Bbody := max (2 ^ 20) Bb) ctx _ _ _ ha
    ((ok_trivial20 ctx (.bool true) rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hb.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_right _ _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

end Helpers

section StepSmRecvBookkeeping

/-- `ctx.OK` for lifted `e2eInTransitE q sE qPartyE cE` with **zero `B_wire` slope** (`≤ Bs + Bq + Bc
+ q * (1600 * ℓ + 2 ^ 25) + 2 ^ 24`), bounding `r.1.2.1 ≤ 2 * done + 2` whenever `out = some r`. -/
theorem ok_e2eInTransitE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (B_wire : ℕ) (hqFit : Fits w q) (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (qPartyE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (cE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (CryptoVerification.E2E.Costed.B 32))
    {Bs Bq Bc : ℕ}
    (hs : ctx.OK P (.ret (liftExpr sE)) (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hq : ctx.OK P (.ret (liftExpr qPartyE)) (fun _ _ => True) Bq)
    (hc : ctx.OK P (.ret (liftExpr cE))
      (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc) :
    ctx.OK P (.ret (liftExpr (e2eInTransitE q sE qPartyE cE)))
      (fun _ out => ∀ r, out = some r → (r.1.2.1 : ℕ) ≤ 2 * done + 2)
      (Bs + Bq + Bc + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 24) := by
  unfold e2eInTransitE
  let tTopE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  let findRaw : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (tTopE :: Γ) (.opt (e2eRecTy ℓ)) :=
    .findB q (e2eGsTrans (.fst .v0))
      (.and (CryptoGames.SM.boolEq (CryptoGames.SM.posSender (e2eRecPos .v0)) (.fst (.snd .v1)))
            (bytesEqE (e2eRecCt .v0) (.snd (.snd .v1))))
  refine ok_letE_lift
    (Q := fun _ out => ∀ r, out = some r → (r.1.2.1 : ℕ) ≤ 2 * done + 2)
    (Be := Bs + (Bq + Bc + 25600) + 25600)
    ctx (.pair sE (.pair qPartyE cE)) findRaw (by omega)
    (ok_pairE_lift ctx sE (.pair qPartyE cE) hs (ok_pairE_lift ctx qPartyE cE hq hc)) ?_
  let findL := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) findRaw
  have hqf : qFree ctx.tbl findL = true := ctx.qFree_of_pure findL (noPtEqE_liftExpr findRaw) rfl
  refine (show ctx.OK _ (.ret findL) _ (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 20) from by
    change SessOK w (aEnc ℓ Pt) ctx.A ctx.W _ (ctx.liftReC (.ret findL)) _ _
    rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree findL hqf]
    refine SessOK.ret ctx.A ctx.W ?_ ?_ ?_
    · intro ρ₁ ⟨_, hgs, _, hcB⟩ _
      rcases ρ₁ with _ | ⟨⟨gs0, qp0, c0⟩, ρ0⟩
      dsimp [envHd] at hgs hcB; have htrB := hgs.2.2.2.2.2.2.2.2.1
      dsimp only [findL, findRaw, e2eGsTrans, e2eRecPos, e2eRecCt, bytesEqE,
        CryptoGames.SM.posSender, e2ePureOp]
      simp only [exprFitsW_liftExpr_boolEq, liftOpExpr, liftPureOpExpr, sessPureOp,
        liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval,
        env_get_zero, env_get_succ, hqFit, true_and]
      intro r hr_take
      have hr1 : (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20 :=
        (htrB r (List.mem_of_mem_take hr_take)).2
      have ha1 := aEnc_bytes_length ℓ Pt 32 r.2.2.1; have ha2 := aEnc_bytes_length ℓ Pt 32 c0
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (r.2.2.1, c0) + 1 ≤
          r.2.2.1.length / 32 + c0.length / 32 + 7 := by
        show ((1 + ((r.2.2.1.length + 31) / 32 + 1) + ((c0.length + 31) / 32 + 1)) + 1) + 1 ≤ _; omega
      have hw192 := ctx.hw192
      have hm0 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hio
      have : 16 * 192 * (r.2.2.1.length / 32 + c0.length / 32 + 7) ≤ 256 * B_wire + 512 * ℓ + 2 ^ 24 := by omega
      exact ⟨trivial, lt_of_le_of_lt (show opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (r.2.2.1, c0) + 1) ≤ _ from hm0.trans this) hWireFit⟩
    · intro ρ₁ ⟨_, hgs, _, _⟩ _ r hr_eq
      rcases ρ₁ with _ | ⟨⟨gs0, qp0, c0⟩, ρ0⟩; dsimp [envHd] at hgs
      dsimp only [findL, findRaw, e2eGsTrans, liftExpr, liftVar, Expr.v0, Expr.eval, Env.get] at hr_eq
      exact (hgs.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_take (List.mem_of_find?_eq_some hr_eq))).1
    · intro ρ₁ ⟨_, hgs, _, _⟩ _
      rcases ρ₁ with _ | ⟨⟨gs0, qp0, c0⟩, ρ0⟩; dsimp [envHd] at hgs
      let o0 : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op := .inl (.inl (.inl (.inl (.bytesEq 32 32))))
      dsimp only [findL, findRaw, e2eGsTrans, e2eRecPos, e2eRecCt, bytesEqE,
        CryptoGames.SM.posSender, e2ePureOp]
      simp only [exprWork_liftExpr_boolEq, liftOpExpr, liftPureOpExpr, sessPureOp,
        liftExpr, liftVar, Expr.v0, Expr.v1, exprWork, Expr.eval, env_get_zero, env_get_succ]
      have hloop : loopX q gs0.2.2.2.2.2.2.1
          (fun r => (0 + 0) + ((0 + 0) + ctx.W.f o0 (r.2.2.1, c0))) ≤ q * (1600 * ℓ + 2 ^ 25) :=
        loopX_le_of_mem q _ gs0.2.2.2.2.2.2.1 fun r hr_take => by
          have hr1 : (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20 :=
            (hgs.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_take hr_take)).2
          have ha1 := aEnc_bytes_length ℓ Pt 32 r.2.2.1
          have hwf := ctx.wf_le_nonPtEq o0 (by dsimp only [o0]; rintro ⟨⟩) (r.2.2.1, c0)
          have hdiv : min r.2.2.1.length c0.length / w ≤ r.2.2.1.length / 64 :=
            (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (Nat.div_le_div_left ctx.hw64 (by decide))
          have hsz : sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) w o0 (r.2.2.1, c0) ≤ ℓ + 2 ^ 12 := by
            show min r.2.2.1.length c0.length / w + 1 ≤ ℓ + 2 ^ 12; omega
          have hcost : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o0 = 64 := rfl
          rw [hcost] at hwf; dsimp only [o0] at hwf hsz ⊢; omega
      dsimp only [o0] at hloop; omega).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `e2eDeleteE q sE posE`, preserving `Hop2GsCoreInv done`. -/
theorem ok_e2eDeleteE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (posE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ posTy)
    {Bs Bpos : ℕ}
    (hs : ctx.OK P (.ret (liftExpr sE)) (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hpos : ctx.OK P (.ret (liftExpr posE)) (fun _ _ => True) Bpos) :
    ctx.OK P (.ret (liftExpr (e2eDeleteE q sE posE)))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt done gs')
      (Bs + Bpos + q * 2 ^ 28 + 2 ^ 29) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  have hq1Fit : Fits w (q + 1) := lt_of_le_of_lt (by omega) h2qFit
  unfold e2eDeleteE
  let tDelTop : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) := .prod (e2eGsTy ℓ) posTy
  let delBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (tDelTop :: Γ) (e2eGsTy ℓ) :=
    let s0 : Expr _ _ (e2eGsTy ℓ) := .fst .v0
    e2eGsMk (e2eGsSt s0) (e2eGsB s0) (e2eGsWin s0) (e2eGsEpoch s0) (e2eGsIdx s0) (e2eGsTL s0)
      (.foldrB q (e2eGsTrans s0) .nil (.ite (.not (CryptoGames.SM.posEq (e2eRecPos .v0) (.snd .v2))) (.cons .v0 .v1) .v1))
      (.foldrB q (e2eGsChall s0) .nil (.ite (.not (CryptoGames.SM.posEq .v0 (.snd .v2))) (.cons .v0 .v1) .v1))
      (.foldrB q (e2eGsComp s0) .nil (.ite (.not (CryptoGames.SM.posEq .v0 (.snd .v2))) (.cons .v0 .v1) .v1))
      (e2eGsMaxAcc s0) (e2eGsLeaks s0) (e2eGsCorrs s0)
  refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt done gs')
    (Be := Bs + Bpos + 25600) ctx (.pair sE posE) delBody (by omega)
    (ok_pairE_lift ctx sE posE hs hpos) ?_
  refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt done gs')
    (B := q * 2 ^ 28 + 2 ^ 28) ctx delBody
    (by simp only [delBody, isOpFreeE_e2eGsMk, e2eRecPos, CryptoGames.SM.posEq,
          CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
          CryptoGames.SM.boolEq, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
          e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          isOpFreeE, Expr.v0, Expr.v1, Expr.v2]; rfl)
    (fun ρ₁ ⟨_, hgs, _⟩ _ => by
      rcases ρ₁ with _ | ⟨⟨gs0, pos0⟩, ρ0⟩; dsimp only [delBody]; rw [exprFitsW_liftExpr_e2eGsMk]
      simp only [e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
        CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, exprFitsW_liftExpr_boolEq,
        e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, exprFitsW, Expr.eval,
        env_get_zero, env_get_succ, hqFit, true_and, and_true]
      exact ⟨fun j _ _ => if_bool_both _ (foldr_filter_fits hq1Fit (fun y acc => ite_cons_len_le _ y acc) _ j) trivial,
        fun j _ _ => if_bool_both _ (foldr_filter_fits hq1Fit (fun y acc => ite_cons_len_le _ y acc) _ j) trivial,
        fun j _ _ => if_bool_both _ (foldr_filter_fits hq1Fit (fun y acc => ite_cons_len_le _ y acc) _ j) trivial⟩)
    (fun ρ₁ ⟨_, hgs, _⟩ _ => by
      rcases ρ₁ with _ | ⟨⟨gs0, pos0⟩, ρ0⟩; dsimp [envHd] at hgs
      obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hgs
      dsimp only [delBody]; rw [eval_liftExpr_e2eGsMk]
      simp only [e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
        CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
        e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, env_get_zero, env_get_succ]
      have htrFM := foldr_ite_cons_len_mem (fun x : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote =>
        !((if x.1.1 = true then pos0.1 else !pos0.1) && (decide (x.1.2.1 = pos0.2.1) && decide (x.1.2.2 = pos0.2.2))))
        (gs0.2.2.2.2.2.2.1.take q)
      have hchFM := foldr_ite_cons_len_mem (fun x : (liftTy (Pt := Pt) posTy).denote =>
        !((if x.1 = true then pos0.1 else !pos0.1) && (decide (x.2.1 = pos0.2.1) && decide (x.2.2 = pos0.2.2))))
        (gs0.2.2.2.2.2.2.2.1.take q)
      have hcoFM := foldr_ite_cons_len_mem (fun x : (liftTy (Pt := Pt) posTy).denote =>
        !((if x.1 = true then pos0.1 else !pos0.1) && (decide (x.2.1 = pos0.2.1) && decide (x.2.2 = pos0.2.2))))
        (gs0.2.2.2.2.2.2.2.2.1.take q)
      exact ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL,
        htrFM.1.trans (by rw [List.length_take]; exact (Nat.min_le_right q _).trans htrL),
        fun r hr => htrB r (List.mem_of_mem_take (htrFM.2 r hr)),
        hchFM.1.trans (by rw [List.length_take]; exact (Nat.min_le_right q _).trans hchL),
        hcoFM.1.trans (by rw [List.length_take]; exact (Nat.min_le_right q _).trans hcoL),
        hlkL, hcrL⟩)
    (by
      have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
      have hm31 : max (1 + 1 + 1) 1 = 3 := rfl
      simp only [delBody, cost_e2eGsMk, e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
        CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
        e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm31]; omega)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `e2eAcceptE q sE pE stE posE`, advancing `Hop2GsCoreInv done` to
`Hop2GsCoreInv (done + 1)`. -/
theorem ok_e2eAcceptE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (pE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (stE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ posTy)
    {Bs Bp Bst Bpos : ℕ}
    (hs : ctx.OK P (.ret (liftExpr sE)) (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hp : ctx.OK P (.ret (liftExpr pE)) (fun _ _ => True) Bp)
    (hst : ctx.OK P (.ret (liftExpr stE))
      (fun _ g => GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g) Bst)
    (hpos : ctx.OK P (.ret (liftExpr posE))
      (fun _ pos => (pos.2.1 : ℕ) ≤ 2 * (done + 1) + 2) Bpos) :
    ctx.OK P (.ret (liftExpr (e2eAcceptE q sE pE stE posE)))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Bs + Bp + Bst + 2 * Bpos + q * 2 ^ 28 + 2 ^ 31) := by
  unfold e2eAcceptE
  let tAccTop : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.GhostStT posTy))
  let accBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (tAccTop :: Γ) (e2eGsTy ℓ) :=
    let s1 : Expr _ _ (e2eGsTy ℓ) := .fst .v0
    let p0 : Expr _ _ .bool := .fst (.snd .v0)
    let st0 : Expr _ _ CryptoVerification.E2E.Costed.GhostStT := .fst (.snd (.snd .v0))
    let pos0 : Expr _ _ posTy := .snd (.snd (.snd .v0))
    let pEpoch : Expr _ _ .nat := CryptoGames.SM.posEpoch pos0
    let pIdx : Expr _ _ .nat := CryptoGames.SM.posIdx pos0
    e2eGsMk (CryptoGames.SM.pSet (e2eGsSt s1) p0 st0) (e2eGsB s1) (e2eGsWin s1)
      (CryptoGames.SM.pSet (e2eGsEpoch s1) p0 (CryptoGames.SM.maxN (CryptoGames.SM.pGet (e2eGsEpoch s1) p0) pEpoch))
      (e2eGsIdx s1) (e2eGsTL s1) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1)
      (CryptoGames.SM.maxAccSet (e2eGsMaxAcc s1) p0 pEpoch
        (CryptoGames.SM.maxN (CryptoGames.SM.maxAccGet (e2eGsMaxAcc s1) p0 pEpoch) pIdx))
      (e2eGsLeaks s1) (e2eGsCorrs s1)
  refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
    (Be := (Bs + Bpos + q * 2 ^ 28 + 2 ^ 29) + (Bp + (Bst + Bpos + 25600) + 25600) + 25600)
    ctx (.pair (e2eDeleteE q sE posE) (.pair pE (.pair stE posE))) accBody (by omega)
    (ok_pairE_lift ctx (e2eDeleteE q sE posE) (.pair pE (.pair stE posE))
      (ok_e2eDeleteE ctx h2qFit sE posE hs (hpos.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
      (ok_pairE_lift ctx pE (.pair stE posE) hp (ok_pairE_lift ctx stE posE hst hpos))) ?_
  refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs') (B := 2 ^ 30) ctx accBody
    (by simp only [accBody, isOpFreeE_e2eGsMk, CryptoGames.SM.pSet, CryptoGames.SM.pGet,
          CryptoGames.SM.maxAccSet, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxN,
          CryptoGames.SM.leN, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, isOpFreeE, Expr.v0]; rfl)
    (fun ρ₁ _ _ => by
      rcases ρ₁ with _ | ⟨⟨s1, p0, st0, pos0⟩, ρ0⟩; dsimp only [accBody]; rw [exprFitsW_liftExpr_e2eGsMk]
      simp [CryptoGames.SM.maxAccSet, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxN,
        CryptoGames.SM.leN, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
        e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        exprFitsW_liftExpr_pSet, exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW])
    (fun ρ₁ ⟨_, hgs, _, hst0, hpos0⟩ _ => by
      rcases ρ₁ with _ | ⟨⟨s1, p0, st0, pos0⟩, ρ0⟩; dsimp [envHd] at hgs hst0 hpos0; change Bool at p0
      obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hgs
      have hgA' := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgA
      have hgB' := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgB
      have hepA' : (s1.2.2.2.1.1 : ℕ) ≤ 2 * (done + 1) + 2 := (hepA : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_add_right _ 2)
      have hepB' : (s1.2.2.2.1.2 : ℕ) ≤ 2 * (done + 1) + 2 := (hepB : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_add_right _ 2)
      dsimp only [accBody]; rw [eval_liftExpr_e2eGsMk]
      simp only [CryptoGames.SM.maxAccSet, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxN,
        CryptoGames.SM.leN, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
        e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        eval_liftExpr_pSet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
      refine ⟨?_, ?_, ?_, ?_, (hiA : (_ : ℕ) ≤ done).trans (Nat.le_succ _),
        (hiB : (_ : ℕ) ≤ done).trans (Nat.le_succ _),
        fun m hm => (htL m hm).trans (Nat.le_add_right _ 2), htrL.trans (Nat.le_succ _),
        fun r hr => ⟨(htrB r hr).1.trans (Nat.le_add_right _ 2), (htrB r hr).2⟩,
        hchL.trans (Nat.le_succ _), hcoL.trans (Nat.le_succ _),
        hlkL.trans (Nat.le_succ _), hcrL.trans (Nat.le_succ _)⟩
      · cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
      · cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
      · cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact (by rintro (_ | _) <;> assumption : ∀ b : Bool, (if b = true then pos0.2.1 else s1.2.2.2.1.1) ≤ _) _
        · exact hepA'
      · cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact hepB'
        · exact (by rintro (_ | _) <;> assumption : ∀ b : Bool, (if b = true then pos0.2.1 else s1.2.2.2.1.2) ≤ _) _)
    (by simp only [accBody, cost_e2eGsMk, CryptoGames.SM.pSet, CryptoGames.SM.pGet,
          CryptoGames.SM.maxAccSet, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxN,
          CryptoGames.SM.leN, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.cost, Expr.v0]; omega)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `dlPreE2EE q` (`0 * B_wire` slope: `≤ q * (1600 * ℓ + 2 ^ 25) + 2 ^ 31`). -/
theorem ok_dlPreE2EE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (B_wire : ℕ) (h2qFit : Fits w (2 * q + 32))
    (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ y, out = .inr y → GhostSnapTightW ℓ Pt (2 * done + 2) y.1 ∧ (y.2.2.1 : ℕ) ≤ 2 * done + 2))
      (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 31) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let t0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  let tOut : Ty (atomicSig ℓ Pt) :=
    .sum (.prod (smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ)))
      (.prod GhostStT (liftTy (Pt := Pt) posTy))
  let QOut : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Env Δ → tOut.denote → Prop := fun _ out =>
    (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
    (∀ y, out = .inr y → GhostSnapTightW ℓ Pt (2 * done + 2) y.1 ∧ (y.2.2.1 : ℕ) ≤ 2 * done + 2)
  let tOutE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .sum (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ))
      (.prod CryptoVerification.E2E.Costed.GhostStT posTy)
  let inlRefuseE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) [t0] tOutE :=
    .inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0))
  have hinl : ∀ {P0 : Env (liftCtx (Pt := Pt) [t0]) → Prop} {B0 : ℕ}, 2 ^ 20 ≤ B0 →
      (∀ ρ, P0 ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) →
      ctx.OK P0 (.ret (liftExpr inlRefuseE)) QOut B0 := fun {P0} {B0} hB h0 =>
    (ok_evL (P := P0) (Q := @QOut _) ctx inlRefuseE fun ρ hp0 => by
      have hgs := h0 ρ hp0; rcases ρ with _ | ⟨⟨gs0, _, _⟩, _⟩; dsimp [envHd] at hgs
      dsimp only [QOut, inlRefuseE, smRRecvE, liftExpr, liftVar, Expr.v0, Expr.eval, Env.get]
      exact ⟨fun x hx => by cases hx; exact ⟨rfl, rfl, hop2GsCoreInv_mono (Nat.le_succ _) hgs⟩,
        fun _ hy => nomatch hy⟩).conseq (fun _ h => h) (fun _ _ _ h => h) hB
  dsimp only [dlPreE2EE]; rw [liftExpr_ite]
  have helse : ctx.OK P (.ret (liftExpr (Γ := [t0])
      (.caseOpt (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
        inlRefuseE (.inr (.pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (e2eRecPos .v0))))))
      QOut (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 30) := by
    rw [liftExpr_caseOpt]
    have htr := ok_e2eInTransitE (Γ := [t0]) ctx B_wire hqFit hWireFit
      (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (ok_evL (Γ := [t0]) (P := P) ctx (.fst .v0) fun ρ hp => by have h := (hP ρ hp).1; rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h)
      (ok_trivial20 (P := P) ctx _ rfl rfl)
      (ok_evL (Γ := [t0]) (P := P) ctx (.snd (.snd .v0)) fun ρ hp => by have h := (hP ρ hp).2; rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact h)
    let Γs : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [e2eRecTy ℓ, t0]
    exact (ok_caseOptE (t := tOut) (Q := QOut) (Bbody := 2 ^ 29) ctx _ _ _ htr
      (hinl (by decide) fun ρ hp0 => (hP ρ hp0.1).1)
      (ok_liftOpFree (Γ := Γs) (Q := fun ρ' y => QOut (envTl ρ') y) (B := 2 ^ 29) ctx
        ((.inr (.pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (e2eRecPos .v0))) : Expr _ Γs tOutE)
        rfl
        (fun ρ' _ _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩
          simp [e2eGsSt, e2eRecPos, exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW])
        (fun ρ' ⟨hp, hr0⟩ _ => by
          have hgs := (hP (envTl ρ') hp).1; have hr_ep := hr0 (envHd ρ') rfl
          rcases ρ' with _ | ⟨r0, _ | ⟨⟨gs0, p0, c0⟩, _⟩⟩; dsimp [envHd, envTl] at hgs hr_ep; change Bool at p0
          obtain ⟨hgA, hgB, _⟩ := hgs
          dsimp only [QOut, e2eGsSt, e2eRecPos]
          simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
          exact ⟨(fun _ hx => nomatch hx), fun y hy => by
            cases hy; cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨‹_›, hr_ep⟩⟩)
        rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (ok_iteE_plain (Bbody := q * (1600 * ℓ + 2 ^ 25) + 2 ^ 30) ctx _ _ _
    (ok_trivial20 (P := P) ctx _ rfl rfl) (hinl (by omega) fun ρ hp => (hP ρ hp).1) helse).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `dlPostE2EE q` (`≤ q * 2 ^ 29 + 2 ^ 32`), advancing `Hop2GsCoreInv` to
`done + 1` and ensuring `out.1.1 = none ∧ out.1.2.2 = none`. -/
theorem ok_dlPostE2EE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (h2qFit : Fits w (2 * q + 32))
    {P : Env [.prod (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
      (.prod (liftTy (Pt := Pt) posTy) (liftTy (Pt := Pt) (drRecvOutT ℓ)))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.1 ∧
      ((envHd ρ).2.1.2.1 : ℕ) ≤ 2 * (done + 1) + 2 ∧
      (∀ qd, (envHd ρ).2.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1)) :
    ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ out =>
        out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (q * 2 ^ 29 + 2 ^ 32) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let tIn : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))) (.prod posTy (drRecvOutT ℓ))
  let tQuad : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))
  let tOut : Ty (atomicSig ℓ Pt) := .prod (smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let QOut : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Env Δ → tOut.denote → Prop :=
    fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2
  dsimp only [dlPostE2EE]; rw [liftExpr_caseOpt]
  let Γs : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [tQuad, tIn]
  let Ps : Env (liftCtx (Pt := Pt) Γs) → Prop :=
    fun ρ' => P (envTl ρ') ∧ ∀ qd, some (envHd ρ') = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1
  have hsm_s : ctx.OK Ps (.ret (liftExpr (Γ := Γs)
      (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1)))
            .none (.some (.snd (.snd (.snd .v0))))))))))
      (fun _ (sm : (smRT GhostStT).denote) => sm.1 = none ∧ sm.2.2 = none) (q * 2 ^ 27 + 2 ^ 28) :=
    ok_liftOpFreeC (B := q * 2 ^ 27 + 2 ^ 28) ctx _
      (by simp only [smRRecvE, recvResultAccE, e2eChallContainsE, e2eGsChall, CryptoGames.SM.posEq,
            CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
            CryptoGames.SM.boolEq, isOpFreeE, Expr.v0, Expr.v1]; rfl)
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩
        dsimp only [smRRecvE, recvResultAccE, e2eChallContainsE, e2eGsChall, CryptoGames.SM.posEq,
          CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx]
        simp only [exprFitsW_liftExpr_boolEq, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW,
          Expr.eval, env_get_zero, env_get_succ, hqFit, true_and, and_true, implies_true]
        exact if_bool_both _ trivial trivial)
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)
      (by
        have hch := cost_e2eChallContainsE_le (ℓ := ℓ)
          (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) q
          (.fst (.fst (.v1 : Expr _ Γs _))) (.fst (.snd .v1))
        simp only [cost_smRRecvE, cost_recvResultAccE, Expr.cost, Expr.v0, Expr.v1] at hch ⊢; omega)
  have hacc_s := ok_e2eAcceptE ctx h2qFit (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))
    (.fst .v0) (.fst (.snd .v1))
    (ok_evL (P := Ps) ctx (.fst (.fst .v1)) fun ρ' hps => by
      have h := (hP (envTl ρ') hps.1).1; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
    (ok_trivial20 ctx _ rfl rfl)
    (ok_evL (P := Ps) ctx (.fst .v0) fun ρ' hps => by
      have h := hps.2 (envHd ρ') rfl; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
    (ok_evL (P := Ps) ctx (.fst (.snd .v1)) fun ρ' hps => by
      have h := (hP (envTl ρ') hps.1).2.1; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
  exact (ok_caseOptE (t := tOut)
    (Qe := fun _ (o : Option (liftTy (Pt := Pt) tQuad).denote) =>
      ∀ qd, o = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1)
    (Q := @QOut _) (Bbody := q * 2 ^ 29 + 2 ^ 31 + 2 ^ 30) ctx _ _ _
    (ok_evL (Γ := [tIn]) (P := P) ctx (.snd (.snd .v0)) fun ρ hp => by
      have h3 := (hP ρ hp).2.2; rcases ρ with _ | ⟨_, _⟩; exact h3)
    ((ok_evL (Γ := [tIn]) ctx (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
        (.fst (.fst .v0))) fun ρ ⟨hp, _⟩ => by
      have hgs := (hP ρ hp).1; rcases ρ with _ | ⟨_, _⟩
      exact ⟨rfl, rfl, hop2GsCoreInv_mono (Nat.le_succ _) hgs⟩).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ((ok_pairE_lift ctx _ _ hsm_s hacc_s).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `ijPreE2EE q 3` (`97 * B_wire + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 32`). -/
theorem ok_ijPreE2EE {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (B_wire : ℕ) (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q 3)))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g))
      (97 * B_wire + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 32) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  have hf3 : Fits w 3 := fits_of_lt64 ctx.hw64 3 (by decide)
  let t0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  let tOut : Ty (atomicSig ℓ Pt) := .sum (.prod (smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))) GhostStT
  let tOutIjE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .sum (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ))
      CryptoVerification.E2E.Costed.GhostStT
  let QOut : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Env Δ → tOut.denote → Prop := fun _ out =>
    (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
    (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g)
  dsimp only [ijPreE2EE]; rw [liftExpr_ite]
  have hc0 : ctx.OK P (.ret (liftExpr (Γ := [t0]) (.snd (.snd .v0))))
      (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) :=
    ok_evL (Γ := [t0]) (P := P) ctx (.snd (.snd .v0)) fun ρ hp => by have h := (hP ρ hp).2; rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact h
  have hisSome : ctx.OK P (.ret (liftExpr (Γ := [t0])
      (CryptoGames.SM.isSomeE (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0))))))
      (fun _ _ => True) (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 26) := by
    dsimp only [CryptoGames.SM.isSomeE]; rw [liftExpr_caseOpt]
    have htr := ok_e2eInTransitE (Γ := [t0]) ctx B_wire hqFit hWireFit
      (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (ok_evL ctx (.fst .v0) fun ρ hp => by have h := (hP ρ hp).1; rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h)
      (ok_trivial20 (P := P) ctx _ rfl rfl) hc0
    exact (ok_caseOptE (t := .bool) (Q := fun _ _ => True) (Bbody := 2 ^ 20) ctx _ _ _ htr
      (ok_trivial20 ctx (.bool false) rfl rfl) (ok_trivial20 ctx (.bool true) rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hsafeInj : ctx.OK P (.ret (liftExpr (Γ := [t0]) (.not (e2eSafeInjE 3 (.fst .v0)))))
      (fun _ _ => True) (2 ^ 29) :=
    ok_liftOpFree (B := 2 ^ 29) (Γ := [t0]) ctx (.not (e2eSafeInjE 3 (.fst .v0))) rfl
      (fun ρ hp _ => by
        have htL := (hP ρ hp).1.2.2.2.2.2.2.1; rcases ρ with _ | ⟨⟨gs0, _, _⟩, _⟩; dsimp [envHd] at htL
        dsimp only [e2eSafeInjE, CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          e2eGsTL, e2eGsEpoch]
        rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
        · simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0]
        · have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
            lt_of_le_of_lt ((Nat.add_le_add_right (htL tlVal htl0) 3).trans (by omega)) h2qFit
          simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0, hf3, htl_fit])
      (fun _ _ _ => trivial) rfl
  have hadm : ctx.OK P (.ret (liftExpr (Γ := [t0]) (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))
      (fun _ _ => True) (97 * B_wire + 2 ^ 23) := by
    change ctx.OK P (.ret (.not (sessCurveOp .checkRatchetKeyOnCurve (liftExpr (Γ := [t0]) (.snd (.snd .v0)))))) _ _
    exact (ok_notE ctx _ (ok_checkRatchetKeyOnCurve ctx B_wire _ hc0)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have href1 := ok_orEL (Γ := [t0]) (P := P) ctx _ _ hsafeInj hadm (B := 97 * B_wire + 2 ^ 30) (by omega)
  have href2 := ok_orEL (Γ := [t0]) (P := P) ctx _ _ hisSome href1
    (B := 97 * B_wire + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 30 + 2 ^ 27) (by omega)
  have href := ok_orEL (Γ := [t0]) (P := P) ctx (e2eGsWin (.fst .v0)) _ (ok_trivial20 (P := P) ctx _ rfl rfl)
    href2 (B := 97 * B_wire + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 31) (by omega)
  exact (ok_iteE_plain (Bbody := 2 ^ 29) ctx _ _ _ href
    ((ok_evL (Γ := [t0]) (P := P) (Q := @QOut _) ctx ((.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0))) : Expr _ [t0] tOutIjE)
      fun ρ hp => by
        have hgs := (hP ρ hp).1; rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; dsimp [envHd] at hgs
        dsimp only [QOut, smRRecvE, liftExpr, liftVar, Expr.v0, Expr.eval, Env.get]
        exact ⟨fun x hx => by cases hx; exact ⟨rfl, rfl, hop2GsCoreInv_mono (Nat.le_succ _) hgs⟩,
          fun _ hy => nomatch hy⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide))
    (ok_liftOpFree (Γ := [t0]) (P := P) (Q := QOut) (B := 2 ^ 29) ctx
      (.inr (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) : Expr _ [t0] tOutIjE) rfl
      (fun ρ _ _ => by rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; simp [e2eGsSt, exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW])
      (fun ρ hp _ => by
        have hgs := (hP ρ hp).1; rcases ρ with _ | ⟨⟨_, p0, _⟩, _⟩; dsimp [envHd] at hgs; change Bool at p0
        obtain ⟨hgA, hgB, _⟩ := hgs
        dsimp only [QOut, e2eGsSt]; simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
        exact ⟨(fun _ hx => nomatch hx), fun g hg_eq => by
          cases hg_eq; cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption⟩)
      rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `ijPostHop2E2EE q 3 qep` (`≤ q * 2 ^ 29 + 2 ^ 33`), advancing `Hop2GsCoreInv`
to `done + 1` and ensuring `out.1.1 = none ∧ out.1.2.2 = none`. -/
theorem ok_ijPostHop2E2EE {ℓ w done q qep : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qep + 1))
    {P : Env [.prod (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))
      (liftTy (Pt := Pt) (drRecvOutT ℓ))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.1 ∧
      (∀ qd, (envHd ρ).2 = some qd →
        GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2)) :
    ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q 3 qep)))
      (fun _ out =>
        out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1)
      (q * 2 ^ 29 + 2 ^ 33) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  have hf3 : Fits w 3 := fits_of_lt64 ctx.hw64 3 (by decide)
  have hbqep : bits (qep + 1) ≤ 193 := bits_le_193_of_fits' ctx.hw192 hqepFit
  let tIn : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))) (drRecvOutT ℓ)
  let tQuad : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))
  let tOut : Ty (atomicSig ℓ Pt) := .prod (smRT GhostStT) (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool)
  let QOut : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Env Δ → tOut.denote → Prop :=
    fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1
  dsimp only [ijPostHop2E2EE]; rw [liftExpr_caseOpt]
  let Γs : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [tQuad, tIn]
  let Ps : Env (liftCtx (Pt := Pt) Γs) → Prop :=
    fun ρ' => P (envTl ρ') ∧ ∀ qd, some (envHd ρ') = some qd →
      GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2
  let posRaw : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γs posTy :=
    .pair (CryptoGames.SM.otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
  have hgs_s : ctx.OK Ps (.ret (liftExpr (Γ := Γs) (.fst (.fst .v1))))
      (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) (2 ^ 20) :=
    ok_evL ctx (.fst (.fst .v1)) fun ρ' hps => by have h := (hP (envTl ρ') hps.1).1; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h
  have hacc_s := ok_e2eAcceptE ctx h2qFit (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) posRaw
    hgs_s (ok_trivial20 (P := Ps) ctx _ rfl rfl)
    (ok_evL ctx (.fst .v0) fun ρ' hps => by have h := (hps.2 (envHd ρ') rfl).1; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
    (ok_evL ctx posRaw fun ρ' hps => by have h := (hps.2 (envHd ρ') rfl).2; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
  have hwin_gs : ctx.OK Ps (.ret (liftExpr (Γ := Γs) (e2eGsSetWin (.fst (.fst .v1)) (.bool true))))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs') (2 ^ 29) := by
    unfold e2eGsSetWin
    let winBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        (.prod (e2eGsTy ℓ) .bool :: Γs) (e2eGsTy ℓ) :=
      let s0 : Expr _ _ (e2eGsTy ℓ) := .fst .v0
      e2eGsMk (e2eGsSt s0) (e2eGsB s0) (.snd .v0) (e2eGsEpoch s0) (e2eGsIdx s0) (e2eGsTL s0)
        (e2eGsTrans s0) (e2eGsChall s0) (e2eGsComp s0) (e2eGsMaxAcc s0) (e2eGsLeaks s0) (e2eGsCorrs s0)
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := 2 ^ 20 + 2 ^ 20 + 25600) ctx (.pair (.fst (.fst .v1)) (.bool true)) winBody
      (by decide) (ok_pairE_lift ctx _ (.bool true) hgs_s (ok_trivial20 (P := Ps) ctx _ rfl rfl)) ?_
    refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs') (B := 2 ^ 28 + 2 ^ 27) ctx winBody
      (by simp only [winBody, isOpFreeE_e2eGsMk, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL,
            e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, isOpFreeE, Expr.v0]; rfl)
      (fun ρ₂ _ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _⟩; dsimp only [winBody]; rw [exprFitsW_liftExpr_e2eGsMk]
        simp [e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
          e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftExpr, liftVar, Expr.v0, exprFitsW])
      (fun ρ₂ ⟨_, hgs, _⟩ _ => by
        rcases ρ₂ with _ | ⟨⟨s0, _⟩, _⟩; dsimp [envHd] at hgs
        obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hgs
        dsimp only [winBody]; rw [eval_liftExpr_e2eGsMk]
        simp only [e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
          e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
        exact hop2GsCoreInv_mono (Nat.le_succ _) ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩)
      (by simp only [winBody, cost_e2eGsMk, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL,
            e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.cost, Expr.v0]; omega)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  have htriv : ctx.OK Ps (.ret (liftExpr (Γ := Γs) (e2eTrivialE q 3 (.fst (.fst .v1)) posRaw)))
      (fun _ _ => True) (q * 2 ^ 27 + 2 ^ 28) :=
    ok_liftOpFreeC (B := q * 2 ^ 27 + 2 ^ 28) ctx (e2eTrivialE q 3 (.fst (.fst .v1)) posRaw)
      (by simp only [e2eTrivialE, posRaw, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL,
            e2eRecPos, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.otherE,
            CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
            CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.orE, isOpFreeE, Expr.v0, Expr.v1]; rfl)
      (fun ρ' hps _ => by
        have htL := (hP (envTl ρ') hps.1).1.2.2.2.2.2.2.1
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨gs1, _, _⟩, _⟩, _⟩⟩; dsimp [envHd, envTl] at htL
        dsimp only [e2eTrivialE, posRaw, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL,
          e2eRecPos, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.otherE,
          CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
          CryptoGames.SM.posIdx, CryptoGames.SM.orE]
        rcases htl0 : gs1.2.2.2.2.2.1 with _ | tlVal
        · simp only [exprFitsW_liftExpr_boolEq, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW,
            Expr.eval, env_get_zero, env_get_succ, htl0, if_true_true, hqFit, and_true, implies_true]
        · have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
            lt_of_le_of_lt ((Nat.add_le_add_right (htL tlVal htl0) 3).trans (by omega)) h2qFit
          simp only [exprFitsW_liftExpr_boolEq, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW,
            Expr.eval, env_get_zero, env_get_succ, htl0, if_true_true, hqFit, hf3, htl_fit, and_true, implies_true])
      (fun _ _ _ => trivial)
      (by
        have hc := cost_e2eTrivialE_le (ℓ := ℓ)
          (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          q 3 (.fst (.fst (.v1 : Expr _ Γs _))) posRaw
        have hb3 : bits 3 = 2 := by decide
        simp only [posRaw, CryptoGames.SM.otherE, Expr.cost, Expr.v0, Expr.v1, hb3] at hc ⊢; omega)
  have hinner_ite : ctx.OK Ps (.ret (liftExpr (Γ := Γs)
      (.ite (e2eTrivialE q 3 (.fst (.fst .v1)) posRaw)
        (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
          (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.some (.snd (.snd (.snd .v0)))))))
          (.pair (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) posRaw) (.bool true)))
        (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
          (.pair (e2eGsSetWin (.fst (.fst .v1)) (.bool true)) (.bool false))))))
      (fun ρ' out => QOut (envTl ρ') out) (q * 2 ^ 29 + 2 ^ 32) := by
    rw [liftExpr_ite]
    exact (ok_iteE_plain (Bbody := q * 2 ^ 28 + 2 ^ 31 + 2 ^ 28) ctx _ _ _ htriv
      ((ok_pairE_lift ctx _ _
        (ok_evL (P := Ps) (Q := fun _ (sm : (smRT GhostStT).denote) => sm.1 = none ∧ sm.2.2 = none)
          ctx _ fun ρ' _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)
        (ok_pairE_lift ctx _ (.bool true) hacc_s (ok_trivial20 (P := Ps) ctx _ rfl rfl))).conseq
        (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2⟩, h3, _⟩ => ⟨h1, h2, h3⟩) (by omega))
      ((ok_pairE_lift ctx _ _
        (ok_evL (P := Ps) (Q := fun _ (sm : (smRT GhostStT).denote) => sm.1 = none ∧ sm.2.2 = none)
          ctx _ fun ρ' _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)
        (ok_pairE_lift ctx _ (.bool false) hwin_gs (ok_trivial20 (P := Ps) ctx _ rfl rfl))).conseq
        (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2⟩, h3, _⟩ => ⟨h1, h2, h3⟩) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hs_br : ctx.OK Ps (.ret (liftExpr (Γ := Γs)
      (.ite (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
        (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
          (.pair (.fst (.fst .v1)) (.bool false)))
        (.ite (e2eTrivialE q 3 (.fst (.fst .v1)) posRaw)
          (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.some (.snd (.snd (.snd .v0)))))))
            (.pair (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) posRaw) (.bool true)))
          (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
            (.pair (e2eGsSetWin (.fst (.fst .v1)) (.bool true)) (.bool false)))))))
      (fun ρ' out => QOut (envTl ρ') out) (q * 2 ^ 29 + 2 ^ 32 + 2 ^ 31) := by
    rw [liftExpr_ite]
    exact (ok_iteE_plain (Bbody := q * 2 ^ 29 + 2 ^ 32) ctx _ _ _
      (ok_liftOpFreeC (B := 2 ^ 29) ctx (.lt (.nat (qep + 1)) (.fst (.snd .v0))) rfl
        (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp [liftExpr, liftVar, Expr.v0, exprFitsW, hqepFit])
        (fun _ _ _ => trivial) (by simp only [Expr.cost, Expr.v0]; omega))
      ((ok_evL (P := Ps) ctx (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
          (.pair (.fst (.fst .v1)) (.bool false))) fun ρ' hps => by
        have hgs := (hP (envTl ρ') hps.1).1; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact ⟨rfl, rfl, hop2GsCoreInv_mono (Nat.le_succ _) hgs⟩).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))
      hinner_ite).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (ok_caseOptE (t := tOut)
    (Qe := fun _ (o : Option (liftTy (Pt := Pt) tQuad).denote) =>
      ∀ qd, o = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2)
    (Q := @QOut _) (Bbody := q * 2 ^ 29 + 2 ^ 32 + 2 ^ 31) ctx _ _ _
    (ok_evL (Γ := [tIn]) (P := P) ctx (.snd .v0) fun ρ hp => by have h2 := (hP ρ hp).2; rcases ρ with _ | ⟨_, _⟩; exact h2)
    ((ok_evL (Γ := [tIn]) ctx (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
        (.pair (.fst (.fst .v0)) (.bool false))) fun ρ ⟨hp, _⟩ => by
      have hgs := (hP ρ hp).1; rcases ρ with _ | ⟨_, _⟩
      exact ⟨rfl, rfl, hop2GsCoreInv_mono (Nat.le_succ _) hgs⟩).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))
    hs_br).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end StepSmRecvBookkeeping

end Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK
