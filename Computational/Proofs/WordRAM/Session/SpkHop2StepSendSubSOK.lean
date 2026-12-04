/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported DrSimFullCerts and Hop2GsMidSendInv
public import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK  -- proof-setup: allow-public-import Hop2GsCoreInv, Hop2ModeCerts, and embedAtomicSmp appear in exported Hop-2 send sub-theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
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
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PK
  PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var atomicPureOps atomicSessionOps atomicSig bits
  coinOnlyIface e2eSessionCodec recvResultT smQT smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eLeakE e2eRecComp
  e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy e2eRecordE e2eSafeChE e2eSafeInjE e2eSendOKE
  e2eTrivialE ratchetKeyAdmissibleE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface coinE2ESamplers
  drReceiveAtomicC drSendAtomicC emptyE2EIface liftCompCoins liftCompEmpty liftCtx liftExpr liftRen
  liftTy liftVar renComp renExpr sessCurveOp sessPureOp wk1Comp wk1Expr wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC sendPostE2EC
  trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (dlPostE2EE dlPreE2EE
  ijPostHop2E2EE ijPreE2EE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bind ok_bool ok_caseOpt
  ok_caseOptE ok_consE ok_fstE ok_ite ok_iteE ok_nat ok_nil ok_none ok_notE
  ok_pureOpE ok_renComp ok_renExpr ok_sndE ok_unit ok_var ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (isFixedIoPureOp isFixedPureOpSession isNoGrowFixedPureE
 liftExpr_e2ePureOp liftExpr_letE liftExpr_none liftExpr_pair liftExpr_some
 ok_eval20 ok_fixedPureE ok_fixedPurePow ok_iteE_plain ok_letE_lift ok_letE_sub ok_noGrowFixedPureE
 ok_noGrowPow ok_pairE_lift ok_someE_lift ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx noPtEqE
  spkPureOnlyE)

open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (
  Hop2GsCoreInv embedAtomicSmp fits_of_lt64)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK

section StepPureAndDrHelpers

@[simp] theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[simp] theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

@[simp] theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envHd (Env.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envTl (Env.cons x ρ) = ρ := rfl

/-- Fast syntactic op-freeness predicate (`rfl` even under symbolic `.nat` / loop bounds). -/
@[expose] def isOpFreeE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => isOpFreeE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .findB _ a b
  | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => isOpFreeE a && isOpFreeE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b =>
    isOpFreeE c && isOpFreeE a && isOpFreeE b

/-- Any op-free `e2eOps` expression lifts to `ExprOps (isFixedPureOpSession · = true)`. -/
theorem exprOps_liftExpr_opFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      isOpFreeE e = true →
      ExprOps (fun o => isFixedPureOpSession o = true)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOps_liftExpr_opFree a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .letE a b, h
  | _, _, .tget a b, h => by
    dsimp only [isOpFreeE] at h
    rw [Bool.and_eq_true] at h
    exact ⟨exprOps_liftExpr_opFree a h.1, exprOps_liftExpr_opFree b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h => by
    dsimp only [isOpFreeE] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨exprOps_liftExpr_opFree c h.1.1, exprOps_liftExpr_opFree a h.1.2,
      exprOps_liftExpr_opFree b h.2⟩

/-- Zero-unfolding `ctx.OK` helper for op-free `e2eOps` expressions: bounds `(liftExpr e).cost`
via `AtomicSessionBridge.liftExpr_cost` (`32768 * 32 = 1048576`) without running `whnf` on
`liftExpr` over symbolic contexts. -/
theorem ok_liftOpFreeC {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (hop : isOpFreeE e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) e) ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e).eval ρ))
    (hcost : 1048576 * e.cost ≤ B) :
    ctx.OK P (.ret (liftExpr e)) Q B :=
  ok_fixedPureE ctx (liftExpr e) (exprOps_liftExpr_opFree e hop) hfit hQ
    (by
      have hlc := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
        (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) e
      omega)

theorem ok_liftOpFree {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (hop : isOpFreeE e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) e) ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e).eval ρ))
    (hraw : Nat.ble e.cost 512 = true)
    (hB : 1048576 * 512 ≤ B := by decide) :
    ctx.OK P (.ret (liftExpr e)) Q B :=
  ok_liftOpFreeC ctx e hop hfit hQ
    ((Nat.mul_le_mul_left 1048576 (Nat.le_of_ble_eq_true hraw)).trans hB)

@[simp] theorem exprFitsW_liftExpr_pGet {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (CryptoGames.SM.pGet p b)) ρ ↔
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p) ρ ∧
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) b) ρ := by
  dsimp only [CryptoGames.SM.pGet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval]
  by_cases hb : (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) b).eval ρ = true <;> simp [hb]

@[simp] theorem eval_liftExpr_pGet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (CryptoGames.SM.pGet p b)).eval ρ =
    if (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) b).eval ρ = true
      then ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p).eval ρ).2
      else ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p).eval ρ).1 := rfl

@[simp] theorem exprFitsW_liftExpr_pSet {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (v : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (CryptoGames.SM.pSet p b v)) ρ ↔
    (exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p) ρ ∧
     exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) b) ρ) ∧
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) v) ρ := by
  dsimp only [CryptoGames.SM.pSet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval]
  split_ifs <;> simp [and_assoc]

@[simp] theorem eval_liftExpr_pSet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.prod t t))
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (v : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (CryptoGames.SM.pSet p b v)).eval ρ =
    if (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) b).eval ρ = true
      then (((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p).eval ρ).1,
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) v).eval ρ)
      else ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) v).eval ρ,
        ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p).eval ρ).2) := rfl

/-- Interface bundle matching `SpkDrSimDrSend.ok_drSendC` (`Be + 16384 * ℓ + 5 * 2 ^ 36`) and
`SpkDrSimDrRecv.ok_drReceiveAtomicC` (`Be + 330 * B_wire + 8192 * ℓ + 8 * 2 ^ 36 ≤ 384 * B_wire + …`)
on `close-headlines`. -/
structure DrSimFullCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) : Prop where
  ok_drSend_coin :
    ∀ {epMax : ℕ}, Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
        {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
        (inpE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
          (.prod CryptoVerification.E2E.Costed.GhostStT
            (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
        {Ba : ℕ},
        ctx.OK P (.ret (liftExpr inpE)) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) Ba →
        ctx.OK P
          (embedAtomicSmp ctx.I₀
            (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
              (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
                (coinE2EIface (coinOnlyIface ℓ Pt)) inpE)))
          (fun _ out =>
            GhostSnapTightW ℓ Pt (epMax + 1) out.1 ∧
            (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
            out.2.length ≤ 3 * ℓ + 2 ^ 18)
          (Ba + 16384 * ℓ + 2 ^ 38 + 2 ^ 36)
  ok_drReceive :
    ∀ {epMax : ℕ} (B_wire : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24) →
      ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
        (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
          (.prod GhostStT (.prod (B 32) BV256))) {Ba : ℕ},
        ctx.OK P (.ret inpE)
          (fun _ x => GhostSnapTightW ℓ Pt epMax x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_wire) Ba →
        ctx.OK P
          (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (withAtomicSmp ctx.I₀) inpE)
          (fun _ out => ∀ g' tOut idxOut pt, out = some (g', (tOut, (idxOut, pt))) →
            GhostSnapTightW ℓ Pt (epMax + 1) g' ∧ tOut ≤ epMax + 1 ∧ idxOut ≤ 2 ^ 32)
          (Ba + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37)

/-- Element-dependent `loopX` bound over `xs.take K`. -/
theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) :
    loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x hx)
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := List.length_take_le K xs
  exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right c h3)

/-- Element-dependent `foldrX` bound over `xs.take K`. -/
theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) {g : α → β → ℕ} (K c : ℕ)
    (xs : List α) (z : β) (hg : ∀ x ∈ xs.take K, ∀ acc, g x acc ≤ c) :
    foldrX f g (xs.take K) z ≤ K * c := by
  have haux : ∀ (ys : List α), (∀ x ∈ ys, ∀ acc, g x acc ≤ c) → foldrX f g ys z ≤ ys.length * c := by
    intro ys hys
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      have hy := hys y List.mem_cons_self (ys.foldr f z)
      have htl := ih (fun u hu => hys u (List.mem_cons_of_mem y hu))
      simp only [foldrX, List.length_cons, Nat.succ_mul]
      omega
  exact (haux (xs.take K) hg).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Derive `ctx.OK` for the `drSendC` call inside `sendPostE2EC`. -/
theorem ok_drSendC_sendPost {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hdr : DrSimFullCerts ctx)
    (hepFit : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] → Prop}
    (hP : ∀ ρ, P ρ →
      GhostSnapTightW ℓ Pt epMax (envHd ρ).1.1.1 ∧ GhostSnapTightW ℓ Pt epMax (envHd ρ).1.1.2) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
            (coinE2EIface (coinOnlyIface ℓ Pt))
            (Γ := [.prod (e2eGsTy ℓ)
              (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
                CryptoVerification.E2E.Costed.BV512))])
            (.pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0)))
              (.snd (.snd .v0))))))
      (fun _ out =>
        GhostSnapTightW ℓ Pt (epMax + 1) out.1 ∧
        (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.2.length ≤ 3 * ℓ + 2 ^ 18)
      (2 ^ 29 + 16384 * ℓ + 2 ^ 38 + 2 ^ 36) := by
  let tInpE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
  let inpE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod (e2eGsTy ℓ)
        (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
          CryptoVerification.E2E.Costed.BV512))]
      tInpE :=
    .pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
  have hinp : ctx.OK P (.ret (liftExpr inpE))
      (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) (2 ^ 29) := by
    refine ok_liftOpFree (B := 2 ^ 29) ctx inpE rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨hd, _⟩
        dsimp only [inpE, e2eGsSt]
        simp only [liftExpr_pair, exprFitsW, exprFitsW_liftExpr_pGet]
        exact ⟨⟨trivial, trivial⟩, trivial⟩)
      (fun ρ hp _ => by
        obtain ⟨hgA, hgB⟩ := hP ρ hp
        rcases ρ with _ | ⟨hd, _⟩
        dsimp [envHd] at hgA hgB
        simp only [inpE, e2eGsSt, liftExpr_pair, eval_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
        by_cases hb0 : hd.2.1 = true <;> simp [hb0, hgA, hgB])
      rfl
  exact hdr.ok_drSend_coin hepFit hep144 inpE hinp

/-- Mid-send game-state invariant right after `e2eEpMgmtE`: `epoch`, `tL`, and `leaks` may have
advanced to `done + 1`, while `st` is still `GhostSnapTightW ℓ Pt (2 * done + 2)` and `trans`/`chall`/`comp`
still have length `≤ done`. -/
@[expose] def Hop2GsMidSendInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.1 ∧
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.2 ∧
  gs.2.2.2.1.1 ≤ 2 * done + 3 ∧
  gs.2.2.2.1.2 ≤ 2 * done + 3 ∧
  gs.2.2.2.2.1.1 ≤ done ∧
  gs.2.2.2.2.1.2 ≤ done ∧
  (∀ m, gs.2.2.2.2.2.1 = some m → m ≤ 2 * done + 3) ∧
  gs.2.2.2.2.2.2.1.length ≤ done ∧
  (∀ r ∈ gs.2.2.2.2.2.2.1,
    r.1.2.1 ≤ 2 * done + 2 ∧ (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20) ∧
  gs.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ done + 1 ∧
  gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ done

theorem hop2GsMidSendInv_of_core {ℓ done : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h : Hop2GsCoreInv ℓ Pt done gs) :
    Hop2GsMidSendInv ℓ Pt done gs := by
  obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := h
  change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
  exact ⟨hgA, hgB, by show (_ : ℕ) ≤ _; omega, by show (_ : ℕ) ≤ _; omega,
    hiA, hiB,
    fun m hm => (htL m hm : (m : ℕ) ≤ 2 * done + 2).trans (Nat.le_succ _),
    htrL, htrB, hchL, hcoL, hlkL.trans (Nat.le_succ _), hcrL⟩

/-- `ctx.OK` for lifted `e2eLeakE` (`≤ Bs + Bep + 2 ^ 25`), preserving `epoch` and establishing
`Hop2GsMidSendInv done`. -/
theorem ok_e2eLeakE_send {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (epE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    {Bs Bep : ℕ}
    (hs : ctx.OK P (.ret (liftExpr sE))
      (fun ρ gs =>
        gs = (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) sE).eval ρ ∧
        Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hep : ctx.OK P (.ret (liftExpr epE)) (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) Bep) :
    ctx.OK P (.ret (liftExpr (e2eLeakE sE epE)))
      (fun ρ gs' =>
        Hop2GsMidSendInv ℓ Pt done gs' ∧
        gs'.2.2.2.1 = ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) sE).eval ρ).2.2.2.1)
      (Bs + Bep + 2 ^ 30) := by
  unfold e2eLeakE
  let leakBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (.prod (e2eGsTy ℓ) .nat :: Γ) (e2eGsTy ℓ) :=
    let s0 : Expr _ _ (e2eGsTy ℓ) := .fst .v0
    let l0 : Expr _ _ .nat := .snd .v0
    .letE (CryptoGames.SM.maxOptE (e2eGsTL s0) l0)
      (let m : Expr _ _ .nat := .v0
       let s1 : Expr _ _ (e2eGsTy ℓ) := .fst .v1
       e2eGsMk (e2eGsSt s1) (e2eGsB s1) (e2eGsWin s1) (e2eGsEpoch s1) (e2eGsIdx s1)
         (.some m) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1) (e2eGsMaxAcc s1)
         (.cons m (e2eGsLeaks s1)) (e2eGsCorrs s1))
  refine ok_letE_lift (Be := Bs + Bep + 25600) ctx (.pair sE epE) leakBody (by omega)
    (ok_pairE_lift ctx sE epE hs hep) ?_
  refine (ok_liftOpFreeC (B := 2 ^ 29) ctx leakBody rfl ?_ ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro ρ1 ⟨_, ⟨_, hgs⟩, hep0⟩ _
    rcases ρ1 with _ | ⟨⟨gs0, ep0⟩, ρ0⟩
    dsimp [envHd, envTl] at hgs hep0
    obtain ⟨_, _, _, _, _, _, htL, _, _, _, _, hlkL, _⟩ := hgs
    change (ep0 : ℕ) ≤ 2 * done + 3 at hep0
    have hlk_fit : Fits w (gs0.2.2.2.2.2.2.2.2.2.2.1.length + 1) :=
      lt_of_le_of_lt (by omega) h2qFit
    dsimp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
      e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval]
    rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
    · simp [hlk_fit, htl0]
    · simp [hlk_fit, htl0]
  · intro ρ1 ⟨h0, ⟨hgs_eq, hgs⟩, hep0⟩ _
    rcases ρ1 with _ | ⟨⟨gs0, ep0⟩, ρ0⟩
    dsimp [envHd, envTl] at h0 hgs_eq hgs hep0
    obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hgs
    refine ⟨?_, ?_⟩
    · refine ⟨hgA, hgB,
        (hepA : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_succ _),
        (hepB : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_succ _),
        hiA, hiB, ?_, htrL, htrB, hchL, hcoL, ?_, hcrL⟩
      · intro m hm
        simp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
          e2eGsMk, e2eGsTL, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
          env_get_zero, env_get_succ] at hm
        rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
        · rw [htl0] at hm
          have hm' := Option.some.inj hm
          exact hm' ▸ hep0
        · rw [htl0] at hm
          have htl_le : (tlVal : ℕ) ≤ 2 * done + 2 := htL tlVal htl0
          simp only at hm
          have hite : ∀ (b : Bool), (if b = true then ep0 else tlVal) ≤ 2 * done + 3 := by
            rintro (_ | _)
            · exact htl_le.trans (Nat.le_succ _)
            · exact hep0
          exact Option.some.inj hm ▸ hite _
      · dsimp only [leakBody, e2eGsMk, e2eGsLeaks, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
          env_get_zero, env_get_succ, List.length_cons]
        exact Nat.succ_le_succ hlkL
    · rw [envTl_cons, ← hgs_eq]; rfl
  · simp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
      e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.cost, Expr.v0, Expr.v1]
    omega

/-- `ctx.OK` for lifted `e2eEpMgmtE 3 qepc` (`≤ Bs + Bp + Bbad + 2 ^ 31`), advancing
`Hop2GsCoreInv done` to `Hop2GsMidSendInv done`. -/
theorem ok_e2eEpMgmtE_send {ℓ w done q qepc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (pE badE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    {Bs Bp Bbad : ℕ}
    (hs : ctx.OK P (.ret (liftExpr sE)) (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hp : ctx.OK P (.ret (liftExpr pE)) (fun _ _ => True) Bp)
    (hbad : ctx.OK P (.ret (liftExpr badE)) (fun _ _ => True) Bbad) :
    ctx.OK P
      (.ret (liftExpr (e2eEpMgmtE 3 qepc sE pE badE)))
      (fun _ out => ∀ gs', out = some gs' → Hop2GsMidSendInv ℓ Pt done gs')
      (Bs + Bp + Bbad + 2 ^ 33) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hf0 := hf64 0 (by decide)
  have hf1 := hf64 1 (by decide)
  have hf2 := hf64 2 (by decide)
  have hf3 := hf64 3 (by decide)
  have hqep0 : Fits w qepc := lt_of_le_of_lt (by omega) hqepFit
  have hbits_qepc : bits qepc ≤ 193 := by
    have hlt : qepc < 2 ^ 192 := lt_of_lt_of_le hqep0 (Nat.pow_le_pow_right (by decide) ctx.hw192)
    unfold bits
    rcases Nat.eq_zero_or_pos qepc with rfl | hpos
    · decide
    · have hlog : Nat.log 2 qepc < 192 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
      omega
  unfold e2eEpMgmtE
  refine ok_letE_lift (Be := Bs + (Bp + Bbad + 25600) + 25600) ctx
    (.pair sE (.pair pE badE)) _ (by omega)
    (ok_pairE_lift ctx sE (.pair pE badE) hs (ok_pairE_lift ctx pE badE hp hbad)) ?_
  let Γ1 := Ty.prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ
  let s0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 (e2eGsTy ℓ) :=
    .fst .v0
  let p0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 .bool :=
    .fst (.snd .v0)
  let bad0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 .bool :=
    .snd (.snd .v0)
  let epP : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 .nat :=
    CryptoGames.SM.pGet (e2eGsEpoch s0) p0
  let epNext : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 .nat :=
    .add epP (.nat 1)
  have hsends_cond : ctx.OK
      (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
        P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
      (.ret (liftExpr (CryptoGames.SM.sendsInE p0 epNext)))
      (fun _ _ => True) (2 ^ 29) := by
    refine ok_liftOpFree (B := 2 ^ 29) ctx (CryptoGames.SM.sendsInE p0 epNext) rfl
      ?_ (fun _ _ _ => trivial) rfl
    intro ρ1 ⟨_, hgs, _⟩ _
    rcases ρ1 with _ | ⟨⟨gs0, p_v, bad_v⟩, ρ0⟩
    dsimp [envHd] at hgs
    change Bool at p_v
    obtain ⟨_, _, hepA, hepB, _⟩ := hgs
    change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
    have hepA_fit : Fits w ((gs0.2.2.2.1.1 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
    have hepB_fit : Fits w ((gs0.2.2.2.1.2 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
    dsimp only [s0, p0, epP, epNext, CryptoGames.SM.sendsInE, e2eGsEpoch]
    cases p_v
    · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
        exprFitsW, Expr.eval, hf1, hf2, hepA_fit]
    · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
        exprFitsW, Expr.eval, hf0, hf1, hf2, hepB_fit]
  refine (ok_iteE_plain (Bbody := 2 ^ 32) ctx (liftExpr (CryptoGames.SM.sendsInE p0 epNext)) _ _
    hsends_cond ?_ ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · -- `sendsInE p0 epNext = true` branch:
    have hlt_next : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr (.lt (.nat qepc) epNext)))
        (fun _ _ => True) (2 ^ 29) := by
      refine ok_liftOpFreeC (B := 2 ^ 29) ctx (.lt (.nat qepc) epNext) rfl
        ?_ (fun _ _ _ => trivial) ?_
      · intro ρ1 ⟨_, hgs, _⟩ _
        rcases ρ1 with _ | ⟨⟨gs0, p_v, bad_v⟩, ρ0⟩
        dsimp [envHd] at hgs
        change Bool at p_v
        obtain ⟨_, _, hepA, hepB, _⟩ := hgs
        change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
        have hepA_fit : Fits w ((gs0.2.2.2.1.1 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
        have hepB_fit : Fits w ((gs0.2.2.2.1.2 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
        dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
        cases p_v
        · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
            exprFitsW, Expr.eval, hqep0, hf1, hepA_fit]
        · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
            exprFitsW, Expr.eval, hqep0, hf1, hepB_fit]
      · have hb1 : bits 1 = 1 := by decide
        dsimp only [s0, p0, epP, epNext, CryptoGames.SM.pGet, e2eGsEpoch,
          Expr.cost, Expr.v0, hb1]
        omega
    refine (ok_iteE_plain (Bbody := 2 ^ 31 + 2 ^ 30) ctx (liftExpr (.lt (.nat qepc) epNext)) _ _
      hlt_next
      (by
        refine (ok_none ctx).conseq (fun _ _ => trivial) ?_ (by decide)
        intro _ _ _ hy _ h; rw [hy] at h; cases h)
      ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
    -- `.letE (.ite (.and bad0 (.not (e2eSafeChE 3 s0 p0))) (e2eLeakE s0 epNext) s0) body2`
    have hs0_ok : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr s0))
        (fun ρ1 gs =>
          gs = (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) s0).eval ρ1 ∧
          Hop2GsCoreInv ℓ Pt done gs) 2 := by
      exact (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq
        (fun _ _ => trivial)
        (fun ρ1 _ ⟨_, hgs, _⟩ ⟨p, h1, hp_eq⟩ => by
          rcases ρ1 with _ | ⟨⟨gs0, _⟩, _⟩
          dsimp [envHd] at hgs
          rw [env_get_zero] at hp_eq
          subst hp_eq
          subst h1
          exact ⟨rfl, hgs⟩)
        (by decide)
    have hepNext_ok : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr epNext))
        (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) (2 ^ 29) := by
      refine ok_liftOpFree (B := 2 ^ 29) ctx epNext rfl ?_ ?_ rfl
      · intro ρ1 ⟨_, hgs, _⟩ _
        rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩
        dsimp [envHd] at hgs
        change Bool at p_v
        obtain ⟨_, _, hepA, hepB, _⟩ := hgs
        change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
        have hepA_fit : Fits w ((gs0.2.2.2.1.1 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
        have hepB_fit : Fits w ((gs0.2.2.2.1.2 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
        dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
        cases p_v
        · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
            exprFitsW, Expr.eval, hf1, hepA_fit]
        · simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
            exprFitsW, Expr.eval, hf1, hepB_fit]
      · intro ρ1 ⟨_, hgs, _⟩ _
        rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩
        dsimp [envHd] at hgs
        change Bool at p_v
        obtain ⟨_, _, hepA, hepB, _⟩ := hgs
        dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
        cases p_v
        · simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval,
            env_get_zero, ↓reduceIte, Bool.false_eq_true]
          exact Nat.succ_le_succ hepA
        · simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval,
            env_get_zero, ↓reduceIte]
          exact Nat.succ_le_succ hepB
    have hcond_leak : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr (.and bad0 (.not (e2eSafeChE 3 s0 p0)))))
        (fun _ _ => True) (2 ^ 29) := by
      refine ok_liftOpFree (B := 2 ^ 29) ctx (.and bad0 (.not (e2eSafeChE 3 s0 p0))) rfl
        ?_ (fun _ _ _ => trivial) rfl
      intro ρ1 ⟨_, hgs, _⟩ _
      rcases ρ1 with _ | ⟨⟨gs0, p_v, bad_v⟩, _⟩
      dsimp [envHd] at hgs
      change Bool at p_v bad_v
      obtain ⟨_, _, _, _, _, _, htL, _⟩ := hgs
      dsimp only [s0, p0, bad0, e2eSafeChE, CryptoGames.SM.healedByE, e2eGsEpoch, e2eGsTL]
      rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
      · simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval, htl0]
      · have htl_le : (tlVal : ℕ) ≤ 2 * done + 2 := htL tlVal htl0
        have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
          lt_of_le_of_lt (Nat.add_le_add_right htl_le 3 |>.trans (by omega)) h2qFit
        cases p_v <;>
          simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, CryptoGames.SM.leN,
            liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0, hf3, htl_fit]
    have hleak_ite : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr (.ite (.and bad0 (.not (e2eSafeChE 3 s0 p0))) (e2eLeakE s0 epNext) s0)))
        (fun ρ1 s1 =>
          Hop2GsMidSendInv ℓ Pt done s1 ∧
          s1.2.2.2.1 = ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) s0).eval ρ1).2.2.2.1)
        (2 ^ 31 + 2 ^ 20) := by
      refine (ok_iteE_plain (Bbody := 2 ^ 30 + 2 ^ 29 + 2) ctx _ _ _ hcond_leak
        (ok_e2eLeakE_send ctx hd h2qFit s0 epNext hs0_ok hepNext_ok)
        (hs0_ok.conseq (fun _ h => h)
          (fun _ _ _ ⟨heq, hc⟩ => ⟨hop2GsMidSendInv_of_core hc, by rw [heq]⟩)
          (by decide))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by decide)
    let epMgmtBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        (e2eGsTy ℓ :: Γ1) (.opt (e2eGsTy ℓ)) :=
      let s1 : Expr _ _ (e2eGsTy ℓ) := .v0
      let p1 : Expr _ _ .bool := .fst (.snd .v1)
      let ep1 : Expr _ _ .nat := .add (CryptoGames.SM.pGet (e2eGsEpoch s1) p1) (.nat 1)
      .some (e2eGsMk (e2eGsSt s1) (e2eGsB s1) (e2eGsWin s1)
        (CryptoGames.SM.pSet (e2eGsEpoch s1) p1 ep1)
        (CryptoGames.SM.pSet (e2eGsIdx s1) p1 (.nat 0))
        (e2eGsTL s1) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1)
        (e2eGsMaxAcc s1) (e2eGsLeaks s1) (e2eGsCorrs s1))
    refine ok_letE_lift (Be := 2 ^ 31 + 2 ^ 20) ctx
      (.ite (.and bad0 (.not (e2eSafeChE 3 s0 p0))) (e2eLeakE s0 epNext) s0) epMgmtBody (by decide)
      hleak_ite ?_
    refine (ok_liftOpFreeC (B := 2 ^ 29) ctx epMgmtBody rfl ?_ ?_ ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
    · intro ρ2 ⟨⟨_, hgs0, _⟩, hs1, hep_eq⟩ _
      rcases ρ2 with _ | ⟨s1, _ | ⟨⟨gs0, p_v, bad_v⟩, ρ0⟩⟩
      change Bool at p_v
      dsimp [envHd, envTl] at hgs0 hs1 hep_eq
      obtain ⟨_, _, hepA, hepB, _⟩ := hgs0
      change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
      have hs1A : Fits w ((s1.2.2.2.1.1 : ℕ) + 1) := by
        have h1 : s1.2.2.2.1.1 = gs0.2.2.2.1.1 := congrArg Prod.fst hep_eq
        rw [h1]; exact lt_of_le_of_lt (by omega) h2qFit
      have hs1B : Fits w ((s1.2.2.2.1.2 : ℕ) + 1) := by
        have h2 : s1.2.2.2.1.2 = gs0.2.2.2.1.2 := congrArg Prod.snd hep_eq
        rw [h2]; exact lt_of_le_of_lt (by omega) h2qFit
      dsimp only [epMgmtBody, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
        e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs]
      cases p_v
      · simp [exprFitsW_liftExpr_pSet, exprFitsW_liftExpr_pGet, eval_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hf0, hf1, hs1A]
      · simp [exprFitsW_liftExpr_pSet, exprFitsW_liftExpr_pGet, eval_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hf0, hf1, hs1B]
    · intro ρ2 ⟨⟨_, hgs0, _⟩, hs1, hep_eq⟩ _ gs' hsome
      rcases ρ2 with _ | ⟨s1, _ | ⟨⟨gs0, p_v, bad_v⟩, ρ0⟩⟩
      change Bool at p_v
      dsimp [envHd, envTl] at hgs0 hs1 hep_eq
      obtain ⟨_, _, hepA0, hepB0, _⟩ := hgs0
      obtain ⟨hgA, hgB, _, _, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hs1
      change (_ : ℕ) ≤ 2 * done + 2 at hepA0 hepB0
      change (_ : ℕ) ≤ done at hiA hiB
      have hs1A : (s1.2.2.2.1.1 : ℕ) ≤ 2 * done + 2 := by
        have h1 : s1.2.2.2.1.1 = gs0.2.2.2.1.1 := congrArg Prod.fst hep_eq
        rw [h1]; exact hepA0
      have hs1B : (s1.2.2.2.1.2 : ℕ) ≤ 2 * done + 2 := by
        have h2 : s1.2.2.2.1.2 = gs0.2.2.2.1.2 := congrArg Prod.snd hep_eq
        rw [h2]; exact hepB0
      dsimp only [epMgmtBody, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
        e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs] at hsome
      simp only [eval_liftExpr_pSet, eval_liftExpr_pGet,
        liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ] at hsome
      have hsome' := Option.some.inj hsome
      subst hsome'
      cases p_v
      · simp only [↓reduceIte, Bool.false_eq_true]
        exact ⟨hgA, hgB,
          Nat.succ_le_succ hs1A, hs1B.trans (Nat.le_succ _),
          Nat.zero_le _, hiB,
          htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩
      · simp only [↓reduceIte]
        exact ⟨hgA, hgB,
          hs1A.trans (Nat.le_succ _), Nat.succ_le_succ hs1B,
          hiA, Nat.zero_le _,
          htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩
    · have hb0 : bits 0 = 1 := by decide
      have hb1 : bits 1 = 1 := by decide
      simp only [epMgmtBody, CryptoGames.SM.pGet, CryptoGames.SM.pSet,
        e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
        Expr.cost, Expr.v0, Expr.v1, hb0, hb1]
      omega
  · -- `sendsInE p0 epNext = false` branch:
    have hlt_cur : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr (.lt (.nat qepc) epP)))
        (fun _ _ => True) (2 ^ 28) := by
      refine ok_liftOpFreeC (B := 2 ^ 28) ctx (.lt (.nat qepc) epP) rfl
        ?_ (fun _ _ _ => trivial) ?_
      · intro ρ1 _ _
        rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩
        dsimp only [s0, p0, epP, e2eGsEpoch]
        simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW, hqep0]
      · dsimp only [s0, p0, epP, CryptoGames.SM.pGet, e2eGsEpoch, Expr.cost, Expr.v0]
        omega
    have hs0_mid : ctx.OK
        (fun ρ1 : Env (liftCtx (Pt := Pt) Γ1) =>
          P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True)
        (.ret (liftExpr s0))
        (fun _ gs0 => Hop2GsMidSendInv ℓ Pt done gs0) 2 :=
      (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq
        (fun _ _ => trivial)
        (fun ρ1 _ ⟨_, hgs, _⟩ ⟨p, h1, hp_eq⟩ => by
          rcases ρ1 with _ | ⟨⟨gs0, _⟩, _⟩
          dsimp [envHd] at hgs
          rw [env_get_zero] at hp_eq
          subst hp_eq
          subst h1
          exact hop2GsMidSendInv_of_core hgs)
        (by decide)
    refine (ok_iteE_plain (Bbody := 2 ^ 25) ctx (liftExpr (.lt (.nat qepc) epP)) _ _
      hlt_cur
      (by
        refine (ok_none ctx).conseq (fun _ _ => trivial) ?_ (by decide)
        intro _ _ _ hy _ h; rw [hy] at h; cases h)
      ((ok_someE_lift ctx s0 hs0_mid).conseq
        (fun _ h => h)
        (fun _ _ _ ⟨gs0, heq, hmid⟩ gs' hsome => by
          rw [heq] at hsome
          exact Option.some.inj hsome ▸ hmid)
        (by decide))).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)

end StepPureAndDrHelpers

end Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK
