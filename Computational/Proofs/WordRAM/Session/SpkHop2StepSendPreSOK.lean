/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported Hop-2 send/corrupt theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK  -- proof-setup: allow-public-import DrSimFullCerts, Hop2GsMidSendInv, and send-side helpers appear in exported Hop-2 send/corrupt theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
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
  coinOnlyIface e2eSessionCodec liftRen recvResultT smQT smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eLeakE e2eRecComp
  e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy e2eRecordE e2eSafeChE e2eSafeInjE e2eSendOKE
  e2eTrivialE ratchetKeyAdmissibleE recvResultAccE recvResultRejE smRCorrE smRRecvE smRWireE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface coinE2ESamplers
  emptyE2EIface liftCompCoins liftCtx liftExpr liftTy liftVar renComp renExpr sessCurveOp sessPureOp
  wk1Comp wk1Expr zeroPqxdhPrims)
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
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqE_liftExpr ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bind ok_bool ok_caseOpt
  ok_caseOptE ok_caseOpt_any ok_caseSum_any ok_consE ok_fstE ok_ite ok_iteE
  ok_ite_any ok_nat ok_nil ok_none ok_notE ok_pureOpE ok_sndE ok_unit ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (isFixedIoPureOp isFixedPureOpSession isNoGrowFixedPureE
 liftExpr_e2ePureOp liftExpr_letE liftExpr_none liftExpr_pair liftExpr_some ok_eval20 ok_fixedPureE
 ok_fixedPurePow ok_iteE_plain ok_letE_lift ok_letE_sub ok_noGrowFixedPureE ok_noGrowPow
 ok_pairE_lift ok_someE_lift ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx noPtEqE
  spkPureOnlyE)

open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (
  Hop2GsCoreInv embedAtomicSmp fits_of_lt64 hop2GsCoreInv_mono)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (
  DrSimFullCerts Hop2GsMidSendInv env_get_succ env_get_zero eval_liftExpr_pGet eval_liftExpr_pSet
  exprFitsW_liftExpr_pGet exprFitsW_liftExpr_pSet exprOps_liftExpr_opFree isOpFreeE
  ok_drSendC_sendPost ok_e2eEpMgmtE_send ok_e2eLeakE_send ok_liftOpFree ok_liftOpFreeC)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK

section StepSmBookkeeping

@[simp] theorem if_true_true (b : Bool) : (if b = true then True else True) = True := by
  cases b <;> rfl

@[simp] theorem exprFitsW_liftExpr_e2eGsMk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ _)
    (a2 : Expr _ Γ _) (a3 : Expr _ Γ _) (a4 : Expr _ Γ _) (a5 : Expr _ Γ _) (a6 : Expr _ Γ _)
    (a7 : Expr _ Γ _) (a8 : Expr _ Γ _) (a9 : Expr _ Γ _) (a10 : Expr _ Γ _) (a11 : Expr _ Γ _)
    (a12 : Expr _ Γ _)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) ρ =
    (exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a1) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a2) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a3) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a4) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a5) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a6) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a7) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a8) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a9) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a10) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a11) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a12) ρ) :=
  rfl

@[simp] theorem eval_liftExpr_e2eGsMk {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ _)
    (a2 : Expr _ Γ _) (a3 : Expr _ Γ _) (a4 : Expr _ Γ _) (a5 : Expr _ Γ _) (a6 : Expr _ Γ _)
    (a7 : Expr _ Γ _) (a8 : Expr _ Γ _) (a9 : Expr _ Γ _) (a10 : Expr _ Γ _) (a11 : Expr _ Γ _)
    (a12 : Expr _ Γ _)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).eval ρ =
    ((liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a1).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a2).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a3).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a4).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a5).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a6).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a7).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a8).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a9).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a10).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a11).eval ρ,
      (liftExpr (Dh := Dh) (encPt := encPt) (lam := lam) a12).eval ρ) :=
  rfl

@[simp] theorem isOpFreeE_e2eGsMk {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr O' Γ _) (a2 : Expr O' Γ _) (a3 : Expr O' Γ _) (a4 : Expr O' Γ _)
    (a5 : Expr O' Γ _) (a6 : Expr O' Γ _) (a7 : Expr O' Γ _) (a8 : Expr O' Γ _)
    (a9 : Expr O' Γ _) (a10 : Expr O' Γ _) (a11 : Expr O' Γ _) (a12 : Expr O' Γ _) :
    isOpFreeE (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
    (isOpFreeE a1 && (isOpFreeE a2 && (isOpFreeE a3 && (isOpFreeE a4 &&
      (isOpFreeE a5 && (isOpFreeE a6 && (isOpFreeE a7 && (isOpFreeE a8 &&
        (isOpFreeE a9 && (isOpFreeE a10 && (isOpFreeE a11 && isOpFreeE a12))))))))))) :=
  rfl

@[simp] theorem cost_e2eGsMk {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr O' Γ _) (a2 : Expr O' Γ _) (a3 : Expr O' Γ _) (a4 : Expr O' Γ _)
    (a5 : Expr O' Γ _) (a6 : Expr O' Γ _) (a7 : Expr O' Γ _) (a8 : Expr O' Γ _)
    (a9 : Expr O' Γ _) (a10 : Expr O' Γ _) (a11 : Expr O' Γ _) (a12 : Expr O' Γ _) :
    (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).cost =
    11 + a1.cost + a2.cost + a3.cost + a4.cost + a5.cost + a6.cost +
      a7.cost + a8.cost + a9.cost + a10.cost + a11.cost + a12.cost := by
  dsimp only [e2eGsMk, Expr.cost]
  omega

private theorem if_bool_true_left (b : Bool) {P : Prop} (h : P) :
    (if b = true then True else P) := by
  cases b
  · exact h
  · trivial

theorem if_bool_both (b : Bool) {P Q : Prop} (hp : P) (hq : Q) :
    (if b = true then P else Q) := by
  cases b
  · exact hq
  · exact hp

theorem isOpFreeE_e2eRecordE {ℓ q Δ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (st' : Expr O' Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr O' Γ posTy) (m : Expr O' Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr O' Γ (CryptoVerification.E2E.Costed.B 32)) (isCh : Expr O' Γ .bool)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true) (hst : isOpFreeE st' = true)
    (hpos : isOpFreeE pos = true) (hm : isOpFreeE m = true) (hct : isOpFreeE ct = true)
    (hch : isOpFreeE isCh = true) :
    isOpFreeE (e2eRecordE q Δ s p st' pos m ct isCh) = true := by
  simp only [e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg,
    e2eRecCt, e2eRecComp, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.pGet,
    CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
    CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.orE,
    e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, Expr.v2, hs, hp, hst, hpos, hm, hct, hch]
  rfl

theorem isOpFreeE_e2eAfterCorrAllowedE {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true) :
    isOpFreeE (e2eAfterCorrAllowedE s p) = true := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN,
    CryptoGames.SM.leN, CryptoGames.SM.pGet,
    e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, hs, hp]
  rfl

theorem isOpFreeE_e2eDeleteE {ℓ q : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy)
    (hs : isOpFreeE s = true) (hpos : isOpFreeE pos = true) :
    isOpFreeE (e2eDeleteE q s pos) = true := by
  simp only [e2eDeleteE, e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
    e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, Expr.v2, hs, hpos]
  rfl

theorem isOpFreeE_e2eAcceptE {ℓ q : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (st' : Expr O' Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr O' Γ posTy)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true)
    (hst : isOpFreeE st' = true) (hpos : isOpFreeE pos = true) :
    isOpFreeE (e2eAcceptE q s p st' pos) = true := by
  simp only [e2eAcceptE, e2eDeleteE, e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
    CryptoGames.SM.pGet, CryptoGames.SM.pSet, CryptoGames.SM.maxAccGet,
    CryptoGames.SM.maxAccSet, CryptoGames.SM.maxN, CryptoGames.SM.leN,
    e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, Expr.v2, hs, hp, hst, hpos]
  rfl

/-- `ctx.OK` for `embedAtomicSmp ctx.I₀ (liftCompCoins rfl (e2eSamIfNec512C … optR))` (`≤ 2 ^ 22`). -/
theorem ok_e2eSamIfNec512C {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (optR : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.opt CryptoVerification.E2E.Costed.BV512))
    (hng : isNoGrowFixedPureE
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) optR) = true)
    (hcost : 32768 *
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) optR).cost ≤ 2 ^ 20) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (e2eSamIfNec512C
            (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
            optR)))
      (fun _ _ => True) (2 ^ 22) := by
  change ctx.OK P
    (.caseOpt (liftExpr optR)
      (.bind (.sample (I := withAtomicSmp ctx.I₀) (UniformSamplerTag.base .bv512) .unit)
        (.ret (.pair (.var .zero) (.bool false))))
      (.ret (.pair (.var .zero) (.bool true))))
    (fun _ _ => True) (2 ^ 22)
  have hopt : ctx.OK P (.ret (liftExpr optR)) (fun _ _ => True) (2 ^ 20) :=
    ok_noGrowFixedPureE ctx (liftExpr optR) hng (fun _ _ _ => trivial) hcost
  have hnone_br : ∀ {P0 : Env (liftCtx (Pt := Pt) Γ) → Prop},
      ctx.OK P0
        (.bind (.sample (I := withAtomicSmp ctx.I₀) (UniformSamplerTag.base .bv512) .unit)
          (.ret (.pair (.var .zero) (.bool false))))
        (fun _ _ => True) (2 ^ 20 + 6) := fun {P0} =>
    (ok_bind ctx (ctx.ok_draw512 (P := P0))
      (ok_trivial20 ctx (.pair (.var .zero) (.bool false)) rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  have hsome_br : ∀ {P0 : Env (BV512 :: liftCtx (Pt := Pt) Γ) → Prop},
      ctx.OK P0 (.ret (.pair (.var .zero) (.bool true))) (fun _ _ => True) (2 ^ 20 + 6) := fun {_} =>
    (ok_trivial20 ctx (.pair (.var .zero) (.bool true)) rfl rfl).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  exact (ok_caseOpt_any (Bbody := 2 ^ 20 + 6) ctx (liftExpr optR) _ _ hopt hnone_br hsome_br).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by decide)

/-- `ctx.OK` for lifted `trPreE2EC qepc` (`≤ 2 ^ 26`), establishing `Hop2GsMidSendInv done` when
`some`. -/
theorem ok_trPreE2EC {ℓ w done q qepc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT (.opt BV512)))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qepc)))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
      (2 ^ 34) := by
  have hf0 := fits_of_lt64 ctx.hw64 0 (by decide)
  let tArgE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      (.opt CryptoVerification.E2E.Costed.BV512)))
  dsimp only [trPreE2EC]
  have hcond_e :
      ∀ {P0 : Env [liftTy (Pt := Pt) tArgE] → Prop},
        ctx.OK P0
          (.ret (liftExpr (Γ := [tArgE])
            (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))))
          (fun _ _ => True) (2 ^ 29) := fun {P0} => by
    refine ok_liftOpFreeC (B := 2 ^ 29) ctx
      (Γ := [tArgE])
      (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))
      rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨arg0, _⟩
        simp only [CryptoGames.SM.orE, e2eSendOKE, e2eGsEpoch, e2eGsWin,
          liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval, env_get_zero, hf0]
        exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, if_bool_true_left _ trivial⟩)
      (fun _ _ _ => trivial)
      (by
        have hs := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eSendOKE_le
          (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          (.fst (.v0 : Expr _ [tArgE] _)) (.fst (.snd .v0))
        simp only [CryptoGames.SM.orE, e2eGsWin, Expr.cost, Expr.v0] at hs ⊢
        omega)
  have hnone_ret :
      ∀ {Δ} {P0 : Env Δ → Prop},
        ctx.OK P0
          (.ret (.none : Expr _ Δ (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))))
          (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 33 + 2 ^ 28) := fun {_} {_} =>
    (ok_none ctx).conseq (fun _ h => h) (fun _ _ _ hnone _ hs => by rw [hnone] at hs; cases hs)
      (by decide)
  have hsam := ok_e2eSamIfNec512C (Γ := [tArgE]) (P := fun ρ => P ρ ∧ True) ctx
    (.snd (.snd (.snd (.v0 : Expr _ [tArgE] tArgE)))) rfl
    (by dsimp [liftExpr, liftVar, Expr.v0, Expr.cost]; decide)
  let Γ1 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [.prod CryptoVerification.E2E.Costed.BV512 .bool, tArgE]
  let P1_tr : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ' => (P (envTl ρ') ∧ True) ∧ True
  have hgs1 :
      ctx.OK P1_tr
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (Γ := Γ1) (.fst .v1)))
        (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) (2 ^ 20) := by
    refine (ok_eval20 (P := P1_tr) ctx
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Γ1) (.fst .v1)) rfl rfl).conseq
      (fun _ h => h) ?_ le_rfl
    intro ρ' gs hP1 hgs_eq
    obtain ⟨⟨hp, _⟩, _⟩ := hP1
    have hinv := hP (envTl ρ') hp
    rcases ρ' with _ | ⟨_, _ | ⟨arg0, _⟩⟩
    rw [hgs_eq]
    dsimp [envHd, envTl] at hinv ⊢
    simp only [liftExpr, liftVar, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
    exact hinv
  have hep := ok_e2eEpMgmtE_send (Γ := Γ1) ctx hd h2qFit hqepFit
    (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
    hgs1
    (ok_trivial20 ctx _ rfl rfl)
    (ok_trivial20 ctx _ rfl rfl)
  let Γ2 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool, tArgE]
  let P2_tr : Env (liftCtx (Pt := Pt) Γ2) → Prop :=
    fun ρ'' =>
      P1_tr (envTl ρ'') ∧
      (∀ gs', some (envHd ρ'') = some gs' → Hop2GsMidSendInv ℓ Pt done gs')
  have hsome_ret :
      ctx.OK P2_tr
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2)
          (.some (.pair .v0 (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))))
        (fun _ (out : Option ((liftTy (Pt := Pt) (e2eGsTy ℓ)).denote × (Plain ℓ × BitVec 512))) =>
          ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 20) := by
    refine (ok_eval20 (P := P2_tr) ctx
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2)
        (.some (.pair .v0 (.pair (.fst (.snd (.snd .v2))) (.fst .v1)))))
      rfl rfl).conseq (fun _ h => h) ?_ le_rfl
    intro ρ'' out hP2 hout v hv
    obtain ⟨_, hmid⟩ := hP2
    rcases ρ'' with _ | ⟨gs', _ | ⟨rb, _ | ⟨arg0, _⟩⟩⟩
    rw [hout] at hv
    cases hv
    exact hmid gs' rfl
  let hep_e := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ1) (e2eEpMgmtE 3 qepc (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
  have hnone1 :
      ctx.OK
        (fun ρ' : Env (liftCtx (Pt := Pt) Γ1) =>
          ((P (envTl ρ') ∧ True) ∧ True) ∧
          (∀ gs', (none : Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) = some gs' →
            Hop2GsMidSendInv ℓ Pt done gs'))
        (.ret (.none : Expr _ (liftCtx (Pt := Pt) Γ1)
          (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))))
        (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 20) :=
    (ok_none ctx).conseq (fun _ h => h)
      (fun _ _ _ hnone _ hs => by rw [hnone] at hs; cases hs)
      (by decide)
  have hcase := ok_caseOpt_any
    (t := .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))
    (Q := fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    (Bbody := 2 ^ 20) ctx hep_e _ _ hep hnone1 hsome_ret
  have helse := (ok_bind
    (b := .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))
    (Qb := fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    ctx hsam hcase).conseq (B' := 2 ^ 33 + 2 ^ 28) (fun _ h => h) (fun _ _ _ h => h) (by decide)
  exact (ok_ite_any (Bbody := 2 ^ 33 + 2 ^ 28) ctx _ _ _
    hcond_e hnone_ret helse).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)

/-- `ctx.OK` for lifted `chPreE2EC qepc` (`≤ 2 ^ 34`), establishing `Hop2GsMidSendInv done` when
`some`. -/
theorem ok_chPreE2EC {ℓ w done q qepc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qepc)))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
      (2 ^ 34) := by
  have hf0 := fits_of_lt64 ctx.hw64 0 (by decide)
  have hf3 := fits_of_lt64 ctx.hw64 3 (by decide)
  let tArgE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
  dsimp only [chPreE2EC]
  have hcond_e :
      ∀ {P0 : Env [liftTy (Pt := Pt) tArgE] → Prop},
        ctx.OK P0
          (.ret (liftExpr (Γ := [tArgE])
            (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))))
          (fun _ _ => True) (2 ^ 29) := fun {P0} => by
    refine ok_liftOpFreeC (B := 2 ^ 29) ctx
      (Γ := [tArgE])
      (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))
      rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨arg0, _⟩
        simp only [CryptoGames.SM.orE, e2eSendOKE, e2eGsEpoch, e2eGsWin,
          liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval, env_get_zero, hf0]
        exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, if_bool_true_left _ trivial⟩)
      (fun _ _ _ => trivial)
      (by
        have hs := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eSendOKE_le
          (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          (.fst (.v0 : Expr _ [tArgE] _)) (.fst (.snd .v0))
        simp only [CryptoGames.SM.orE, e2eGsWin, Expr.cost, Expr.v0] at hs ⊢
        omega)
  have hnone_ret :
      ∀ {Δ} {P0 : Env Δ → Prop},
        ctx.OK P0
          (.ret (.none : Expr _ Δ (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))))
          (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 33 + 2 ^ 30) := fun {_} {_} =>
    (ok_none ctx).conseq (fun _ h => h) (fun _ _ _ hnone _ hs => by rw [hnone] at hs; cases hs)
      (by decide)
  have hsam := ok_e2eSamIfNec512C (Γ := [tArgE]) (P := fun ρ => P ρ ∧ True) ctx
    (.snd (.snd (.snd (.snd (.v0 : Expr _ [tArgE] tArgE))))) rfl
    (by dsimp [liftExpr, liftVar, Expr.v0, Expr.cost]; decide)
  let Γ1 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [.prod CryptoVerification.E2E.Costed.BV512 .bool, tArgE]
  let P1_ch : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ' => (P (envTl ρ') ∧ True) ∧ True
  have hgs1 :
      ctx.OK P1_ch
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (Γ := Γ1) (.fst .v1)))
        (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) (2 ^ 20) := by
    refine (ok_eval20 (P := P1_ch) ctx
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Γ1) (.fst .v1)) rfl rfl).conseq
      (fun _ h => h) ?_ le_rfl
    intro ρ' gs hP1 hgs_eq
    obtain ⟨⟨hp, _⟩, _⟩ := hP1
    have hinv := hP (envTl ρ') hp
    rcases ρ' with _ | ⟨_, _ | ⟨arg0, _⟩⟩
    rw [hgs_eq]
    dsimp [envHd, envTl] at hinv ⊢
    simp only [liftExpr, liftVar, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
    exact hinv
  have hep := ok_e2eEpMgmtE_send (Γ := Γ1) ctx hd h2qFit hqepFit
    (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
    hgs1
    (ok_trivial20 ctx _ rfl rfl)
    (ok_trivial20 ctx _ rfl rfl)
  let Γ2 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool, tArgE]
  let P2 : Env (liftCtx (Pt := Pt) Γ2) → Prop :=
    fun ρ'' =>
      P1_ch (envTl ρ'') ∧
      (∀ gs', some (envHd ρ'') = some gs' → Hop2GsMidSendInv ℓ Pt done gs')
  let safeGuardE := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ2) (.not (e2eSafeChE 3 .v0 (.fst (.snd .v2))))
  have hsafe_ok : ctx.OK P2 (.ret safeGuardE) (fun _ _ => True) (2 ^ 29) := by
    refine ok_liftOpFree (B := 2 ^ 29) ctx
      (Γ := Γ2) (.not (e2eSafeChE 3 .v0 (.fst (.snd .v2)))) rfl
      (fun ρ'' ⟨_, hmid⟩ _ => by
        rcases ρ'' with _ | ⟨gs', _ | ⟨_, _ | ⟨arg0, _⟩⟩⟩
        have hinv := hmid gs' rfl
        have htL := hinv.2.2.2.2.2.2.1
        dsimp only [e2eSafeChE, CryptoGames.SM.healedByE, CryptoGames.SM.leN,
          e2eGsTL, e2eGsEpoch]
        rcases htl0 : gs'.2.2.2.2.2.1 with _ | tlVal
        · simp [liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, exprFitsW, Expr.eval, htl0]
        · have htl_le : (tlVal : ℕ) ≤ 2 * done + 3 := htL tlVal htl0
          have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
            lt_of_le_of_lt (Nat.add_le_add_right htl_le 3 |>.trans (by omega)) h2qFit
          simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
            exprFitsW, Expr.eval, htl0, hf3, htl_fit])
      (fun _ _ _ => trivial)
      rfl
  have hsome_ret :
      ctx.OK (fun ρ'' => P2 ρ'' ∧ True)
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2)
          (.some (.pair .v0 (.pair (.ite (e2eGsB (.fst .v2))
            (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1))))))
        (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 20) := by
    refine (ok_eval20 (P := fun ρ'' => P2 ρ'' ∧ True) ctx
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2)
        (.some (.pair .v0 (.pair (.ite (e2eGsB (.fst .v2))
          (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)))))
      rfl rfl).conseq (fun _ h => h) ?_ le_rfl
    intro ρ'' out hP2' hout v hv
    obtain ⟨⟨_, hmid⟩, _⟩ := hP2'
    rcases ρ'' with _ | ⟨gs', _ | ⟨rb, _ | ⟨arg0, _⟩⟩⟩
    rw [hout] at hv
    cases hv
    exact hmid gs' rfl
  have hnone2 :
      ctx.OK (fun ρ'' => P2 ρ'' ∧ True)
        (.ret (.none : Expr _ (liftCtx (Pt := Pt) Γ2)
          (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))))
        (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 20) :=
    (ok_none ctx).conseq (fun _ h => h)
      (fun _ _ _ hnone _ hs => by rw [hnone] at hs; cases hs)
      (by decide)
  have hsafe_ite := ok_ite_any (Bbody := 2 ^ 20) ctx safeGuardE _ _
    hsafe_ok hnone2 hsome_ret
  let hep_e := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ1) (e2eEpMgmtE 3 qepc (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
  have hnone1 :
      ctx.OK
        (fun ρ' : Env (liftCtx (Pt := Pt) Γ1) =>
          ((P (envTl ρ') ∧ True) ∧ True) ∧
          (∀ gs', (none : Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) = some gs' →
            Hop2GsMidSendInv ℓ Pt done gs'))
        (.ret (.none : Expr _ (liftCtx (Pt := Pt) Γ1)
          (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))))
        (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 29 + 2 ^ 20) :=
    (ok_none ctx).conseq (fun _ h => h)
      (fun _ _ _ hnone _ hs => by rw [hnone] at hs; cases hs)
      (by decide)
  have hcase := ok_caseOpt_any
    (t := .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))
    (Q := fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    (Bbody := 2 ^ 29 + 2 ^ 20) ctx hep_e _ _ hep hnone1 hsafe_ite
  have helse := (ok_bind
    (b := .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)))
    (Qb := fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    ctx hsam hcase).conseq (B' := 2 ^ 33 + 2 ^ 30) (fun _ h => h) (fun _ _ _ h => h) (by decide)
  exact (ok_ite_any (Bbody := 2 ^ 33 + 2 ^ 30) ctx _ _ _
    hcond_e hnone_ret helse).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)

/-- `ctx.OK` for lifted `sendPostE2EC q isChall`, advancing `Hop2GsMidSendInv done` to
`Hop2GsCoreInv (done + 1)` and bounding `|aEnc out.1| ≤ 18 * ℓ + 2 ^ 20` and `out.1.length ≤ 3 * ℓ + 2 ^ 18`. -/
theorem ok_sendPostE2EC {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hdr : DrSimFullCerts ctx)
    (isChall : Bool)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsMidSendInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)))
      (fun _ out =>
        (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (16384 * ℓ + q * 2 ^ 28 + 2 ^ 38 + 2 ^ 36 + 2 ^ 31) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  have hepFit : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144 : (2 * done + 2) + 1 ≤ 2 ^ 144 := by omega
  dsimp only [sendPostE2EC]
  have hdr_c := ok_drSendC_sendPost (epMax := 2 * done + 2) ctx hdr hepFit hep144
    (fun ρ hp => ⟨(hP ρ hp).1, (hP ρ hp).2.1⟩)
  let tArgE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      CryptoVerification.E2E.Costed.BV512))
  let tDrOutE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32)
  let Γ1 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [tDrOutE, tArgE]
  let P_post : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ' =>
      P (envTl ρ') ∧
      GhostSnapTightW ℓ Pt (2 * done + 3) (envHd ρ').1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ').2).length ≤ 18 * ℓ + 2 ^ 20 ∧
      (envHd ρ').2.length ≤ 3 * ℓ + 2 ^ 18
  let pos1E : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 posTy :=
    .pair (.fst (.snd .v1))
      (.pair (CryptoGames.SM.pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (CryptoGames.SM.pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
  have hct1_ok : ctx.OK P_post (.ret (liftExpr (Γ := Γ1) (.snd .v0)))
      (fun _ (ct' : Bytes) =>
        (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 ∧
        ct'.length ≤ 3 * ℓ + 2 ^ 18) 2 :=
    (ok_sndE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h)
      (fun ρ' _ ⟨_, _, hctA, hctL⟩ ⟨p, h1, hp_eq⟩ => by
        rcases ρ' with _ | ⟨⟨st', ct'⟩, _⟩
        dsimp [envHd] at hctA hctL
        rw [env_get_zero] at hp_eq
        subst hp_eq; subst h1; exact ⟨hctA, hctL⟩)
      (by decide)
  have hrec_ok : ctx.OK P_post
      (.ret (liftExpr (Γ := Γ1)
        (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0) pos1E
          (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall))))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (q * 2 ^ 28 + 2 ^ 30) := by
    unfold e2eRecordE
    let tTopE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
      .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod posTy (.prod CryptoVerification.E2E.Costed.PlainT
          (.prod (CryptoVerification.E2E.Costed.B 32) .bool)))))
    have htop_ok : ctx.OK P_post
        (.ret (liftExpr (Γ := Γ1)
          (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.fst .v0)
            (.pair pos1E (.pair (.fst (.snd (.snd .v1))) (.pair (.snd .v0) (.bool isChall)))))))))
        (fun _ top =>
          Hop2GsMidSendInv ℓ Pt done top.1 ∧
          GhostSnapTightW ℓ Pt (2 * done + 3) top.2.2.1 ∧
          top.2.2.2.1.1 = top.2.1 ∧
          (top.2.2.2.1.2.1 : ℕ) ≤ 2 * done + 3 ∧
          (top.2.2.2.1.2.2 : ℕ) ≤ done + 1 ∧
          (aEnc ℓ Pt (.bytes 32) top.2.2.2.2.2.1).length ≤ 18 * ℓ + 2 ^ 20)
        (2 ^ 26) := by
      refine ok_liftOpFreeC (B := 2 ^ 26) ctx _
        (by simp only [pos1E, CryptoGames.SM.pGet, e2eGsEpoch, e2eGsIdx, isOpFreeE, Expr.v0, Expr.v1]; rfl)
        (fun ρ' ⟨hp, _, _, _⟩ _ => by
          have hmid := hP (envTl ρ') hp
          rcases ρ' with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨gs1, p1, m1, rq1⟩, _⟩⟩
          dsimp [envHd, envTl] at hmid
          obtain ⟨_, _, _, _, hiA, hiB, _⟩ := hmid
          change (_ : ℕ) ≤ done at hiA hiB
          change Bool at p1
          have hidxA_fit : Fits w ((gs1.2.2.2.2.1.1 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
          have hidxB_fit : Fits w ((gs1.2.2.2.2.1.2 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
          have hf1 := hf64 1 (by decide)
          dsimp only [pos1E, e2eGsEpoch, e2eGsIdx]
          cases p1 <;>
            simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet,
              liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval,
              hf1, hidxA_fit, hidxB_fit])
        (fun ρ' ⟨hp, hst', hctA, _⟩ _ => by
          have hmid := hP (envTl ρ') hp
          rcases ρ' with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨gs1, p1, m1, rq1⟩, _⟩⟩
          dsimp [envHd, envTl] at hmid hst' hctA
          have ⟨_, _, hepA, hepB, hiA, hiB, _⟩ := hmid
          change Bool at p1
          dsimp only [pos1E, e2eGsEpoch, e2eGsIdx]
          cases p1
          · simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
              env_get_zero, env_get_succ, ↓reduceIte, Bool.false_eq_true, eq_self]
            exact ⟨hmid, hst', trivial, hepA, Nat.succ_le_succ hiA, hctA⟩
          · simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
              env_get_zero, env_get_succ, ↓reduceIte, eq_self]
            exact ⟨hmid, hst', trivial, hepB, Nat.succ_le_succ hiB, hctA⟩)
        (by
          have hb1 : bits 1 = 1 := by decide
          simp only [pos1E, CryptoGames.SM.pGet, e2eGsEpoch, e2eGsIdx, Expr.cost, Expr.v0, Expr.v1, hb1]
          omega)
    let Γ2 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := tTopE :: Γ1
    let flagsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        Γ2 (.prod .bool .bool) :=
      .pair (e2eSafeChE 3 (.fst .v0) (.fst (.snd .v0)))
        (e2eCompContainsE q (.fst .v0) (.fst (.snd (.snd (.snd .v0)))))
    let Γ3 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := .prod .bool .bool :: Γ2
    let recBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        Γ3 (e2eGsTy ℓ) :=
      let safe0 : Expr _ _ .bool := .fst .v0
      let inComp0 : Expr _ _ .bool := .snd .v0
      let top : Expr _ _ tTopE := .v1
      let s0 := Expr.fst top
      let p0 := Expr.fst (.snd top)
      let st0 := Expr.fst (.snd (.snd top))
      let pos0 := Expr.fst (.snd (.snd (.snd top)))
      let msg0 := Expr.fst (.snd (.snd (.snd (.snd top))))
      let ct0 := Expr.fst (.snd (.snd (.snd (.snd (.snd top)))))
      let ch0 := Expr.snd (.snd (.snd (.snd (.snd (.snd top)))))
      let headRec := e2eRecMk pos0 msg0 ct0 (CryptoGames.SM.orE (.not safe0) inComp0)
      let tailTrans := Expr.mapB q (e2eGsTrans s0)
        (e2eRecMk (e2eRecPos .v0) (e2eRecMsg .v0) (e2eRecCt .v0)
          (CryptoGames.SM.orE
            (.and (.not (.fst .v1))
              (CryptoGames.SM.posEq (e2eRecPos .v0) (.fst (.snd (.snd (.snd .v2))))))
            (e2eRecComp .v0)))
      let chall' := Expr.ite ch0 (.cons pos0 (e2eGsChall s0)) (e2eGsChall s0)
      let comp' := Expr.ite (CryptoGames.SM.orE safe0 inComp0)
        (e2eGsComp s0) (.cons pos0 (e2eGsComp s0))
      e2eGsMk
        (CryptoGames.SM.pSet (e2eGsSt s0) p0 st0)
        (e2eGsB s0) (e2eGsWin s0) (e2eGsEpoch s0)
        (CryptoGames.SM.pSet (e2eGsIdx s0) p0 (CryptoGames.SM.posIdx pos0))
        (e2eGsTL s0)
        (.cons headRec tailTrans)
        chall' comp'
        (e2eGsMaxAcc s0) (e2eGsLeaks s0) (e2eGsCorrs s0)
    refine ok_letE_lift (Be := 2 ^ 26) ctx
      (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.fst .v0)
        (.pair pos1E (.pair (.fst (.snd (.snd .v1))) (.pair (.snd .v0) (.bool isChall)))))))
      (.letE flagsE recBody) (by omega) htop_ok ?_
    have hflags_ok : ctx.OK
        (fun ρ₂ : Env (liftCtx (Pt := Pt) Γ2) =>
          P_post (envTl ρ₂) ∧
          Hop2GsMidSendInv ℓ Pt done (envHd ρ₂).1 ∧
          GhostSnapTightW ℓ Pt (2 * done + 3) (envHd ρ₂).2.2.1 ∧
          (envHd ρ₂).2.2.2.1.1 = (envHd ρ₂).2.1 ∧
          ((envHd ρ₂).2.2.2.1.2.1 : ℕ) ≤ 2 * done + 3 ∧
          ((envHd ρ₂).2.2.2.1.2.2 : ℕ) ≤ done + 1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ₂).2.2.2.2.2.1).length ≤ 18 * ℓ + 2 ^ 20)
        (.ret (liftExpr flagsE))
        (fun _ _ => True)
        (q * 2 ^ 27 + 2 ^ 27) := by
      refine ok_liftOpFreeC (B := q * 2 ^ 27 + 2 ^ 27) ctx flagsE rfl
        (fun ρ₂ ⟨_, hmid, _⟩ _ => by
          rcases ρ₂ with _ | ⟨⟨gs2, p2, st2, pos2, m2, ct2, ch2⟩, _⟩
          dsimp [envHd] at hmid
          have htL := hmid.2.2.2.2.2.2.1
          have hf3 := hf64 3 (by decide)
          dsimp only [flagsE, e2eSafeChE, e2eCompContainsE, CryptoGames.SM.healedByE, CryptoGames.SM.leN,
            CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
            CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, e2eGsTL, e2eGsEpoch, e2eGsComp]
          refine ⟨?_, ?_⟩
          · rcases htl0 : gs2.2.2.2.2.2.1 with _ | tlVal
            · simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0]
            · have htl_le : (tlVal : ℕ) ≤ 2 * done + 3 := htL tlVal htl0
              have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
                lt_of_le_of_lt (Nat.add_le_add_right htl_le 3 |>.trans (by omega)) h2qFit
              simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW,
                Expr.eval, htl0, hf3, htl_fit]
          · simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hqFit])
        (fun _ _ _ => trivial)
        (by
          have hs := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eSafeChE_le
            (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
            3 (.fst (.v0 : Expr _ Γ2 _)) (.fst (.snd .v0))
          have hc := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCompContainsE_le
            (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
            q (.fst (.v0 : Expr _ Γ2 _)) (.fst (.snd (.snd (.snd .v0))))
          have hb3 : bits 3 = 2 := by decide
          simp only [flagsE, Expr.cost, Expr.v0, hb3] at hs hc ⊢
          omega)
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := q * 2 ^ 27 + 2 ^ 27) ctx flagsE recBody (by omega) hflags_ok ?_
    refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (B := q * 2 ^ 27 + 2 ^ 29) ctx recBody
      (by
        simp only [recBody, isOpFreeE_e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
          CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
          CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
          CryptoGames.SM.orE,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          isOpFreeE, Expr.v0, Expr.v1, Expr.v2]
        rfl)
      (fun ρ₃ ⟨⟨_, hmid, _⟩, _⟩ _ => by
        rcases ρ₃ with _ | ⟨⟨safe0, inComp0⟩, _ | ⟨⟨gs2, p2, st2, pos2, m2, ct2, ch2⟩, _⟩⟩
        dsimp [envHd, envTl] at hmid
        change Bool at safe0 inComp0 p2 ch2
        obtain ⟨_, _, _, _, _, _, _, htrL, _, hchL, hcoL, _, _⟩ := hmid
        have htr_fit : Fits w (((gs2.2.2.2.2.2.2.1.take q).length) + 1) :=
          lt_of_le_of_lt (by have := List.length_take_le q gs2.2.2.2.2.2.2.1; omega) h2qFit
        have hch_fit : Fits w (gs2.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hchL 1 |>.trans (by omega)) h2qFit
        have hco_fit : Fits w (gs2.2.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hcoL 1 |>.trans (by omega)) h2qFit
        dsimp only [recBody]
        rw [exprFitsW_liftExpr_e2eGsMk]
        simp only [e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
          CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
          CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.orE,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          exprFitsW_liftExpr_pSet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
          exprFitsW, Expr.eval, env_get_zero, env_get_succ, List.length_map,
          hqFit, htr_fit, true_and, and_true]
        cases ch2 <;> cases safe0 <;> cases inComp0 <;> simp [hch_fit, hco_fit])
      (fun ρ₃ ⟨⟨_, hmid, hst2, hp_eq, hep2, hidx2, hct2⟩, _⟩ _ => by
        rcases ρ₃ with _ | ⟨⟨safe0, inComp0⟩, _ | ⟨⟨gs2, p2, st2, pos2, m2, ct2, ch2⟩, _⟩⟩
        dsimp [envHd, envTl] at hmid hst2 hp_eq hep2 hidx2 hct2
        change Bool at safe0 inComp0 p2 ch2
        obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hmid
        have hgA2 := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgA
        have hgB2 := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgB
        have hst2' := GhostSnapTightW.mono (by omega : 2 * done + 3 ≤ 2 * (done + 1) + 2) hst2
        dsimp only [recBody]
        rw [eval_liftExpr_e2eGsMk]
        simp only [e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
          CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
          CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.orE,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          eval_liftExpr_pSet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
          Expr.eval, env_get_zero, env_get_succ]
        refine ⟨?_, ?_,
          (hepA : (_ : ℕ) ≤ 2 * done + 3).trans (Nat.le_succ _),
          (hepB : (_ : ℕ) ≤ 2 * done + 3).trans (Nat.le_succ _),
          ?_, ?_,
          (fun m hm => (htL m hm).trans (Nat.le_succ _)),
          ?_, ?_, ?_, ?_, hlkL, hcrL.trans (Nat.le_succ _)⟩
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hidx2
          · exact (hiA : (_ : ℕ) ≤ done).trans (Nat.le_succ _)
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact (hiB : (_ : ℕ) ≤ done).trans (Nat.le_succ _)
          · exact hidx2
        · simp only [List.length_cons, List.length_map, List.length_take]
          exact Nat.succ_le_succ ((Nat.min_le_right q _).trans htrL)
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact ⟨hep2.trans (Nat.le_succ _), hct2⟩
          · obtain ⟨r0, hr0_take, rfl⟩ := List.mem_map.mp hmem
            have hr0 := htrB r0 (List.mem_of_mem_take hr0_take)
            exact ⟨hr0.1.trans (Nat.le_add_right _ 2), hr0.2⟩
        · cases ch2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          · exact hchL.trans (Nat.le_succ _)
          · exact Nat.succ_le_succ hchL
        · cases safe0 <;> cases inComp0 <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          · exact Nat.succ_le_succ hcoL
          · exact hcoL.trans (Nat.le_succ _)
          · exact hcoL.trans (Nat.le_succ _)
          · exact hcoL.trans (Nat.le_succ _))
      (by
        have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
        have hm14 : max 1 (1 + 1 + 1 + 1) = 4 := rfl
        simp only [recBody, cost_e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
          CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
          CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
          CryptoGames.SM.orE,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm14]
        omega)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hret_ok : ctx.OK P_post
      (.ret (liftExpr (Γ := Γ1)
        (.pair (.snd .v0)
          (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0) pos1E
            (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall)))))
      (fun _ out =>
        (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (q * 2 ^ 28 + 2 ^ 30 + 2 ^ 20) :=
    (ok_pairE_lift ctx _ _ hct1_ok hrec_ok).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (by omega)
  exact (ok_bind ctx hdr_c hret_ok).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `drCrArmC q` (`≤ q * 2 ^ 28 + 2 ^ 32`), preserving `Hop2GsCoreInv (done + 1)`
and bounding `out.1.1 = none` and `(BitCodec.encode g).length ≤ 2 ^ 25` on `out.1.2.2 = some g`. -/
theorem ok_drCrArmC {ℓ w done q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drCrArmC (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
            (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
            (.fst (.v0 : Expr _ [.prod (e2eGsTy ℓ) .bool] _)) (.snd .v0))))
      (fun _ out =>
        out.1.1 = none ∧
        (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (q * 2 ^ 28 + 2 ^ 33) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let tCrE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) := .prod (e2eGsTy ℓ) .bool
  let Γ1 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [tCrE, tCrE]
  dsimp only [drCrArmC, liftCompCoins, embedAtomicSmp]
  have hhead : ctx.OK P
      (.ret (liftExpr (Γ := [tCrE]) (.pair (.fst .v0) (.snd .v0))))
      (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) (2 ^ 20) :=
    (ok_eval20 ctx _ rfl rfl).conseq
      (fun _ h => h)
      (fun ρ x hp hx => by
        have hinv := hP ρ hp
        rcases ρ with _ | ⟨hd0, _⟩
        rw [hx]
        dsimp [envHd] at hinv ⊢
        simp only [liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
        exact hinv)
      le_rfl
  let P1 : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ' => P (envTl ρ') ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ').1
  let refuseRawE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 .bool :=
    CryptoGames.SM.orE (e2eGsWin (.fst .v0))
      (CryptoGames.SM.orE (.not (e2eCorrAllowedE q (.fst .v0) (.snd .v0)))
        (CryptoGames.SM.orE (e2eInWindowE (.fst .v0) (.snd .v0))
          (.not (e2eCorrOKE (.fst .v0) (.snd .v0)))))
  let refuseE := liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) refuseRawE
  have href_ok : ctx.OK P1 (.ret refuseE) (fun _ _ => True) (q * 2 ^ 28 + 2 ^ 30) := by
    refine ok_liftOpFreeC (B := q * 2 ^ 28 + 2 ^ 30) ctx refuseRawE rfl
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨gs0, p0⟩, _⟩
        change Bool at p0
        have hf0 := hf64 0 (by decide)
        have hf1 := hf64 1 (by decide)
        have hf2 := hf64 2 (by decide)
        have hf10 := hf64 10 (by decide)
        dsimp only [refuseRawE, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eGsWin, e2eGsChall,
          e2eGsTrans, e2eGsEpoch, e2eRecPos, e2eRecComp, CryptoGames.SM.sendsInE,
          CryptoGames.SM.posSender, CryptoGames.SM.otherE, CryptoGames.SM.boolEq, CryptoGames.SM.orE]
        simp only [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, env_get_zero, env_get_succ,
          true_and, and_true, hqFit]
        refine if_bool_true_left _ ⟨⟨fun _ _ => if_bool_both _ trivial trivial,
          fun _ _ => if_bool_both _ trivial trivial⟩,
          if_bool_true_left _ ⟨?_, if_bool_true_left _ ?_⟩⟩
        · cases p0 <;> simp [hf0, hf1, hf2]
        · simp [hf0, hf10])
      (fun _ _ _ => trivial)
      (by
        have hca := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCorrAllowedE_le
          (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          q (.fst (.v0 : Expr _ Γ1 _)) (.snd .v0)
        have hiw := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eInWindowE_le
          (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          (.fst (.v0 : Expr _ Γ1 _)) (.snd .v0)
        have hco := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCorrOKE_le
          (ℓ := ℓ) (O' := CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
          (.fst (.v0 : Expr _ Γ1 _)) (.snd .v0)
        simp only [refuseRawE, CryptoGames.SM.orE, e2eGsWin, Expr.cost, Expr.v0] at hca hiw hco ⊢
        omega)
  have hthen : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (liftExpr (Γ := Γ1) (.pair (smRCorrE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0))))
      (fun _ out =>
        out.1.1 = none ∧
        (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2) (2 ^ 23) :=
    (ok_eval20 ctx _ rfl rfl).conseq
      (fun _ h => h)
      (fun ρ' out ⟨⟨_, hgs⟩, _⟩ hout => by
        rcases ρ' with _ | ⟨⟨gs0, p0⟩, _⟩
        dsimp [envHd] at hgs
        rw [hout]
        dsimp only [smRCorrE, liftExpr, liftVar, Expr.v0, Expr.eval, Env.get]
        exact ⟨rfl, (fun _ h => by cases h), hop2GsCoreInv_mono (by omega) hgs⟩)
      (by decide)
  have hsm_some : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (liftExpr (Γ := Γ1)
        (smRCorrE (stT := CryptoVerification.E2E.Costed.GhostStT)
          (.some (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.snd .v0))))))
      (fun _ sm => sm.1 = none ∧ (∀ g, sm.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25))
      (2 ^ 29) := by
    refine ok_liftOpFree (B := 2 ^ 29) ctx _ rfl
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨gs0, p0⟩, _⟩
        simp [smRCorrE, e2eGsSt, exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW])
      (fun ρ' ⟨⟨_, hgs⟩, _⟩ _ => by
        rcases ρ' with _ | ⟨⟨gs0, p0⟩, _⟩
        dsimp [envHd] at hgs
        change Bool at p0
        obtain ⟨hgA, hgB, _⟩ := hgs
        dsimp only [smRCorrE, e2eGsSt]
        simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero, eq_self]
        refine ⟨trivial, fun g hg_eq => ?_⟩
        cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hg_eq <;>
          (have h' := Option.some.inj hg_eq; subst h')
        · exact hgA.1.2.2.2.2
        · exact hgB.1.2.2.2.2)
      rfl
  have hafter_ok : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (liftExpr (Γ := Γ1) (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0))))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (2 ^ 31 + 2 ^ 28) := by
    unfold e2eAfterCorrAllowedE
    let Γ2 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := tCrE :: Γ1
    let maxEpE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ2 .nat :=
      CryptoGames.SM.maxN (.fst (e2eGsEpoch (.fst .v0))) (.snd (e2eGsEpoch (.fst .v0)))
    let afterBody : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        (e2eGsTy ℓ :: Γ2) (e2eGsTy ℓ) :=
      let s2 : Expr _ _ (e2eGsTy ℓ) := .v0
      let s0' : Expr _ _ (e2eGsTy ℓ) := .fst .v1
      let p0' : Expr _ _ .bool := .snd .v1
      e2eGsMk (e2eGsSt s2) (e2eGsB s2) (e2eGsWin s2) (e2eGsEpoch s2) (e2eGsIdx s2)
        (e2eGsTL s2) (e2eGsTrans s2) (e2eGsChall s2) (e2eGsComp s2) (e2eGsMaxAcc s2)
        (e2eGsLeaks s2)
        (.cons (.pair p0' (CryptoGames.SM.pGet (e2eGsEpoch s0') p0')) (e2eGsCorrs s2))
    have hpair0 : ctx.OK (fun ρ' => P1 ρ' ∧ True)
        (.ret (liftExpr (Γ := Γ1) (.pair (.fst .v0) (.snd .v0))))
        (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) (2 ^ 20) :=
      (ok_eval20 ctx _ rfl rfl).conseq
        (fun _ h => h)
        (fun ρ' x ⟨⟨_, hgs⟩, _⟩ hx => by
          rcases ρ' with _ | ⟨⟨gs0, p0⟩, _⟩
          dsimp [envHd] at hgs; rw [hx]
          dsimp only [liftExpr, liftVar, Expr.v0, Expr.eval, Env.get]; exact hgs)
        le_rfl
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := 2 ^ 20) ctx (.pair (.fst .v0) (.snd .v0))
      (.letE (e2eLeakE (.fst .v0) maxEpE) afterBody) (by decide) hpair0 ?_
    have hs0_ok : ctx.OK
        (fun ρ₂ : Env (liftCtx (Pt := Pt) Γ2) =>
          (P1 (envTl ρ₂) ∧ True) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ₂).1)
        (.ret (liftExpr (Γ := Γ2) (.fst .v0)))
        (fun ρ₂ gs =>
          gs = (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2) (.fst .v0)).eval ρ₂ ∧
          Hop2GsCoreInv ℓ Pt done gs) 2 :=
      (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h)
        (fun ρ₂ _ ⟨_, hgs⟩ ⟨p, h1, hp_eq⟩ => by
          rcases ρ₂ with _ | ⟨⟨gs0, p0⟩, _⟩
          dsimp [envHd] at hgs; rw [env_get_zero] at hp_eq; subst hp_eq; subst h1
          exact ⟨rfl, hgs⟩)
        (by decide)
    have hmax_ok : ctx.OK
        (fun ρ₂ : Env (liftCtx (Pt := Pt) Γ2) =>
          (P1 (envTl ρ₂) ∧ True) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ₂).1)
        (.ret (liftExpr maxEpE))
        (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) (2 ^ 29) := by
      refine ok_liftOpFree (B := 2 ^ 29) ctx maxEpE rfl
        (fun ρ₂ _ _ => by
          rcases ρ₂ with _ | ⟨⟨gs0, p0⟩, _⟩
          simp [maxEpE, CryptoGames.SM.maxN, CryptoGames.SM.leN, e2eGsEpoch,
            liftExpr, liftVar, Expr.v0, exprFitsW])
        (fun ρ₂ ⟨_, hgs⟩ _ => by
          rcases ρ₂ with _ | ⟨⟨gs0, p0⟩, _⟩
          dsimp [envHd] at hgs
          obtain ⟨_, _, hepA, hepB, _⟩ := hgs
          simp only [maxEpE, CryptoGames.SM.maxN, CryptoGames.SM.leN, e2eGsEpoch,
            liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
          have hite : ∀ (b : Bool),
              (if b = true then gs0.2.2.2.1.2 else gs0.2.2.2.1.1) ≤ 2 * done + 3 := by
            rintro (_ | _)
            · exact (hepA : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_succ _)
            · exact (hepB : (_ : ℕ) ≤ 2 * done + 2).trans (Nat.le_succ _)
          exact hite _)
        rfl
    have hleak_ok := ok_e2eLeakE_send ctx hd h2qFit (.fst .v0) maxEpE hs0_ok hmax_ok
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := 2 + 2 ^ 29 + 2 ^ 30) ctx (e2eLeakE (.fst .v0) maxEpE)
      afterBody (by decide) hleak_ok ?_
    refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (B := 2 ^ 29) ctx afterBody
      (by
        simp only [afterBody, isOpFreeE_e2eGsMk, CryptoGames.SM.pGet,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          isOpFreeE, Expr.v0, Expr.v1]
        rfl)
      (fun ρ₃ ⟨_, hmid, _⟩ _ => by
        rcases ρ₃ with _ | ⟨s2, _ | ⟨⟨gs0, p0⟩, _⟩⟩
        dsimp [envHd] at hmid
        have hcrL := hmid.2.2.2.2.2.2.2.2.2.2.2.2
        have hcr_fit : Fits w (s2.2.2.2.2.2.2.2.2.2.2.2.length + 1) :=
          lt_of_le_of_lt (by omega) h2qFit
        dsimp only [afterBody]
        rw [exprFitsW_liftExpr_e2eGsMk]
        simp [e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
          e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval,
          hcr_fit])
      (fun ρ₃ ⟨_, hmid, _⟩ _ => by
        rcases ρ₃ with _ | ⟨s2, _ | ⟨⟨gs0, p0⟩, _⟩⟩
        dsimp [envHd] at hmid
        obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hmid
        dsimp only [afterBody]
        rw [eval_liftExpr_e2eGsMk]
        simp only [e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
          e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
          env_get_zero, env_get_succ]
        exact ⟨GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgA,
          GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgB,
          (hepA : (_ : ℕ) ≤ 2 * done + 3).trans (Nat.le_succ _),
          (hepB : (_ : ℕ) ≤ 2 * done + 3).trans (Nat.le_succ _),
          (hiA : (_ : ℕ) ≤ done).trans (Nat.le_succ _),
          (hiB : (_ : ℕ) ≤ done).trans (Nat.le_succ _),
          (fun m hm => (htL m hm).trans (Nat.le_succ _)),
          htrL.trans (Nat.le_succ _),
          (fun r hr => ⟨(htrB r hr).1.trans (Nat.le_add_right _ 2), (htrB r hr).2⟩),
          hchL.trans (Nat.le_succ _),
          hcoL.trans (Nat.le_succ _),
          hlkL,
          Nat.succ_le_succ hcrL⟩)
      (by
        simp only [afterBody, cost_e2eGsMk, CryptoGames.SM.pGet,
          e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
          e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
          Expr.cost, Expr.v0, Expr.v1]
        omega)).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
  have helse : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (liftExpr (Γ := Γ1)
        (.pair (smRCorrE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
          (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0)))))
      (fun _ out =>
        out.1.1 = none ∧
        (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2) (2 ^ 31 + 2 ^ 30) :=
    (ok_pairE_lift ctx _ _ hsm_some hafter_ok).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (by decide)
  exact (ok_bind ctx hhead
    (ok_ite_any (Bbody := 2 ^ 31 + 2 ^ 30) ctx refuseE _ _
      href_ok (hthen.conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)) helse)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end StepSmBookkeeping

end Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK
