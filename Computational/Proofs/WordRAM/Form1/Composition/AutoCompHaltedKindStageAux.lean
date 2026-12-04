/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eSamIfNec512C`, `e2eStepACoinSamplers` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSim
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eSafeChE`, `e2eRecordE`, `e2eGsB` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`drTrSendStageC`, `drSendStageCallC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
-- proof-setup: allow-public-import (`liftCtx`, `liftVar` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`KCOK.ret` result in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`gsShpK`, `KEOK`, `KCOK`, `liftE2EExpr` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
-- proof-setup: allow-public-import (`KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Consolidated Send/Tr/Ch Stage Guard & Leaf Certificates (`AutoCompHaltedKindStageAux`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux

open Computational.Proofs.E2E.Dsl.DrSessionSim (e2eSamIfNec512C e2eStepACoinSamplers)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE
  e2eSafeChE e2eSendOKE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  drTrSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy e2eSendStageOutTy e2eTrInTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renExpr wk1Comp)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get_succ AEnv.get_zero EnvSat
  OpHooks Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (kindOK_ret_unpack)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (KEOK.pure_aExpr_cost_dep
  sat_shpOf shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.conseq KCOK.ret KCOK.sample_bv512 KEOK.conseq KEOK.renExpr isPure_liftE2E
  liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK (keok_orE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (keok_liftPure_aExpr_dyn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (liftE2EExpr_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK lowerKindE
  lowerKindE_pure pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK isPureE2EOp_of_qFree kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessPureHooks sessPureHooks_sound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.CryptoGames.SM (boolEq healedByE leN maxAccGet maxAccSet maxN orE otherE pGet pSet
  posEpoch posEq posIdx posSender)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (BV512 Comp Env Expr Sig Ty Var atomicE2EOps atomicPureOps atomicSig
  e2eKeyIndTargetIface)
open _root_.SignalPqxdh (Setup keyIndSpec)

section S_SendStageGuardLeaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "EO" =>
  Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-! ## The refusal guard -/

/-- Context of a send stage: `(gs, (party, X))` on top of a tail `Γ'`. -/
abbrev sendInCtx (ℓ : ℕ) (X : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))
    (Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))) :
    List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  .prod (e2eGsTy ℓ) (.prod .bool X) :: Γ'

/-- Pre of the guard: the game state of slot 0 has shape `gsShpK k`, the rest of slot 0 satisfies
`εR`, and the tail satisfies `εT`. -/
@[expose] def SendGuardPre {X : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (k : ℕ)
    (εR : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) →
      Shp (liftTy (Pt := Pt) (.prod .bool X)))
    (εT : Env (liftCtx (Pt := Pt) Γ') → AEnv (liftCtx (Pt := Pt) Γ'))
    (ρ : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ'))) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ Sat (aEnc ℓ Pt) _ (εR ρ) (envHd ρ).2 ∧
    EnvSat (aEnc ℓ Pt) (εT (envTl ρ)) (envTl ρ)

/-- **Refusal-guard leaf.** The lifted send guard
`orE (not (e2eSendOKE gs p)) (e2eGsWin gs)` (with `gs = .fst .v0`, `p = .fst (.snd .v0)`) is `KEOK`
at budget `0` under `SendGuardPre k εR εT`, given `Fits w (k + 2 ^ 33)`. -/
theorem sendGuard_keok {X : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ' : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (k L : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) →
      Shp (liftTy (Pt := Pt) (.prod .bool X)))
    (εT : Env (liftCtx (Pt := Pt) Γ') → AEnv (liftCtx (Pt := Pt) Γ'))
    {P : Env (liftCtx (Pt := Pt) (sendInCtx ℓ X Γ')) → Prop}
    (hP : ∀ ρ, P ρ → SendGuardPre k εR εT ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (CryptoGames.SM.orE
        (.not (e2eSendOKE (.fst (.v0 : EO (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0))))
        (e2eGsWin (.fst (.v0 : EO (sendInCtx ℓ X Γ') _)))))
      (fun _ _ => True) 0 := by
  refine keok_orE (Pt := Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Ba := 0) (Bb := 0)
    _ _ ?nok (KEOK.struct _ rfl fun _ _ => trivial)
  refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_
    fun _ _ _ _ => trivial
  refine keok_liftPure_aExpr_dyn (Q := fun _ _ => True) (B := 0) L 0 3839 0
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
    (fun ρ => .cons (gsShpK ℓ Pt k, εR ρ) (εT (envTl ρ)))
    (e2eSendOKE (.fst (.v0 : EO (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0)))
    ?hp ?env ?ok ?dyn (fun _ _ _ _ => trivial)
  case hp =>
    simp only [ExprOps, e2eSendOKE,
      Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, and_self]
  case env =>
    intro ρ hp _
    match ρ, hP ρ hp with
    | .cons _ _, ⟨hg, hR, hT⟩ => exact ⟨⟨hg, hR⟩, hT⟩
  case ok =>
    intro ρ _ _
    dsimp only [e2eSendOKE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch,
      Expr.v0]
    dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
    dsimp only [aExpr, AEnv.get, gsShpK,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy]
    try simp only [AEnv.get_zero]
    simp only [Fits] at hF33 ⊢
    and_intros <;> first | trivial | omega
  case dyn =>
    intro ρ _ _
    dsimp only [e2eSendOKE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch,
      Expr.v0]
    dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
    simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Nat.add_zero, le_refl]

/-! ## `e2eSamIfNec512C` -/

/-- Denotation of the lifted `(coins, bad)` pair. -/
abbrev CoinsBadD (ℓ : ℕ) (Pt : Type) : Type :=
  (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.BV512 .bool :
    Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))).denote

omit [DecidableEq Pt] [Zero Pt] in
/-- Every 512-bit vector has the sampler shape `(2, 512)`. -/
theorem sat_bv512 (y : BitVec 512) : Sat (aEnc ℓ Pt) BV512 (2, 512) y :=
  ⟨le_rfl, by change (BitCodec.encode y).length ≤ 512; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] in
/-- **`samIfNec` leaf.** The lifted `e2eSamIfNec512C` on any scrutinee `optR` (`KEOK` at `Be`)
costs `Be + 6`; the coins component of the output has shape `(2, 512)`. -/
theorem samIfNec512_kcok {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (optR : EO Γ (.opt CryptoVerification.E2E.Costed.BV512))
    {Qe : Env (liftCtx (Pt := Pt) Γ) →
      Option (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.BV512).denote → Prop} {Be : ℕ}
    (hopt : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) optR) Qe Be) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (emptyTargetE2EIface ℓ)) optR))
      (fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1) (Be + 6) := by
  dsimp only [e2eSamIfNec512C, liftE2ECoinComp]
  refine KCOK.caseOpt (Qe := Qe) (Q := fun _ (y : CoinsBadD ℓ Pt) =>
      Sat (aEnc ℓ Pt) BV512 (2, 512) y.1) hopt ?none ?some
  case none =>
    exact KCOK.conseq
      (KCOK.bind (Bc := 6) (Bk := 0) (Qa := fun _ _ => True)
        (Qb := fun _ (y : CoinsBadD ℓ Pt) => Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
        (KCOK.conseq (KCOK.sample_bv512 hWin) (fun _ _ _ => trivial)
          (fun _ _ _ _ _ => trivial) le_rfl)
        (KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512 _)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  case some =>
    exact KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512 _)

end S_SendStageGuardLeaves

section S_TrStageKCOK

/-! ## `KEOK.some` -/

section Some

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Compositional `some` rule for `KEOK` (both `qFree` cases). -/
theorem KEOK.some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → Option a.denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (some x)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.some ea) Q Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.some ea) hq
    have hpa : ExprOps IsPureE2EOp ea := hp
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.some ea) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).1)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        rw [HaltedKindSimBase.pureifyExpr_eval (.some ea) hp ρ]
        exact hQ ρ _ hPρ hqa)
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [HaltedKindKSuppExpr.lowerKindE_some_nq S ℓ MP w (hwPos hWin) ea hqf]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0)
      (fun _ _ _ => by dsimp only [exprFitsW])
      (fun ρ' hρ' _ => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact hQ ρ x hρ'.1 hρ'.2)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end Some

/-! ## The transmit stage -/

section Stage

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Frames of the transmit stage (pre-lift). -/
abbrev trC0 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [e2eTrInTy ℓ]
abbrev trC1 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  e2eCoinsBadT ℓ :: trC0 ℓ
abbrev trC2 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := e2eGsTy ℓ :: trC1 ℓ
abbrev trC3 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  e2eSendCallInTy ℓ :: trC2 ℓ
abbrev trC4 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32) :: trC3 ℓ

local notation "EO" =>
  Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- The epoch-management scrutinee of the transmit stage. -/
@[expose] def trEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

/-- The send-call argument of the transmit stage. -/
@[expose] def trArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trC2 ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1)))

/-- The record update of the transmit stage. -/
@[expose] def trRecE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q Δ : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trC4 ℓ) (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
    (.pair (.fst (.snd .v4)) (.pair (CryptoGames.SM.pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (CryptoGames.SM.pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.fst (.snd (.snd .v4))) (.snd .v0) (.bool false)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- `drTrSendStageC` in terms of the named pieces. -/
theorem drTrSendStageC_eq (q Δ qep : ℕ) :
    drTrSendStageC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep =
      .ite (CryptoGames.SM.orE (.not (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSendOKE
          (.fst .v0) (.fst (.snd .v0))))
          (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin (.fst .v0)))
        (.ret .none)
        (.bind (Computational.Proofs.E2E.Dsl.DrSessionSim.e2eSamIfNec512C
            (Computational.Proofs.E2E.Dsl.DrSessionSim.e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K
              MP.sp.decT MP.sp.encT
              (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ))
            (.snd (.snd (.snd .v0))))
          (.caseOpt (trEpE ℓ MP Δ qep) (.ret .none)
            (.bind (.ret (trArgE ℓ MP))
              (.bind (wk1Comp (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
                (.ret (.some (.pair (.fst .v3) (.pair (.snd .v0) (trRecE ℓ MP q Δ)))))))))
  := rfl

/-- Pre after the coin draw: the stage pre on the tail, `(2, 512)` coins on top. -/
@[expose] def TrP1 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ).1

/-- Pre of the send call: `TrP1`, the epoch-management post on `some s1`, and the call argument
equals `trArgE`. -/
@[expose] def TrP3 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC3 ℓ))) : Prop :=
  (TrP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
    envHd ρ = (liftE2EExpr (Pt := Pt) (trArgE ℓ MP)).eval (envTl ρ)

/-- Pre of the record update: `TrP3` and the call post. -/
@[expose] def TrP4 (Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop)
    (QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop)
    (QC : Env (liftCtx (Pt := Pt) (trC3 ℓ)) →
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ))
        (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32))).denote → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ))) : Prop :=
  TrP3 (MP := MP) Rs QEp (envTl ρ) ∧ QC (envTl ρ) (envHd ρ)

/-- **Transmit send-stage `KCOK`.** -/
theorem trStage_kcok (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (TrP1 Rs)
      (liftE2EExpr (Pt := Pt) (trEpE ℓ MP Δ qep)) QEp Bep)
    {QC : Env (liftCtx (Pt := Pt) (trC3 ℓ)) →
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ))
        (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32))).denote → Prop} {Bc : ℕ}
    (hCall : KCOK S ℓ w cap MP hWin qc Q_dom (TrP3 (MP := MP) Rs QEp)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (wk1Comp (Γ := trC2 ℓ)
          (drSendStageCallC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      QC Bc)
    {QR : Env (liftCtx (Pt := Pt) (trC4 ℓ)) → (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop}
    {Br : ℕ}
    (hRec : KEOK S ℓ w cap MP hWin qc Q_dom (TrP4 (MP := MP) Rs QEp QC)
      (liftE2EExpr (Pt := Pt) (trRecE ℓ MP q Δ)) QR Br)
    {Qs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ)).denote → Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, TrP4 (MP := MP) Rs QEp QC ρ → QR ρ g →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + Bep + Bc + Br) := by
  rw [drTrSendStageC_eq]
  simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := Qs)
      (sendGuard_keok k L hPt hF33 εR εT hG)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h => hNone ρ h.1))
      (KCOK.bind (Qa := fun _ (y : CoinsBadD ℓ Pt) =>
          Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
        (samIfNec512_kcok (Qe := fun _ _ => True) (Be := 0) _
          (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Qe := QEp) (Q := fun ρ y => Qs (envTl ρ) y)
          (KEOK.conseq hEp (fun ρ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
          (KCOK.ret (KEOK.struct _ rfl fun ρ h => hNone _ h.1.1.1))
          (KCOK.bind (Bc := 0)
            (Qa := fun ρ x => x = (liftE2EExpr (Pt := Pt) (trArgE ℓ MP)).eval ρ)
            (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => rfl))
            (KCOK.bind (Qa := QC)
              (KCOK.conseq hCall
                (fun _ h _ => ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩)
                (fun _ _ _ _ h => h) le_rfl)
              (KCOK.ret (B := 0 + (0 + Br)) (?fin)))))))
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?hB
  case fin =>
    dsimp only [liftE2EExpr]
    refine KEOK.some
      (Qa := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ)))
          (x : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.BV512
            (.prod (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32) (e2eGsTy ℓ)))).denote) =>
        (envHd (envTl (envTl (envTl ρ)))).1 = x.1 ∧ (envHd ρ).2 = x.2.1 ∧ QR ρ x.2.2)
      (KEOK.pair
        (Qa := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ)))
          (c : (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.BV512).denote) =>
            (envHd (envTl (envTl (envTl ρ)))).1 = c)
        (Qb := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ)))
          (y : (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)
            (e2eGsTy ℓ))).denote) => (envHd ρ).2 = y.1 ∧ QR ρ y.2)
        ?sa
        (KEOK.pair
          (Qa := fun (ρ : Env (liftCtx (Pt := Pt) (trC4 ℓ)))
            (t : (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32)).denote) =>
              (envHd ρ).2 = t)
          (Qb := QR) ?sb ?rec))
      ?finQ
    case sa =>
      exact KEOK.struct (B := 0) _ rfl fun ρ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        rfl
    case sb =>
      exact KEOK.struct (B := 0) _ rfl fun ρ _ => by
        rcases ρ with _ | ⟨_, _⟩
        rfl
    case rec =>
      exact KEOK.conseq hRec (fun _ h _ => ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)
        (fun _ _ _ _ h => h) le_rfl
    case finQ =>
      intro ρ x h hx
      obtain ⟨h1, h2, hg⟩ := hx
      obtain ⟨c, t, g⟩ := x
      try dsimp only at h1 h2 hg ⊢
      subst h1 h2
      exact hSome ρ g ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩ hg
  case hB => omega

end Stage

end S_TrStageKCOK

section S_TrStageLeaves

/-! ## §1. Frames -/

/-- Send-call output `(st', ct')`. -/
abbrev trSendOutT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32)

/-- The 5-slot frame of the record update (`= trC4`). -/
abbrev trRecCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [trSendOutT ℓ, e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eTrInTy ℓ]

/-- Minimal 4-slot frame (drops the unread send-call input). -/
abbrev trRecMinCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [trSendOutT ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eTrInTy ℓ]

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-! ## §2. Lifted op-free pure helper -/

private theorem keok_liftPure_zero_post (H : OpHooks (atomicPureOps ℓ Pt))
    (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ t)
    (hp : ExprOps IsInlE2EOp e)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps
      (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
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

/-! ## §3. `trRec_keok` -/

private def trRecRen : ∀ {u}, Var (trRecMinCtx ℓ) u → Var (trRecCtx ℓ) u := fun v => by
  cases v with
  | zero => exact .zero
  | succ v => cases v with
    | zero => exact .succ (.succ .zero)
    | succ v => cases v with
      | zero => exact .succ (.succ (.succ .zero))
      | succ v => cases v with
        | zero => exact .succ (.succ (.succ (.succ .zero)))
        | succ v => exact nomatch v

private def trRecLRen :
    ∀ {u}, Var (liftCtx (Pt := Pt) (trRecMinCtx ℓ)) u → Var (liftCtx (Pt := Pt) (trRecCtx ℓ)) u :=
  fun v => by
  cases v with
  | zero => exact .zero
  | succ v => cases v with
    | zero => exact .succ (.succ .zero)
    | succ v => cases v with
      | zero => exact .succ (.succ (.succ .zero))
      | succ v => cases v with
        | zero => exact .succ (.succ (.succ (.succ .zero)))
        | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem trRecLRen_liftVar {u} (v : Var (trRecMinCtx ℓ) u) :
    trRecLRen (Pt := Pt) (liftVar v) = liftVar (trRecRen v) := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => exact nomatch v

/-- Abstract environment of the minimal record frame. -/
private def trRecMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (trRecMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (trRecMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt (k + 1))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ)))).2) .nil)))

/-- The record update on the minimal frame. -/
private abbrev trRecMinE (q Δ : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (trRecMinCtx ℓ) (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v1 (.fst (.snd .v3)) (.fst .v0)
    (.pair (.fst (.snd .v3)) (.pair (pGet (e2eGsEpoch .v1) (.fst (.snd .v3)))
      (.add (pGet (e2eGsIdx .v1) (.fst (.snd .v3))) (.nat 1))))
    (.fst (.snd (.snd .v3))) (.snd .v0) (.bool false)

private theorem trRec_min_keok (k q Δ : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (q + Δ + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (trRecMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
            (envHd (envTl (envTl (envTl ρ)))).1)
      (liftE2EExpr (Pt := Pt) (trRecMinE (MP := MP) q Δ))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (trRecMinEps k) _ ?hp ?henv ?hok ?hcw (fun _ _ => True.intro)
  case hp =>
    simp only [ExprOps, orE, posSender, posEpoch, boolEq, healedByE, leN, pGet, pSet, posEq,
      posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, orE, posSender, posEpoch, boolEq, healedByE, leN,
      pGet, pSet, posEq, posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos,
      e2eRecMsg, e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
  case henv =>
    intro ρ hp _
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))), ⟨h1, h3⟩ =>
      exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, h1, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
        ⟨h3, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩
  case hok =>
    intro ρ _ _
    dsimp only [trRecMinE, orE, boolEq, healedByE, leN, pGet, pSet, posEq, posIdx,
      e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
      AEnv.get_succ, trRecMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
    and_intros
    all_goals first | exact True.intro | skip
    all_goals first
      | (simp only [Fits] at hF ⊢; omega)
      | (simp only [Shp.max, Fits] at hF ⊢; omega)

/-- **Transmit record leaf (`B = 0`)**: the `hRec` premise of `trStage_kcok` on the 5-slot
`[(st', ct'), sendCallIn, s1, coins, trIn]` frame (`= trC4`), for any pre giving `s1 : gsShpK (k+1)`
and the input game state `: gsShpK k`. -/
theorem trRec_keok (k q Δ : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (trRecCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl (envTl ρ))) ∧
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          (envHd (envTl (envTl (envTl (envTl ρ))))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (trRecE ℓ MP q Δ))
      (fun _ _ => True) 0 := by
  have hren :
      trRecE ℓ MP q Δ =
      renExpr trRecRen (trRecMinE (MP := MP) q Δ) :=
    rfl
  rw [hren, liftE2EExpr_renExpr _ trRecRen trRecLRen trRecLRen_liftVar]
  refine KEOK.renExpr trRecLRen (trRec_min_keok k q Δ hPt hF) fun ρ' hp' hρ' => ?_
  have h := hP ρ' hp'
  match ρ', h, hρ' with
  | .cons x0 (.cons _ (.cons x2 (.cons x3 (.cons x4 .nil)))), ⟨h2, h4⟩, hρ' =>
    refine ⟨.cons x0 (.cons x2 (.cons x3 (.cons x4 .nil))), ⟨h2, h4⟩,
      ⟨hρ'.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, trivial⟩, ?_, fun _ hy => hy⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => exact nomatch v

/-- **Transmit stage with the record discharged.** `trStage_kcok` with `hRec := trRec_keok`
(post `True`): only the epoch-management leaf `hEp` (whose post must give `s1 : gsShpK (k+1)`),
the send call `hCall`, and the stage-post obligations remain. -/
theorem trStage_kcok_of_rec (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (trC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (TrP1 Rs)
      (liftE2EExpr (Pt := Pt) (trEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s1, QEp ρ (some s1) →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1)
    {QC : Env (liftCtx (Pt := Pt) (trC3 ℓ)) →
      (liftTy (Pt := Pt) (trSendOutT ℓ)).denote → Prop} {Bc : ℕ}
    (hCall : KCOK S ℓ w cap MP hWin qc Q_dom (TrP3 (MP := MP) Rs QEp)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp
          (Γ := trC2 ℓ)
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC (ℓ := ℓ)
            (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      QC Bc)
    {Qs : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ)).denote →
        Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, TrP4 (MP := MP) Rs QEp QC ρ →
      Qs (envTl (envTl (envTl (envTl ρ))))
        (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) rfl
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
          MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      Qs (6 + Bep + Bc + 0) :=
  trStage_kcok k L q Δ qep hPt hF33 εR εT hG hEp hCall
    (trRec_keok k q Δ hPt hF fun _ h => ⟨hQEp _ _ h.1.1.2, (hG _ h.1.1.1.1).1⟩)
    hNone (fun ρ g h _ => hSome ρ g h)

end Leaves

end S_TrStageLeaves

section S_ChStageLeaves

/-! ## §1. Frames -/

/-- The 3-slot `e2eSig ℓ` frame of the safe-chall guard (`s1`, coins, chall input). -/
abbrev chGuardCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]

/-- Send-call output `(st', ct')`. -/
abbrev chSendOutT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32)

/-- The 5-slot `e2eSig ℓ` frame of the final return. -/
abbrev chRetCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [chSendOutT ℓ, e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]

/-- Minimal 4-slot frame of the final return (drops the unread send-call input). -/
abbrev chRetMinCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [chSendOutT ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-! ## §3. `chSafeGuard_keok` -/

/-- Abstract environment of the guard frame. -/
private def chGuardEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (chGuardCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (chGuardCtx ℓ)) :=
  .cons (gsShpK ℓ Pt (k + 1))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)))
      (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))).2) .nil))

/-- **Safe-chall guard leaf (`B = 0`)**: `.not (e2eSafeChE Δ .v0 (.fst (.snd .v2)))` on the
3-slot `[s1, coins, chIn]` frame. -/
theorem chSafeGuard_keok (k Δ : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (Δ + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (chGuardCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd ρ) ∧
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.not (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT) (Γ := chGuardCtx ℓ)
          (e2eSafeChE Δ .v0 (.fst (.snd .v2)))))
      (fun _ _ => True) 0 := by
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (chGuardEps k) _ ?hp ?henv ?hok ?hcw (fun _ _ => True.intro)
  case hp =>
    simp only [ExprOps, healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch,
      Expr.v0, Expr.v1, Expr.v2, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, healedByE, leN, pGet, e2eSafeChE, e2eGsTL,
      e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2, and_self]
  case henv =>
    intro ρ hp _
    have h := hP ρ hp
    match ρ, h with
    | .cons _ (.cons _ (.cons _ .nil)), ⟨h0, h2⟩ =>
      exact ⟨h0, sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨h2, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩
  case hok =>
    intro ρ _ _
    dsimp only [healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch,
      Expr.v0, Expr.v1, Expr.v2, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
      AEnv.get_succ, chGuardEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
    and_intros
    all_goals first | exact True.intro | skip
    all_goals simp only [Fits] at hF ⊢
    all_goals omega

/-! ## §4. `chFinalRet_keok` -/

private def chRetRen : ∀ {u}, Var (chRetMinCtx ℓ) u → Var (chRetCtx ℓ) u := fun v => by
  cases v with
  | zero => exact .zero
  | succ v => cases v with
    | zero => exact .succ (.succ .zero)
    | succ v => cases v with
      | zero => exact .succ (.succ (.succ .zero))
      | succ v => cases v with
        | zero => exact .succ (.succ (.succ (.succ .zero)))
        | succ v => exact nomatch v

private def chRetLRen :
    ∀ {u}, Var (liftCtx (Pt := Pt) (chRetMinCtx ℓ)) u → Var (liftCtx (Pt := Pt) (chRetCtx ℓ)) u :=
  fun v => by
  cases v with
  | zero => exact .zero
  | succ v => cases v with
    | zero => exact .succ (.succ .zero)
    | succ v => cases v with
      | zero => exact .succ (.succ (.succ .zero))
      | succ v => cases v with
        | zero => exact .succ (.succ (.succ (.succ .zero)))
        | succ v => exact nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem chRetLRen_liftVar {u} (v : Var (chRetMinCtx ℓ) u) :
    chRetLRen (Pt := Pt) (liftVar v) = liftVar (chRetRen v) := by
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => exact nomatch v

/-- Abstract environment of the minimal return frame. -/
private def chRetMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (chRetMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (chRetMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt (k + 1))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ)))).2) .nil)))

/-- The final return expression on the minimal frame. -/
private abbrev chRetMinE (q Δ : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (chRetMinCtx ℓ)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ) :=
  .some (.pair (.fst .v2) (.pair (.snd .v0)
    (e2eRecordE q Δ .v1 (.fst (.snd .v3)) (.fst .v0)
      (.pair (.fst (.snd .v3)) (.pair (pGet (e2eGsEpoch .v1) (.fst (.snd .v3)))
        (.add (pGet (e2eGsIdx .v1) (.fst (.snd .v3))) (.nat 1))))
      (.ite (e2eGsB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3))))
      (.snd .v0) (.bool true))))

private theorem chFinalRet_min_keok (k q Δ Lbit : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (q + Δ + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (chRetMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl ρ)) ∧
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
            (envHd (envTl (envTl (envTl ρ)))).1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ Lbit)
      (liftE2EExpr (Pt := Pt) (chRetMinE (MP := MP) q Δ))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Lbit) 0 := by
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (chRetMinEps k) _ ?hp ?henv ?hok ?hcw ?hpost
  case hp =>
    simp only [ExprOps, orE, posSender, posEpoch, boolEq, healedByE, leN, pGet, pSet, posEq,
      posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
  case hcw =>
    simp only [ExprOps, liftPureAtomicExpr, orE, posSender, posEpoch, boolEq, healedByE, leN,
      pGet, pSet, posEq, posIdx, e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos,
      e2eRecMsg, e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
  case henv =>
    intro ρ hp _
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))), ⟨h1, h3, _⟩ =>
      exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, h1, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
        ⟨h3, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩
  case hok =>
    intro ρ _ _
    dsimp only [chRetMinE, orE, boolEq, healedByE, leN, pGet, pSet, posEq, posIdx,
      e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
      e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
      AEnv.get_succ, chRetMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
    and_intros
    all_goals first | exact True.intro | skip
    all_goals first
      | (simp only [Fits] at hF ⊢; omega)
      | (simp only [Shp.max, Fits] at hF ⊢; omega)
  case hpost =>
    intro ρ hp v hv
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ .nil))), ⟨_, _, hct⟩ =>
      dsimp only [chRetMinE, liftE2EExpr, Expr.eval] at hv
      cases hv
      exact hct

/-- **Final-return leaf (`B = 0`)** of `drChSendStageC` on the 5-slot
`[(st', ct'), sendCallIn, s1, coins, chIn]` frame. -/
theorem chFinalRet_keok (k q Δ Lbit : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (chRetCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl (envTl ρ))) ∧
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ Lbit) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.some (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT) (Γ := chRetCtx ℓ)
          (.pair (.fst .v3) (.pair (.snd .v0)
            (e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
              (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
                (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
              (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4))))
                (.fst (.snd (.snd .v4))))
              (.snd .v0) (.bool true))))))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Lbit) 0 := by
  have hren :
      Expr.some (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT) (Γ := chRetCtx ℓ)
        (.pair (.fst .v3) (.pair (.snd .v0)
          (e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
            (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
              (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
            (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4))))
              (.fst (.snd (.snd .v4))))
            (.snd .v0) (.bool true)))) =
      renExpr chRetRen (chRetMinE (MP := MP) q Δ) :=
    rfl
  rw [hren, liftE2EExpr_renExpr _ chRetRen chRetLRen chRetLRen_liftVar]
  refine KEOK.renExpr chRetLRen (chFinalRet_min_keok k q Δ Lbit hPt hF) fun ρ' hp' hρ' => ?_
  have h := hP ρ' hp'
  match ρ', h, hρ' with
  | .cons x0 (.cons _ (.cons x2 (.cons x3 (.cons x4 .nil)))), ⟨h2, h4, hct⟩, hρ' =>
    refine ⟨.cons x0 (.cons x2 (.cons x3 (.cons x4 .nil))), ⟨h2, h4, hct⟩,
      ⟨hρ'.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, trivial⟩, ?_, fun _ hy => hy⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => exact nomatch v

/-- **Final-return `KCOK` leaf (`B = 0`)**: `KCOK.ret chFinalRet_keok`. -/
theorem chFinalRet_kcok (k q Δ Lbit : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (chRetCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl (envTl ρ))) ∧
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ Lbit) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (.ret (liftE2EExpr (Pt := Pt)
        (Expr.some (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K
            MP.sp.decT MP.sp.encT) (Γ := chRetCtx ℓ)
          (.pair (.fst .v3) (.pair (.snd .v0)
            (e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
              (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
                (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
              (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4))))
                (.fst (.snd (.snd .v4))))
              (.snd .v0) (.bool true)))))))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Lbit) 0 :=
  KCOK.ret (chFinalRet_keok k q Δ Lbit hPt hF hP)

end Leaves

end S_ChStageLeaves

section S_ChStageKCOK

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- Frames of the challenge stage (pre-lift). -/
abbrev chC0 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) := [e2eChInTy ℓ]
abbrev chC1 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  e2eCoinsBadT ℓ :: chC0 ℓ
abbrev chC3 (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  e2eSendCallInTy ℓ :: chGuardCtx ℓ

/-- The epoch-management scrutinee of the challenge stage. -/
@[expose] def chEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (chC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

/-- The send-call argument of the challenge stage (`mCh2` picks the plaintext by the `b` bit). -/
@[expose] def chArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (chGuardCtx ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2))
    (.pair (.ite (e2eGsB (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2))))
      (.fst .v1)))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- `drChSendStageC` in terms of the named pieces. -/
theorem drChSendStageC_eq (q Δ qep : ℕ) :
    drChSendStageC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep =
      .ite (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0))))
          (e2eGsWin (.fst .v0)))
        (.ret .none)
        (.bind (Computational.Proofs.E2E.Dsl.DrSessionSim.e2eSamIfNec512C
            (Computational.Proofs.E2E.Dsl.DrSessionSim.e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K
              MP.sp.decT MP.sp.encT
              (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ))
            (.snd (.snd (.snd (.snd .v0)))))
          (.caseOpt (chEpE ℓ MP Δ qep) (.ret .none)
            (.ite (Expr.not (e2eSafeChE Δ .v0 (.fst (.snd .v2))))
              (.ret .none)
              (.bind (.ret (chArgE ℓ MP))
                (.bind (wk1Comp (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
                  (.ret (Expr.some (.pair (.fst .v3) (.pair (.snd .v0)
                    (e2eRecordE q Δ .v2 (.fst (.snd .v4)) (.fst .v0)
                      (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
                        (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
                      (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4))))
                        (.fst (.snd (.snd .v4))))
                      (.snd .v0) (.bool true)))))))))))
  := rfl

/-- Pre after the coin draw: the stage pre on the tail, `(2, 512)` coins on top. -/
@[expose] def ChP1 (Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (chC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ).1

/-- Pre of the send call: `ChP1`, the epoch-management post on `some s1`, and the call argument
equals `chArgE`. -/
@[expose] def ChP3 (Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop)
    (QEp : Env (liftCtx (Pt := Pt) (chC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop)
    (ρ : Env (liftCtx (Pt := Pt) (chC3 ℓ))) : Prop :=
  (ChP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
    envHd ρ = (liftE2EExpr (Pt := Pt) (chArgE ℓ MP)).eval (envTl ρ)

/-- **Challenge send-stage `KCOK`.** -/
theorem chStage_kcok (k L q Δ qep Lbit : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (liftCtx (Pt := Pt) (chC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))))
    (εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))))
    {Rs : Env (liftCtx (Pt := Pt) (chC0 ℓ)) → Prop}
    (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (liftCtx (Pt := Pt) (chC1 ℓ)) →
      Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KEOK S ℓ w cap MP hWin qc Q_dom (ChP1 Rs)
      (liftE2EExpr (Pt := Pt) (chEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) s)
    {QC : Env (liftCtx (Pt := Pt) (chC3 ℓ)) →
      (liftTy (Pt := Pt) (chSendOutT ℓ)).denote → Prop} {Bc : ℕ}
    (hCall : KCOK S ℓ w cap MP hWin qc Q_dom (ChP3 (MP := MP) Rs QEp)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (wk1Comp (Γ := chGuardCtx ℓ)
          (drSendStageCallC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      QC Bc)
    (hQC : ∀ ρ y, ChP3 (MP := MP) Rs QEp ρ → QC ρ y →
      (aEnc ℓ Pt (.bytes 32) y.2).length ≤ Lbit) :
    KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Lbit)
      (6 + Bep + Bc) := by
  have hF33 : Fits w (k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  have hFΔ : Fits w (Δ + k + 2 ^ 33) := by simp only [Fits] at hF ⊢; omega
  rw [drChSendStageC_eq]
  simp only [liftE2ECoinComp]
  refine KCOK.conseq
    (KCOK.ite (Bb := 0) (Qb := fun _ _ => True)
      (Q := fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Lbit)
      (sendGuard_keok k L hPt hF33 εR εT hG)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
      (KCOK.bind (Qa := fun _ (y : CoinsBadD ℓ Pt) =>
          Sat (aEnc ℓ Pt) BV512 (2, 512) y.1)
        (samIfNec512_kcok (Qe := fun _ _ => True) (Be := 0) _
          (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Qe := QEp)
          (KEOK.conseq hEp (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
          (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
          (KCOK.ite (Bb := 0) (Qb := fun _ _ => True)
            (chSafeGuard_keok k Δ hPt hFΔ fun _ h =>
              ⟨hQEp _ _ ⟨h.1.1.1, h.1.2⟩ h.2, (hG _ h.1.1.1).1⟩)
            (KCOK.ret (KEOK.struct _ rfl fun _ _ _ hv => by cases hv))
            (KCOK.bind (Bc := 0)
              (Qa := fun ρ x => x = (liftE2EExpr (Pt := Pt) (chArgE ℓ MP)).eval ρ)
              (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => rfl))
              (KCOK.bind (Qa := QC)
                (KCOK.conseq hCall
                  (fun _ h _ => ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩)
                  (fun _ _ _ _ h => h) le_rfl)
                (chFinalRet_kcok k q Δ Lbit hPt hF fun _ h =>
                  ⟨hQEp _ _ ⟨h.1.1.1.1.1.1, h.1.1.1.1.2⟩ h.1.1.1.2,
                    (hG _ h.1.1.1.1.1.1).1,
                    hQC _ _ ⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.2⟩ h.2⟩)))))))
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?hB
  case hB => omega

end S_ChStageKCOK

abbrev _root_.Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageKCOK.trC0 :=
  Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux.trC0

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStageAux
