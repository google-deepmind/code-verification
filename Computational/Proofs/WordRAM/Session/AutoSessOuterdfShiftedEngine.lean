/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import SendHooksSOK, EngineWordFit, and challEC_sessOK_fixed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK  -- proof-setup: allow-public-import RecvHooksSOK, RecvOpSOK, and RecvOutPost appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase

/-!
# Shared Polymorphic Shifted-Engine `SessOK` Dispatcher (`AutoSessOuterdfShiftedEngine`)

**Not trusted.** Houses the polymorphic 6-arm `implECDFShiftedPaperGen_sessOK` dispatcher and its
`ShiftedPolyQOK` / `ShiftedPolyBaseROK` / `ShiftedPolyROK` payload contracts, shared across
`OuterDFCkaPkg` (`#54` `B_cka2`/`B_cka3`), `OuterDFPrngPkg` (`#55` `B_prng`), and
`OuterDFPrngBucketPkg` (`#58` `B_prng_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKASort DHFun ckaHdrCtTy ckaOps ckaPsTy ckaRrTy ckaSMQ ckaSMQDF ckaSMR
  ckaSMRDF ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch
  posIdx posSender sendsInE)
open CryptoGames.SM.Construction (Header)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cCompContainsE cCompInsertE cCompSetE
  cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL
  cGsTrans cGsTy cGsWin cRecPos cRecTy cRecordE cSafeChE corrECShiftedPaper deliverEC
  deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esTy
  implECDFShiftedPaperGen implECShiftedPaperGen injectEC injectECB1 injectECGen leakDoomE
  transmitEC vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK RecvOutPost
  deliverEC_sessOK deliverForgeECB1_sessOK deliverForgeEC_sessOK injectECB1_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK challEC_sessOK_fixed
  corrECShiftedPaper_sessOK transmitEC_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (sokWB)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_ret)

open Lean Meta Elab Tactic in
private meta def pauxExtractIAndAst : TacticM (Lean.Expr × Lean.Expr) := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.getAppNumArgs < 4 then
    throwError "paux: expected SessOK goal, got {tgt}"
  let cm := tgt.getArg! (tgt.getAppNumArgs - 3)
  return (cm.appFn!.appFn!.appFn!.appFn!.appArg!, cm.appArg!.appArg!)

open Lean Meta Elab Tactic in
local elab "paux_bind " m:term " , " qa:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_bind (I := $iStx) (M := $m) (c := $cStx) (k := $kStx) (Qa := $qa) ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ite " m:term " , " qb:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_iteC (I := $iStx) (M := $m) (b := $bStx) (c := $cStx) (d := $dStx) (Qb := $qb) ?_ ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseOpt " m:term " , " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_caseOptC (I := $iStx) (M := $m) (e := $eStx) (n := $nStx) (s := $sStx) (Qe := $qe) (Qa := $qa) ?_ $hsome ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseSum " m:term " , " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let lStx ← Term.exprToSyntax ast.appFn!.appArg!
  let rStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_caseSumC (I := $iStx) (M := $m) (e := $eStx) (l := $lStx) (r := $rStx) (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hinl $hinr ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ret " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_ret (I := $iStx) (M := $m) (e := $eStx) ?_))

open Lean Meta Elab Tactic in
local elab "paux_noOps " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| refine pureAux_of_noOps (I := $iStx) $m $eStx ?_ ?_ ?_))

local macro "es_no_ops" : tactic =>
  `(tactic| simp only [ExprOps, esMk, esG, esH, esAbort, esSetAbort, vpMk, vpId, vpRoot, vpVS,
    vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, cGsB, cGsChall, cGsComp, cGsCorrs, cGsEpoch,
    cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin, cRecPos,
    posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7, and_self, true_and, and_true])

section ShiftedPaperGen

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → Header T → Mty → SS × Ety}
  {fsReceive : RS → Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamI : Ibase} {defaultE : Ety}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamI defaultE

/-- Polymorphic 5-arm query payload guard for `implECShiftedPaperGen`. -/
@[expose] def ShiftedPolyBaseQOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    (MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop) (HdrCtOK : (mapTy M.fSort
      (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop) :
    (mapTy M.fSort (ckaSMQ KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop
  | .inl (.inl (.inl (.inl (_, m, _)))) => MsgOK m
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => MsgOK m0 ∧ MsgOK m1
  | .inl (.inl (.inr (_, c))) => HdrCtOK c
  | .inl (.inr (_, c)) => HdrCtOK c
  | .inr _ => True

/-- Polymorphic 6-arm query payload guard for `implECDFShiftedPaperGen`. -/
@[expose] def ShiftedPolyQOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    (MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop) (HdrCtOK : (mapTy M.fSort
      (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop) :
    (mapTy M.fSort (ckaSMQDF KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop
  | .inl qBase => ShiftedPolyBaseQOK M MsgOK HdrCtOK qBase
  | .inr (_, c1, c2) => HdrCtOK c1 ∧ HdrCtOK c2

/-- Polymorphic 5-arm raw response invariant for `implECShiftedPaperGen`. -/
@[expose] def ShiftedPolyBaseROK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    (CtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (RrOK : (mapTy M.fSort (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop) :
    (mapTy M.fSort (ckaSMR KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop
  | .inl (.inl (.inl (.inl ct?))) => ∀ hc, ct? = some hc → CtOK hc
  | .inl (.inl (.inl (.inr ct?))) => ∀ hc, ct? = some hc → CtOK hc
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → RrOK rr
  | .inl (.inr rr?) => ∀ rr, rr? = some rr → RrOK rr
  | .inr ps? => ∀ ps, ps? = some ps → PsOK ps

/-- Polymorphic 6-arm raw response invariant for `implECDFShiftedPaperGen`. -/
@[expose] def ShiftedPolyROK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    (CtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (RrOK : (mapTy M.fSort (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop) :
    (mapTy M.fSort (ckaSMRDF KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop
  | .inl r0 => ShiftedPolyBaseROK M CtOK RrOK PsOK r0
  | .inr rr? => ∀ rr, rr? = some rr → RrOK rr

-- Needed because unified 6-arm caseSum + pure-aux dispatcher elaboration takes ~250k heartbeats (> 200k default).
set_option maxHeartbeats 400000 in
/-- Polymorphic 6-arm `SessOK` dispatcher for `implECDFShiftedPaperGen` (reusable across `#54`
`B_cka2`/`B_cka3` and `#55` `B_prng`). Elaborating over abstract `OO`/`I₁` avoids decompiling concrete
primitive operator bundles in `paux_bind`/`paux_caseSum`. -/
theorem implECDFShiftedPaperGen_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (b1 : Bool) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip tStar : ℕ) (cfg : ConfigEC OO) (π : Policy) {epCap idxCap maxAccCap used : ℕ}
    {AuxOK : auxT.denote → Prop} {HsOK : (mapTy M.fSort hsT).denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop} {CtOK HdrCtOK :
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {RrOK : (mapTy M.fSort (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {BstartSend BfsSend BdefE BchOK Breveal B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj Bstep : ℕ}
    (hwf : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hwf1 : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 1))
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp2Fit : Fits w (epCap + 2)) (hEpDFit : Fits w (epCap + Δ))
    (hQep1Fit : Fits w (qep + 1)) (htStarFit : Fits w tStar) (hMaxAccSkipFit : Fits w (maxAccCap + maxSkip + 1))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQepCap : qep ≤ epCap) (hlCap : l - 1 ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hSendHk : SendHooksSOK (I := I) (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hRecvHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hRecvOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    (hChallOK : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ) →
      SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (cfg.challOKE tE)))
        (fun _ _ => True) BchOK)
    (hChallMsg : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) (bE : Expr OO Γ' .bool)
      (m0E m1E : Expr OO Γ' (.base .msg)),
      ExprOps (fun _ => False) tE →
      ExprOps (fun _ => False) bE →
      ExprOps (fun _ => False) m0E →
      ExprOps (fun _ => False) m1E →
      ExprOps (fun _ => False) (cfg.challMsgE tE bE m0E m1E) ∧
      (∀ ρ, exprFitsW w enc (compilePureAuxExpr M bE) ρ → exprFitsW w enc (compilePureAuxExpr M m0E) ρ →
        exprFitsW w enc (compilePureAuxExpr M m1E) ρ →
        exprFitsW w enc (compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)) ρ) ∧
      (∀ ρ, MsgOK ((compilePureAuxExpr M m0E).eval ρ) → MsgOK ((compilePureAuxExpr M m1E).eval ρ) →
        MsgOK ((compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)).eval ρ)))
    (hReveal : ∀ {Γ' : List (Ty SrcS)} (hE : Expr OO Γ' hsT)
      (ctxE : Expr OO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr OO Γ' .bool)
      (vpE : Expr OO Γ' (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧
        HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpPre ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M vpE) ρ) →
      SessOK w enc A Wd P'
        (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (hRecvOut : ∀ es0 res, RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK es0 res →
      (∀ rr, res.1 = some rr → RrOK rr) ∧
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK res.2.1 ∧
      HsOK res.2.2.1)
    (hBtr : (BstartSend + max BdefE BfsSend) ≤ Bstep) (hBch : (BchOK + (BstartSend + max BdefE BfsSend)) ≤ Bstep)
    (hBdl : (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) ≤ Bstep)
    (hBij : (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) ≤ Bstep) (hBcr : Breveal ≤ Bstep)
    (hBdf : (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) ≤ Bstep) :
    let esT := esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT
    let qdfT := ckaSMQDF KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
    SessOK w enc A Wd
      (fun ρ : Env (mapCtx M.fSort auxT [esT, qdfT]) =>
        AuxOK (envHd (envTl (envTl ρ))) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ).1 ∧
        HsOK (envHd ρ).2.1 ∧
        ShiftedPolyQOK M MsgOK HdrCtOK (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M
          (implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π (.var .zero) (.var (.succ .zero)))))
      (fun _ y =>
        ShiftedPolyROK M CtOK RrOK PsOK y.1 ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1)
      Bstep := by
  intro esT qdfT
  dsimp only [implECDFShiftedPaperGen]
  refine sokWB (Nat.zero_add Bstep).le ?_
  paux_bind M, (fun ρ tup =>
    AuxOK (envHd (envTl (envTl ρ))) ∧
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
    HsOK tup.1.2.1 ∧
    ShiftedPolyQOK M MsgOK HdrCtOK tup.2)
  · paux_ret M; paux_noOps M
    · exact ⟨trivial, trivial⟩
    · exact fun _ _ _ => ⟨trivial, trivial⟩
    · exact fun ρ hp _ => by
        rcases ρ with _ | ⟨es0, _ | ⟨qv, _ | ⟨aux, _⟩⟩⟩
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · refine sokWB (Nat.zero_add Bstep).le ?_
    paux_caseSum M,
      (fun _ s => ShiftedPolyQOK M MsgOK HdrCtOK s),
      (fun _ qBase => ShiftedPolyBaseQOK M MsgOK HdrCtOK qBase),
      (fun _ qDf => HdrCtOK qDf.2.1 ∧ HdrCtOK qDf.2.2),
      (fun _ _ _ h => h),
      (fun _ _ _ h => h)
    · paux_noOps M
      · exact trivial
      · exact fun _ _ _ => trivial
      · exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.2.2.2
    · -- Left: `implECShiftedPaperGen` (5 base SM queries)
      refine sokWB (Nat.add_zero Bstep).le ?_
      paux_bind M, (fun _ p =>
        ShiftedPolyBaseROK M CtOK RrOK PsOK p.1 ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK p.2.1 ∧
        HsOK p.2.2.1)
      · dsimp only [implECShiftedPaperGen]
        refine sokWB (Nat.zero_add Bstep).le ?_
        paux_bind M, (fun ρ tup2 =>
          AuxOK (ρ.get (auxVar M.fSort auxT (ckaSMQ KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety ::
              .prod esT qdfT :: [esT, qdfT]))) ∧
          GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup2.1.1 ∧
          HsOK tup2.1.2.1 ∧
          ShiftedPolyBaseQOK M MsgOK HdrCtOK tup2.2)
        · paux_ret M; paux_noOps M
          · exact ⟨trivial, trivial⟩
          · exact fun _ _ _ => ⟨trivial, trivial⟩
          · exact fun ρ hp _ => by
              rcases ρ with _ | ⟨qBase, _ | ⟨tup, _ | ⟨es0, _ | ⟨qv, _ | ⟨aux, _⟩⟩⟩⟩⟩
              exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.2⟩
        · -- Split 1: `(Tr ⊕ Ch ⊕ Dl ⊕ Ij) ⊕ Cr`
          refine sokWB (Nat.zero_add Bstep).le ?_
          paux_caseSum M,
            (fun _ s => ShiftedPolyBaseQOK M MsgOK HdrCtOK s),
            (fun _ q14 => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl q14)),
            (fun _ _ => True),
            (fun _ _ _ h => h),
            (fun _ _ _ _ => trivial)
          · paux_noOps M
            · exact trivial
            · exact fun _ _ _ => trivial
            · exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.2.2.2
          · -- Split 2: `(Tr ⊕ Ch ⊕ Dl) ⊕ Ij`
            refine sokWB (Nat.zero_add Bstep).le ?_
            paux_caseSum M,
              (fun _ s => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl s)),
              (fun _ q13 => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl (.inl q13))),
              (fun _ qIj => HdrCtOK qIj.2),
              (fun _ _ _ h => h),
              (fun _ _ _ h => h)
            · paux_noOps M
              · exact trivial
              · exact fun _ _ _ => trivial
              · exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2
            · -- Split 3: `(Tr ⊕ Ch) ⊕ Dl`
              refine sokWB (Nat.zero_add Bstep).le ?_
              paux_caseSum M,
                (fun _ s => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl (.inl s))),
                (fun _ q12 => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl (.inl (.inl q12)))),
                (fun _ qDl => HdrCtOK qDl.2),
                (fun _ _ _ h => h),
                (fun _ _ _ h => h)
              · paux_noOps M
                · exact trivial
                · exact fun _ _ _ => trivial
                · exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2
              · -- Split 4: `Tr ⊕ Ch`
                refine sokWB (Nat.zero_add Bstep).le ?_
                paux_caseSum M,
                  (fun _ s => ShiftedPolyBaseQOK M MsgOK HdrCtOK (.inl (.inl (.inl s)))),
                  (fun _ qTr => MsgOK qTr.2.1),
                  (fun _ qCh => MsgOK qCh.2.1 ∧ MsgOK qCh.2.2.1),
                  (fun _ _ _ h => h),
                  (fun _ _ _ h => h)
                · paux_noOps M
                  · exact trivial
                  · exact fun _ _ _ => trivial
                  · exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2
                · -- **Arm 1: `.transmit`**
                  refine sokWB ((Nat.add_zero _).le.trans hBtr) ?_
                  paux_bind M, (fun _ y =>
                    (∀ hc, y.1 = some hc → CtOK hc) ∧
                    GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
                    HsOK y.2.2.1)
                  · exact transmitEC_sessOK (I := I) M hk π hwf hTStarPi hPiTL
                      hQepCap hIdxMa hRec hSendHk
                      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)
                      (fun ρ hp _ => by
                        rcases ρ with _ | ⟨qTr, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩⟩⟩
                        exact ⟨hp.1.1.1.1.2.1, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1, hp.2, trivial, trivial⟩)
                      ⟨trivial, trivial⟩
                  · paux_ret M; paux_noOps M
                    · exact ⟨trivial, trivial⟩
                    · exact fun _ _ _ => ⟨trivial, trivial⟩
                    · exact fun ρ hp _ => by
                        rcases ρ with _ | ⟨⟨ct?, es'⟩, _⟩
                        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
                · -- **Arm 2: `.challenge`**
                  refine sokWB ((Nat.add_zero _).le.trans hBch) ?_
                  paux_bind M, (fun _ y =>
                    (∀ hc, y.1 = some hc → CtOK hc) ∧
                    GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
                    HsOK y.2.2.1)
                  · exact challEC_sessOK_fixed (I := I) M hk cfg π hwf hTStarPi
                      hPiTL hQepCap hIdxMa hRec hSendHk hChallOK hChallMsg
                      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)
                      (fun ρ hp _ => by
                        rcases ρ with _ | ⟨qCh, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩⟩⟩
                        exact ⟨hp.1.1.1.1.2.1, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1,
                          hp.2.1, hp.2.2, trivial, trivial⟩)
                      ⟨trivial, trivial⟩
                  · paux_ret M; paux_noOps M
                    · exact ⟨trivial, trivial⟩
                    · exact fun _ _ _ => ⟨trivial, trivial⟩
                    · exact fun ρ hp _ => by
                        rcases ρ with _ | ⟨⟨ct?, es'⟩, _⟩
                        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
              · -- **Arm 3: `.deliver`**
                refine sokWB ((Nat.add_zero _).le.trans hBdl) ?_
                paux_bind M, (fun ρ res =>
                  RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK
                    (envHd (envTl (envTl (envTl ρ)))).1 res)
                · exact deliverEC_sessOK (I := I) M hk L maxSkip cfg
                    h2Fit hL1Fit hEpFit hMaxAccSkipFit hRecvHk hRecvOps
                    (fun ρ hp => by
                      rcases ρ with _ | ⟨qDl, _ | ⟨_, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩⟩
                      exact hp.1.1.1.2.1)
                    (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero)
                    (esVal := fun ρ => (envHd (envTl (envTl (envTl ρ)))).1)
                    trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                    (fun ρ hp _ => by
                      rcases ρ with _ | ⟨qDl, _ | ⟨_, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩⟩
                      exact ⟨rfl, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1, hp.2⟩)
                · paux_ret M; paux_noOps M
                  · exact ⟨trivial, trivial⟩
                  · exact fun _ _ _ => ⟨trivial, trivial⟩
                  · exact fun ρ hp _ => by
                      rcases ρ with _ | ⟨res, _⟩
                      exact hRecvOut _ res hp.2
            · -- **Arm 4: `.inject`** (`injectECGen b1`)
              refine sokWB ((Nat.add_zero _).le.trans hBij) ?_
              paux_bind M, (fun ρ res =>
                RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK
                  (envHd (envTl (envTl ρ))).1 res)
              · dsimp only [injectECGen]
                cases b1
                · exact injectEC_sessOK (I := I) M hk L Δ qep cfg
                    h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
                    (fun ρ hp => by
                      rcases ρ with _ | ⟨qIj, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩
                      exact hp.1.1.2.1)
                    (.fst (.var (.succ (.succ .zero)))) (.var .zero)
                    (esVal := fun ρ => (envHd (envTl (envTl ρ))).1)
                    trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                    (fun ρ hp _ => by
                      rcases ρ with _ | ⟨qIj, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩
                      exact ⟨rfl, hp.1.1.2.2.1, hp.1.1.2.2.2.1, hp.2⟩)
                · exact injectECB1_sessOK (I := I) M hk L qep tStar cfg
                    h2Fit hL1Fit hEpFit hEp2Fit hQep1Fit htStarFit hRecvHk hRecvOps hInjFull
                    (fun ρ hp => by
                      rcases ρ with _ | ⟨qIj, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩
                      exact hp.1.1.2.1)
                    (.fst (.var (.succ (.succ .zero)))) (.var .zero)
                    (esVal := fun ρ => (envHd (envTl (envTl ρ))).1)
                    trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                    (fun ρ hp _ => by
                      rcases ρ with _ | ⟨qIj, _ | ⟨_, _ | ⟨tup2, _⟩⟩⟩
                      exact ⟨rfl, hp.1.1.2.2.1, hp.1.1.2.2.2.1, hp.2⟩)
              · paux_ret M; paux_noOps M
                · exact ⟨trivial, trivial⟩
                · exact fun _ _ _ => ⟨trivial, trivial⟩
                · exact fun ρ hp _ => by
                    rcases ρ with _ | ⟨res, _⟩
                    exact hRecvOut _ res hp.2
          · -- **Arm 5: `.corrupt`** (`corrECShiftedPaper`)
            refine sokWB ((Nat.add_zero _).le.trans hBcr) ?_
            paux_bind M, (fun _ y =>
              (∀ ps, y.1 = some ps → PsOK ps) ∧
              GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK y.2.1 ∧
              HsOK y.2.2.1)
            · exact corrECShiftedPaper_sessOK (I := I) M hk (PsOK := PsOK) (VpOK := VpPre)
                π hwf1 hTStarPi hPiTL hlCap hReveal
                (.fst (.var (.succ .zero))) (.var .zero)
                (fun ρ hp _ => by
                  rcases ρ with _ | ⟨p0, _ | ⟨tup2, _⟩⟩
                  exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, trivial, trivial⟩)
                ⟨trivial, trivial⟩
            · paux_ret M; paux_noOps M
              · exact ⟨trivial, trivial⟩
              · exact fun _ _ _ => ⟨trivial, trivial⟩
              · exact fun ρ hp _ => by
                  rcases ρ with _ | ⟨⟨ps?, es'⟩, _⟩
                  exact ⟨hp.2.1, hp.2.2.1.mono le_rfl (Nat.le_succ idxCap) le_rfl (Nat.le_succ (used + 1))
                      (fun v hv => hSendHk.vpMid_post v (hSendHk.vpPre_mid v hv)),
                    hp.2.2.2⟩
      · paux_ret M; paux_noOps M
        · exact ⟨trivial, trivial⟩
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by
            rcases ρ with _ | ⟨⟨r0, es'⟩, _⟩
            exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · -- **Arm 6: `.deliverForge`** (`deliverForgeECGen b1`)
      refine sokWB ((Nat.add_zero _).le.trans hBdf) ?_
      paux_bind M, (fun ρ res =>
        RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK
          (envHd (envTl ρ)).1 res)
      · dsimp only [deliverForgeECGen]
        cases b1
        · exact deliverForgeEC_sessOK (I := I) M hk L Δ qep cfg
            h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
            (fun ρ hp => by
              rcases ρ with _ | ⟨qDf, _ | ⟨tup, _ | ⟨es0, _ | ⟨qv, _ | ⟨aux, _⟩⟩⟩⟩⟩
              exact hp.1.2.1)
            (.fst (.var (.succ .zero))) (.var .zero)
            (esVal := fun ρ => (envHd (envTl ρ)).1)
            trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨qDf, _ | ⟨tup, _⟩⟩
              exact ⟨rfl, hp.1.2.2.1, hp.1.2.2.2.1, hp.2.1, hp.2.2⟩)
        · exact deliverForgeECB1_sessOK (I := I) M hk L qep tStar cfg
            h2Fit hL1Fit hEpFit hEp2Fit hQep1Fit htStarFit hRecvHk hRecvOps hInjFull
            (fun ρ hp => by
              rcases ρ with _ | ⟨qDf, _ | ⟨tup, _ | ⟨es0, _ | ⟨qv, _ | ⟨aux, _⟩⟩⟩⟩⟩
              exact hp.1.2.1)
            (.fst (.var (.succ .zero))) (.var .zero)
            (esVal := fun ρ => (envHd (envTl ρ)).1)
            trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun ρ hp _ => by
              rcases ρ with _ | ⟨qDf, _ | ⟨tup, _⟩⟩
              exact ⟨rfl, hp.1.2.2.1, hp.1.2.2.2.1, hp.2.1, hp.2.2⟩)
      · paux_ret M; paux_noOps M
        · exact ⟨trivial, trivial⟩
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by
            rcases ρ with _ | ⟨res, _⟩
            exact hRecvOut _ res hp.2

end ShiftedPaperGen

end Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
