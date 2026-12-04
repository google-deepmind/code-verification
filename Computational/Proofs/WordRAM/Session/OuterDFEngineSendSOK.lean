/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket  -- proof-setup: allow-public-import ckaSrcIface appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and EngineWordFit appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import PureAuxBundle, liftReE, liftReC, SessOK appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import corrECShiftedPaper appears in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen appears in exported signatures

/-!
# Generic `DeliverForge` Send & Corrupt Engine `SessOK` (`OuterDFEngineSendSOK`, `#54`–`#59`)

**Not trusted.** Shared `HooksC`-polymorphic send & corrupt engine half (companion to C4B's
`OuterDFEngineRecvSOK` on the shared `OuterDFPureAuxSOK` + `OuterDFEnginePureSOK` base
`04de1426f9`), serving **`#54` (`B_cka`)**, **`#55` (`B_prng`)**, **`#56` (`B_fs`)**,
**`#57` (`B_cka_u`)**, **`#58` (`B_prng_u`)**, and **`#59` (`B_fs_u`)**:

* **§1. Pure `GsOK` / `exprFitsW` lemmas for send & corrupt helpers:**
  `exprOps_false_cCorrAllowedE`, `exprFitsW_cCorrAllowedE`, `exprOps_false_cAfterCorrE`,
  `exprFitsW_cAfterCorrE`, `gsOK_cEpMgmtE`, `gsOK_cRecordE`, `gsOK_cAfterCorrE`, and
  `gsOK_cAfterCorrShiftedE`.
* **§2. `modeCfgEC` `0`-work `SessOK` lemmas:** `modeCfgEC_injectFullE_sessOK`,
  `modeCfgEC_challOKE_sessOK`, `modeCfgEC_challMsgE_sessOK`.
* **§3. `vSendStep1C` & `vSendC` (`SendHooksSOK`, 3-stage `VpPre → VpMid → VpPost`):**
  polymorphic over arbitrary `(γvT, svT, ssvT, rsvT, hsT)` and `PureAuxBundle`.
* **§4. Engine send & corrupt handlers:**
  `transmitEC_sessOK`, `challEC_sessOK`, `corrECShiftedPaper_sessOK` (`#54/#55/#56/#58/#59`), and
  `corrEC_sessOK`.
* **§5. `#57` (`B_cka_u`) 6-arm `handle` dispatcher (`redCKAAuthDFPaperBucketProgGen_handle_sessOK`):**
  wires `.tr` (no-doom), `.ch` (`0` work), `.cr` (no-doom), and the `.ij`/`.df` `winEp'` tracker
  around parametric `deliverEC` / `injectEC` / `deliverForgeEC` `SessOK` inputs.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaOps ckaPsTy ckaRrTy
  ckaSMCodecDF ckaSig)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch
  posIdx posSender posTy sendsInE)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC ckaBucketEsTy ckaEsTy
  ckaHsTy ckaVpTy hooksCKABucketParPaperC redCKAAuthDFPaperBucketProgGen)
open CryptoGames.SM.Engine (ConfigEC EState HooksC Policy cAfterCorrE cAfterCorrShiftedE
  cCompContainsE cCompInsertE cCompSetE cCorrAllowedE cCorrAllowedPaperE cEpMgmtE cGsB cGsChall
  cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL cGsTrans cGsTy cGsWin
  cLeakE cRecPos cRecTy cRecordE cSafeChE challEC corrDoomE corrEC corrECShiftedPaper deliverEC
  deliverForgeEC esAbort esG esH esMk esSetAbort esTy injectEC leakDoomE modeCfgEC transmitEC
  vSendC vSendStep1C vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (ckaSrcIface)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK exprFitsW_boolEq exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cLeakE exprFitsW_cRecordE exprFitsW_cAfterCorrShiftedE exprFitsW_corrDoomE exprFitsW_isSomeE exprFitsW_leakDoomE exprFitsW_maxN exprFitsW_orE exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE exprOps_false_cAfterCorrShiftedE exprOps_false_cCompContainsE exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cRecordE exprOps_false_corrDoomE exprOps_false_leakDoomE gsOK_cLeakE gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_ret_eq liftReE_bool
  liftReE_eqN liftReE_fst liftReE_ite liftReE_nat liftReE_pair liftReE_snd liftReE_some
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

private theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

private theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A Wd P cm Q B) : SessOK w enc A Wd P cm Q B' :=
  h <~ hB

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
  `(tactic| simp [ExprOps, esMk, esG, esH, esAbort, esSetAbort, vpMk, vpId, vpRoot, vpVS,
    vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, cGsB, cGsChall, cGsComp, cGsCorrs, cGsEpoch,
    cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin, cRecPos,
    posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7])

/-! ## §1. Pure `exprOps_false` / `exprFitsW` / `GsOK` preservation on Send & Corrupt -/


section PureSendCorrupt

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

theorem exprOps_false_cCorrAllowedE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cCorrAllowedE L s p) := by
  simp [cCorrAllowedE, cCompContainsE, pGet, cGsChall, cGsTrans, cGsComp,
    boolEq, otherE, cRecPos, posSender, posEpoch, posIdx,
    ExprOps, Expr.v0, Expr.v1, hs, hp]

theorem exprOps_false_cAfterCorrE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cAfterCorrE L s p) := by
  simp [cAfterCorrE, cCompInsertE, cCompSetE, cLeakE, maxOptE, maxN, leN,
    boolEq, otherE, pSet, pGet, cRecPos, posSender, posEpoch, posIdx,
    cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, Expr.v2, hs, hp]

end PureSendCorrupt

section AbstractSendFit

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {O₂ : Ops S₂} {ι : Type} {TSpec : OracleSpec ι}
  {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
  {I₂ : Iface S₂ TSpec} {auxT : Ty S₂}
  {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

theorem exprFitsW_cCorrAllowedE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (L : ℕ) (hL : Fits w L)
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cCorrAllowedE L s p)) ρ :=
  ⟨⟨hsF, hpF⟩, ⟨hL, trivial, fun _ _ => exprFitsW_boolEq trivial trivial⟩,
    hL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial trivial,
      OuterDFEnginePureSOK.exprFitsW_cCompContainsE M L _ _ _ trivial trivial⟩⟩

private theorem compile_letE_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a b : Ty SrcS} (x : Expr O₁ Γ a) (body : Expr O₁ (a :: Γ) b)
    (ρ : Env (mapCtx M.fSort auxT Γ)) : (compilePureAuxExpr M (.letE x body)).eval ρ =
      (compilePureAuxExpr M body).eval (Env.cons ((compilePureAuxExpr M x).eval ρ) ρ) := rfl

private theorem compile_ite_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty SrcS)} {a : Ty SrcS}
    (c : Expr O₁ Γ .bool) (t f : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.ite c t f)).eval ρ =
      if (compilePureAuxExpr M c).eval ρ then (compilePureAuxExpr M t).eval ρ
      else (compilePureAuxExpr M f).eval ρ := rfl

private theorem compile_pair_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a b : Ty SrcS} (x : Expr O₁ Γ a) (y : Expr O₁ Γ b)
    (ρ : Env (mapCtx M.fSort auxT Γ)) : (compilePureAuxExpr M (.pair x y)).eval ρ =
      ((compilePureAuxExpr M x).eval ρ, (compilePureAuxExpr M y).eval ρ) := rfl

private theorem compile_fst_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a b : Ty SrcS} (x : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.fst x)).eval ρ = ((compilePureAuxExpr M x).eval ρ).1 := rfl

private theorem compile_snd_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a b : Ty SrcS} (x : Expr O₁ Γ (.prod a b)) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.snd x)).eval ρ = ((compilePureAuxExpr M x).eval ρ).2 := rfl

private theorem compile_var0_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a : Ty SrcS} (x : (mapTy M.fSort a).denote) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.var .zero : Expr O₁ (a :: Γ) a)).eval (Env.cons x ρ) = x := rfl

private theorem compile_some_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a : Ty SrcS} (x : Expr O₁ Γ a) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.some x)).eval ρ = some ((compilePureAuxExpr M x).eval ρ) := rfl

private theorem compile_none_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a : Ty SrcS} (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.none : Expr O₁ Γ (.opt a))).eval ρ = none := rfl

private theorem compile_lt_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} (x y : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.lt x y)).eval ρ =
      decide ((compilePureAuxExpr M x).eval ρ < (compilePureAuxExpr M y).eval ρ) := rfl

private theorem compile_add_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} (x y : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.add x y)).eval ρ =
      (compilePureAuxExpr M x).eval ρ + (compilePureAuxExpr M y).eval ρ := rfl

private theorem compile_nat_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} (n : ℕ) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (.nat n : Expr O₁ Γ .nat)).eval ρ = n := rfl

private theorem compile_cons_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {a : Ty SrcS} (x : Expr O₁ Γ a) (xs : Expr O₁ Γ (.list a))
    (ρ : Env (mapCtx M.fSort auxT Γ)) : (compilePureAuxExpr M (.cons x xs)).eval ρ =
      (compilePureAuxExpr M x).eval ρ :: (compilePureAuxExpr M xs).eval ρ := rfl

private theorem compile_pGet_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty SrcS)} {t : Ty SrcS}
    (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (pGet m p)).eval ρ =
      if (compilePureAuxExpr M p).eval ρ then ((compilePureAuxExpr M m).eval ρ).2
      else ((compilePureAuxExpr M m).eval ρ).1 := rfl

private theorem compile_pSet_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty SrcS)} {t : Ty SrcS} (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (v : Expr O₁ Γ t)
    (ρ : Env (mapCtx M.fSort auxT Γ)) : (compilePureAuxExpr M (pSet m p v)).eval ρ =
      if (compilePureAuxExpr M p).eval ρ then
        (((compilePureAuxExpr M m).eval ρ).1, (compilePureAuxExpr M v).eval ρ)
      else ((compilePureAuxExpr M v).eval ρ, ((compilePureAuxExpr M m).eval ρ).2) := rfl

private theorem compile_cGsMk_eval (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} (eSt : Expr O₁ Γ (.prod vpT vpT)) (eB eWin : Expr O₁ Γ .bool)
    (eEp eIdx : Expr O₁ Γ (.prod .nat .nat)) (eTL : Expr O₁ Γ (.opt .nat))
    (eTr : Expr O₁ Γ (.list cRecTy)) (eCh : Expr O₁ Γ (.list posTy))
    (eComp : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (eMa : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (eLk : Expr O₁ Γ (.list .nat)) (eCr : Expr O₁ Γ (.list (.prod .bool .nat))) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (cGsMk eSt eB eWin eEp eIdx eTL eTr eCh eComp eMa eLk eCr)).eval ρ =
      ((compilePureAuxExpr M eSt).eval ρ, (compilePureAuxExpr M eB).eval ρ,
       (compilePureAuxExpr M eWin).eval ρ, (compilePureAuxExpr M eEp).eval ρ,
       (compilePureAuxExpr M eIdx).eval ρ, (compilePureAuxExpr M eTL).eval ρ,
       (compilePureAuxExpr M eTr).eval ρ, (compilePureAuxExpr M eCh).eval ρ,
       (compilePureAuxExpr M eComp).eval ρ, (compilePureAuxExpr M eMa).eval ρ,
       (compilePureAuxExpr M eLk).eval ρ, (compilePureAuxExpr M eCr).eval ρ) := rfl

private theorem gsOK_tuple (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {epCap idxCap maxAccCap used : ℕ} {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (vSt : (mapTy M.fSort vpT).denote × (mapTy M.fSort vpT).denote)
    (vB vWin : Bool) (vEp vIdx : ℕ × ℕ) (vTL : Option ℕ)
    (vTr : List (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote)
    (vCh : List (Bool × ℕ × ℕ)) (vComp : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (vMa : (ℕ → ℕ) × (ℕ → ℕ))
    (vLk : List ℕ) (vCr : List (Bool × ℕ)) (vpA : VpOK vSt.1) (vpB : VpOK vSt.2)
    (epA : vEp.1 ≤ epCap) (epB : vEp.2 ≤ epCap) (idxA : vIdx.1 ≤ idxCap) (idxB : vIdx.2 ≤ idxCap)
    (tL_le : ∀ x, vTL = some x → x ≤ epCap) (trans_len : vTr.length ≤ used)
    (trans_pos : ∀ r ∈ vTr, r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap) (trans_rec : ∀ r ∈ vTr, RecOK r)
    (chall_len : vCh.length ≤ used) (chall_pos : ∀ pos ∈ vCh, pos.2.1 ≤ epCap ∧ pos.2.2 ≤ maxAccCap)
    (maxAccA : ∀ t, vMa.1 t ≤ maxAccCap) (maxAccB : ∀ t, vMa.2 t ≤ maxAccCap)
    (leaks_len : vLk.length ≤ used) (leaks_le : ∀ lk ∈ vLk, lk ≤ epCap)
    (corrs_len : vCr.length ≤ used) (corrs_le : ∀ pe ∈ vCr, pe.2 ≤ epCap) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      (vSt, vB, vWin, vEp, vIdx, vTL, vTr, vCh, vComp, vMa, vLk, vCr) :=
  { vpA, vpB, epA, epB, idxA, idxB, tL_le, trans_len, trans_pos, trans_rec,
    chall_len, chall_pos, maxAccA, maxAccB, leaks_len, leaks_le, corrs_len, corrs_le }

theorem exprFitsW_cAfterCorrE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (hL : Fits w L) (hU1 : Fits w (used + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hpF : exprFitsW w enc (compilePureAuxExpr M p) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cAfterCorrE L s p)) ρ := by
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) .bool :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool))
      ((compilePureAuxExpr M s).eval ρ, (compilePureAuxExpr M p).eval ρ) ρ
  have hcompF : exprFitsW w enc (compilePureAuxExpr M (.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1) :
        Expr O₁ (.prod (cGsTy vpT) .bool :: Γ)
          (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))))
      ρ0 := by
    refine ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq trivial trivial, ?_⟩⟩
    split_ifs
    · exact ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial,
          ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩
    · exact trivial
  have hLeakL : exprFitsW w enc (compilePureAuxExpr M (cLeakE
        (cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
          (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
          (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
          (.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
            (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1))
          (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))
        (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))))
      ρ0 :=
    exprFitsW_cLeakE M _ _ ρ0
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcompF, trivial, trivial, trivial⟩
      (exprFitsW_maxN trivial trivial)
      (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
  exact ⟨⟨hsF, hpF⟩, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL,
    hLeakL, hLeakL, ⟨⟨trivial, exprFitsW_pGet trivial trivial⟩, hLeakL,
      fits_mono (Nat.succ_le_succ hs.corrs_len) hU1⟩⟩

private theorem gsOK_cGsMk_epStep (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ' : List (Ty SrcS)} {epCap idxCap maxAccCap used' : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (x : Expr O₁ Γ' (cGsTy vpT)) (pE : Expr O₁ Γ' .bool) (ρ' : Env (mapCtx M.fSort auxT Γ'))
    (hx : GsOK M.fSort epCap idxCap maxAccCap used' VpOK RecOK ((compilePureAuxExpr M x).eval ρ'))
    (hepLe : (if (compilePureAuxExpr M pE).eval ρ' then
        ((compilePureAuxExpr M x).eval ρ').2.2.2.1.2
      else ((compilePureAuxExpr M x).eval ρ').2.2.2.1.1) + 1 ≤ epCap) :
    GsOK M.fSort epCap idxCap maxAccCap used' VpOK RecOK
      ((compilePureAuxExpr M (cGsMk (cGsSt x) (cGsB x) (cGsWin x)
          (pSet (cGsEpoch x) pE (.add (pGet (cGsEpoch x) pE) (.nat 1)))
          (pSet (cGsIdx x) pE (.nat 0))
          (cGsTL x) (cGsTrans x) (cGsChall x) (cGsComp x)
          (cGsMaxAcc x) (cGsLeaks x) (cGsCorrs x))).eval ρ') ∧
    ((compilePureAuxExpr M (cGsMk (cGsSt x) (cGsB x) (cGsWin x)
        (pSet (cGsEpoch x) pE (.add (pGet (cGsEpoch x) pE) (.nat 1)))
        (pSet (cGsIdx x) pE (.nat 0))
        (cGsTL x) (cGsTrans x) (cGsChall x) (cGsComp x)
        (cGsMaxAcc x) (cGsLeaks x) (cGsCorrs x))).eval ρ').1 =
      ((compilePureAuxExpr M x).eval ρ').1 := by
  rw [compile_cGsMk_eval, compile_pSet_eval, compile_pSet_eval,
    compile_add_eval, compile_pGet_eval, compile_nat_eval, compile_nat_eval]
  have hSt : (compilePureAuxExpr M (cGsSt x)).eval ρ' = ((compilePureAuxExpr M x).eval ρ').1 := rfl
  have hEp : (compilePureAuxExpr M (cGsEpoch x)).eval ρ' = ((compilePureAuxExpr M x).eval ρ').2.2.2.1 := rfl
  have hIdx : (compilePureAuxExpr M (cGsIdx x)).eval ρ' = ((compilePureAuxExpr M x).eval ρ').2.2.2.2.1 := rfl
  rw [hSt, hEp, hIdx]
  refine ⟨?_, rfl⟩
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M pE).eval ρ') with hp | hp <;>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hepLe ⊢
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      hx.vpA hx.vpB hx.epA hepLe hx.idxA (Nat.zero_le _)
      hx.tL_le hx.trans_len hx.trans_pos hx.trans_rec
      hx.chall_len hx.chall_pos hx.maxAccA hx.maxAccB
      hx.leaks_len hx.leaks_le hx.corrs_len hx.corrs_le
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      hx.vpA hx.vpB hepLe hx.epB (Nat.zero_le _) hx.idxB
      hx.tL_le hx.trans_len hx.trans_pos hx.trans_rec
      hx.chall_len hx.chall_pos hx.maxAccA hx.maxAccB
      hx.leaks_len hx.leaks_le hx.corrs_len hx.corrs_le

/-- `GsOK` preservation across `cEpMgmtE Δ qep s p bad` when `qep ≤ epCap`:
every returned `some s1` keeps `s1.1 = s.1` (both parties' states untouched!) and advances `used`
by at most `1` (from an optional leak record). -/
theorem gsOK_cEpMgmtE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (Δ qep : ℕ) (hqep : qep ≤ epCap)
    (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    ∀ s1, (compilePureAuxExpr M (cEpMgmtE Δ qep s p bad)).eval ρ = some s1 →
      GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK s1 ∧
      s1.1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  intro s1 heq
  set sv := (compilePureAuxExpr M s).eval ρ
  set pv := (compilePureAuxExpr M p).eval ρ
  set bv := (compilePureAuxExpr M bad).eval ρ
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool .bool))) (sv, pv, bv) ρ
  unfold cEpMgmtE at heq
  rw [compile_letE_eval, compile_pair_eval, compile_pair_eval] at heq
  change (compilePureAuxExpr M (_ : Expr O₁ _ (.opt (cGsTy vpT)))).eval ρ0 = some s1 at heq
  rw [compile_ite_eval] at heq
  split_ifs at heq with hsend
  · rw [compile_ite_eval] at heq
    split_ifs at heq with hgt
    · rw [compile_none_eval] at heq
      cases heq
    · have hepP0 : (compilePureAuxExpr M (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0)) :
            Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) .nat)).eval ρ0 =
          if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1 := by
        rw [compile_pGet_eval]; rfl
      have hepLe : (if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1) + 1 ≤ epCap := by
        rw [compile_lt_eval, compile_add_eval, compile_nat_eval, compile_nat_eval, hepP0, decide_eq_true_eq] at hgt
        exact le_trans (Nat.le_of_not_lt hgt) hqep
      rw [compile_letE_eval, compile_some_eval] at heq
      injection heq with hs1
      rw [← hs1]
      generalize hsbEq : (compilePureAuxExpr M
        (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))
          (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
          (.fst .v0) :
          Expr O₁ (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT))).eval ρ0 = sb
      have hsbSpec : GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK sb ∧
          sb.1 = sv.1 ∧ sb.2.2.2.1 = sv.2.2.2.1 := by
        rw [← hsbEq, compile_ite_eval]
        split_ifs
        · have hlk := gsOK_cLeakE M (.fst .v0)
            (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)) ρ0 hs (by
              rw [compile_add_eval, hepP0, compile_nat_eval]
              exact hepLe)
          refine ⟨hlk, ?_, ?_⟩
          · unfold cLeakE; rw [compile_letE_eval, compile_cGsMk_eval]; rfl
          · unfold cLeakE; rw [compile_letE_eval, compile_cGsMk_eval]; rfl
        · exact ⟨hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h), rfl, rfl⟩
      have hStep := gsOK_cGsMk_epStep M (.v0 : Expr O₁ _ (cGsTy vpT)) (.fst (.snd .v1))
        (Env.cons sb ρ0) hsbSpec.1 (by
          change (if pv then sb.2.2.2.1.2 else sb.2.2.2.1.1) + 1 ≤ epCap
          rw [hsbSpec.2.2]; exact hepLe)
      exact ⟨hStep.1, hStep.2.trans hsbSpec.2.1⟩
  · rw [compile_ite_eval] at heq
    split_ifs at heq with hgt2
    · rw [compile_none_eval] at heq
      cases heq
    · rw [compile_some_eval] at heq
      injection heq with hs1; rw [← hs1]
      exact ⟨hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h), rfl⟩

/-- `GsOK` preservation across `cRecordE L Δ s p st' r isCh`. -/
theorem gsOK_cRecordE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap idxCap' maxAccCap used : ℕ}
    {VpOK VpOK' : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L Δ : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (r : Expr O₁ Γ cRecTy) (isCh : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hvpMono : ∀ v, VpOK v → VpOK' v) (hidxMono : idxCap ≤ idxCap')
    (hst' : VpOK' ((compilePureAuxExpr M st').eval ρ)) (hrRec : RecOK ((compilePureAuxExpr M r).eval ρ))
    (hrEp : ((compilePureAuxExpr M r).eval ρ).1.2.1 ≤ epCap)
    (hrIdx1 : ((compilePureAuxExpr M r).eval ρ).1.2.2 ≤ idxCap')
    (hrIdxMa : ((compilePureAuxExpr M r).eval ρ).1.2.2 ≤ maxAccCap) :
    GsOK M.fSort epCap idxCap' maxAccCap (used + 1) VpOK' RecOK
      ((compilePureAuxExpr M (cRecordE L Δ s p st' r isCh)).eval ρ) := by
  unfold cRecordE
  rw [compile_letE_eval, compile_pair_eval, compile_pair_eval, compile_pair_eval,
    compile_pair_eval, compile_cGsMk_eval, compile_pSet_eval, compile_pSet_eval,
    compile_cons_eval, compile_ite_eval, compile_cons_eval]
  simp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsMaxAcc, cGsLeaks, cGsCorrs, cRecPos, posIdx, Expr.v0,
    compile_fst_eval, compile_snd_eval, compile_var0_eval]
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M p).eval ρ) with hpv | hpv <;>
  rcases Bool.eq_false_or_eq_true ((compilePureAuxExpr M isCh).eval ρ) with hch | hch <;>
  simp only [hpv, hch, Bool.false_eq_true, ↓reduceIte]
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      (hvpMono _ hs.vpA) hst' hs.epA hs.epB (hs.idxA.trans hidxMono) hrIdx1 hs.tL_le
      (Nat.succ_le_succ hs.trans_len)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.trans_pos x hm)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact hrRec; exact hs.trans_rec x hm)
      (Nat.succ_le_succ hs.chall_len)
      (fun pos hpos => by rcases List.mem_cons.1 hpos with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.chall_pos pos hm)
      hs.maxAccA hs.maxAccB
      (Nat.le_succ_of_le hs.leaks_len) hs.leaks_le (Nat.le_succ_of_le hs.corrs_len) hs.corrs_le
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      (hvpMono _ hs.vpA) hst' hs.epA hs.epB (hs.idxA.trans hidxMono) hrIdx1 hs.tL_le
      (Nat.succ_le_succ hs.trans_len)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.trans_pos x hm)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact hrRec; exact hs.trans_rec x hm)
      (Nat.le_succ_of_le hs.chall_len) hs.chall_pos hs.maxAccA hs.maxAccB
      (Nat.le_succ_of_le hs.leaks_len) hs.leaks_le (Nat.le_succ_of_le hs.corrs_len) hs.corrs_le
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      hst' (hvpMono _ hs.vpB) hs.epA hs.epB hrIdx1 (hs.idxB.trans hidxMono) hs.tL_le
      (Nat.succ_le_succ hs.trans_len)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.trans_pos x hm)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact hrRec; exact hs.trans_rec x hm)
      (Nat.succ_le_succ hs.chall_len)
      (fun pos hpos => by rcases List.mem_cons.1 hpos with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.chall_pos pos hm)
      hs.maxAccA hs.maxAccB
      (Nat.le_succ_of_le hs.leaks_len) hs.leaks_le (Nat.le_succ_of_le hs.corrs_len) hs.corrs_le
  · exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _
      hst' (hvpMono _ hs.vpB) hs.epA hs.epB hrIdx1 (hs.idxB.trans hidxMono) hs.tL_le
      (Nat.succ_le_succ hs.trans_len)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.trans_pos x hm)
      (fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact hrRec; exact hs.trans_rec x hm)
      (Nat.le_succ_of_le hs.chall_len) hs.chall_pos hs.maxAccA hs.maxAccB
      (Nat.le_succ_of_le hs.leaks_len) hs.leaks_le (Nat.le_succ_of_le hs.corrs_len) hs.corrs_le

private theorem gsOK_cGsMk_setComp (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ' : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (x : Expr O₁ Γ' (cGsTy vpT)) (compE : Expr O₁ Γ' (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (ρ' : Env (mapCtx M.fSort auxT Γ'))
    (hx : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M x).eval ρ')) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cGsMk (cGsSt x) (cGsB x) (cGsWin x) (cGsEpoch x) (cGsIdx x) (cGsTL x)
          (cGsTrans x) (cGsChall x) compE (cGsMaxAcc x) (cGsLeaks x) (cGsCorrs x))).eval ρ') ∧
    ((compilePureAuxExpr M (cGsMk (cGsSt x) (cGsB x) (cGsWin x) (cGsEpoch x) (cGsIdx x) (cGsTL x)
        (cGsTrans x) (cGsChall x) compE (cGsMaxAcc x) (cGsLeaks x)
        (cGsCorrs x))).eval ρ').2.2.2.2.2.2.2.2.2.2.2 =
      ((compilePureAuxExpr M x).eval ρ').2.2.2.2.2.2.2.2.2.2.2 := by
  unfold cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx cGsTL cGsTrans cGsChall
    cGsMaxAcc cGsLeaks cGsCorrs
  dsimp only [compilePureAuxExpr, Expr.eval]
  exact ⟨gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _ hx.vpA hx.vpB hx.epA hx.epB hx.idxA hx.idxB hx.tL_le
    hx.trans_len hx.trans_pos hx.trans_rec hx.chall_len hx.chall_pos
    hx.maxAccA hx.maxAccB hx.leaks_len hx.leaks_le hx.corrs_len hx.corrs_le, rfl⟩

private theorem compile_cLeakE_corrs (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ' : List (Ty SrcS)} (x : Expr O₁ Γ' (cGsTy vpT)) (l : Expr O₁ Γ' .nat)
    (ρ' : Env (mapCtx M.fSort auxT Γ')) : ((compilePureAuxExpr M (cLeakE x l)).eval ρ').2.2.2.2.2.2.2.2.2.2.2 =
      ((compilePureAuxExpr M x).eval ρ').2.2.2.2.2.2.2.2.2.2.2 := rfl

private theorem gsOK_cGsMk_with_corr (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ' : List (Ty SrcS)} {epCap idxCap maxAccCap used used' : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (x : Expr O₁ Γ' (cGsTy vpT)) (pe : Expr O₁ Γ' (.prod .bool .nat)) (ρ' : Env (mapCtx M.fSort auxT Γ'))
    (hx : GsOK M.fSort epCap idxCap maxAccCap used' VpOK RecOK ((compilePureAuxExpr M x).eval ρ'))
    (hLen : (((compilePureAuxExpr M x).eval ρ').2.2.2.2.2.2.2.2.2.2.2).length ≤ used)
    (hPe : ((compilePureAuxExpr M pe).eval ρ').2 ≤ epCap) (hu : used + 1 ≤ used') :
    GsOK M.fSort epCap idxCap maxAccCap used' VpOK RecOK
      ((compilePureAuxExpr M (cGsMk (cGsSt x) (cGsB x) (cGsWin x) (cGsEpoch x) (cGsIdx x) (cGsTL x)
          (cGsTrans x) (cGsChall x) (cGsComp x) (cGsMaxAcc x) (cGsLeaks x)
          (.cons pe (cGsCorrs x)))).eval ρ') := by
  unfold cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx cGsTL cGsTrans cGsChall cGsComp
    cGsMaxAcc cGsLeaks cGsCorrs
  dsimp only [compilePureAuxExpr, Expr.eval]
  exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _ hx.vpA hx.vpB hx.epA hx.epB hx.idxA hx.idxB hx.tL_le
    hx.trans_len hx.trans_pos hx.trans_rec hx.chall_len hx.chall_pos
    hx.maxAccA hx.maxAccB hx.leaks_len hx.leaks_le
    ((Nat.succ_le_succ hLen).trans hu) (fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hmem
      · exact hPe
      · exact hx.corrs_le q hmem)

/-- `GsOK` preservation across `cAfterCorrE L s p`. -/
theorem gsOK_cAfterCorrE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((compilePureAuxExpr M (cAfterCorrE L s p)).eval ρ) := by
  set sv := (compilePureAuxExpr M s).eval ρ
  set pv := (compilePureAuxExpr M p).eval ρ
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) .bool :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool)) (sv, pv) ρ
  let compE : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) :=
    .foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
      (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1)
  have hs1 := gsOK_cGsMk_setComp M (.fst .v0) compE ρ0 hs
  let s1Expr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (cGsTy vpT) :=
    cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
      (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
      (cGsTrans (.fst .v0)) (cGsChall (.fst .v0)) compE
      (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0))
  let lkExpr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) .nat :=
    maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))
  have hmaxLe : (compilePureAuxExpr M lkExpr).eval ρ0 ≤ epCap := by
    dsimp only [lkExpr]
    change (maxN (compilePureAuxExpr M (.fst (cGsEpoch (.fst .v0))))
      (compilePureAuxExpr M (.snd (cGsEpoch (.fst .v0))))).eval ρ0 ≤ epCap
    rw [OuterDFEnginePureSOK.eval_maxN]
    exact max_le hs.epA hs.epB
  have hs2 := gsOK_cLeakE M s1Expr lkExpr ρ0 hs1.1 hmaxLe
  unfold cAfterCorrE
  rw [compile_letE_eval, compile_pair_eval]
  exact gsOK_cGsMk_with_corr M (cLeakE s1Expr lkExpr)
    (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0))) ρ0 hs2
    (by rw [compile_cLeakE_corrs, hs1.2]; exact hs.corrs_len)
    (by rw [compile_pair_eval, compile_pGet_eval]; exact hs.epP pv) le_rfl

/-- `GsOK` preservation across `cAfterCorrShiftedE L l s p` when `l ≤ epCap + 1` (note `l - 1 ≤ epCap`). -/
theorem gsOK_cAfterCorrShiftedE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (L l : ℕ) (hlCap : l - 1 ≤ epCap)
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((compilePureAuxExpr M (cAfterCorrShiftedE L l s p)).eval ρ) := by
  set sv := (compilePureAuxExpr M s).eval ρ
  set pv := (compilePureAuxExpr M p).eval ρ
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) .bool :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool)) (sv, pv) ρ
  let compE : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) :=
    .foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
      (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1)
  have hs1 := gsOK_cGsMk_setComp M (.fst .v0) compE ρ0 hs
  let s1Expr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (cGsTy vpT) :=
    cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
      (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
      (cGsTrans (.fst .v0)) (cGsChall (.fst .v0)) compE
      (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0))
  let lkExpr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) .nat :=
    .ite (.and (.eqN (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) (.nat l))
        (leN (.add (pGet (cGsEpoch (.fst .v0)) (.snd .v0)) (.nat 1)) (.nat l)))
      (.nat (l - 1))
      (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))
  have hLeakArg : (compilePureAuxExpr M lkExpr).eval ρ0 ≤ epCap := by
    dsimp only [lkExpr]
    rw [compile_ite_eval]
    split_ifs
    · exact hlCap
    · change (maxN (compilePureAuxExpr M (.fst (cGsEpoch (.fst .v0))))
        (compilePureAuxExpr M (.snd (cGsEpoch (.fst .v0))))).eval ρ0 ≤ epCap
      rw [OuterDFEnginePureSOK.eval_maxN]
      exact max_le hs.epA hs.epB
  have hs2 := gsOK_cLeakE M s1Expr lkExpr ρ0 hs1.1 hLeakArg
  unfold cAfterCorrShiftedE
  rw [compile_letE_eval, compile_pair_eval]
  exact gsOK_cGsMk_with_corr M (cLeakE s1Expr lkExpr)
    (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0))) ρ0 hs2
    (by rw [compile_cLeakE_corrs, hs1.2]; exact hs.corrs_len)
    (by rw [compile_pair_eval, compile_pGet_eval]; exact hs.epP pv) le_rfl

end AbstractSendFit

/-! ## §2. `modeCfgEC` `0`-work `SessOK` helpers (`#54/#55/#56/#58/#59`) -/

section ModeCfg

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

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRE" => liftReE C K Dh encPt encT decT lam

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety

theorem modeCfgEC_injectFullE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStar : Fits w mo.tStar) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ .nat} {Be : ℕ} (he : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M e)) (fun _ _ => True) Be) :
    SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M ((modeCfgEC O₁ mo).injectFullE e)))
      (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]
  cases mo.auth
  · exact (liftReE_bool P false) <~T (Nat.zero_le Be)
  · exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)) <~T (Nat.add_zero Be).le

theorem modeCfgEC_challOKE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStar : Fits w mo.tStar) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ .nat} {Be : ℕ} (he : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M e)) (fun _ _ => True) Be) :
    SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M ((modeCfgEC O₁ mo).challOKE e)))
      (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]
  cases mo.auth
  · exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)) <~T (Nat.add_zero Be).le
  · exact (liftReE_bool P false) <~T (Nat.zero_le Be)

theorem modeCfgEC_challMsgE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    (mo : Mode) {Γ : List (Ty SrcS)}
    (tE : Expr O₁ Γ .nat) (bE : Expr O₁ Γ .bool) (m0E m1E : Expr O₁ Γ (.base .msg))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (.base .msg)).denote → Prop} {Bb Bm : ℕ}
    (hb : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M bE)) (fun _ _ => True) Bb)
    (hm0 : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M m0E)) Q Bm)
    (hm1 : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M m1E)) Q Bm) : SessOK w enc A Wd P (lRE0
        (compilePureAuxExpr M ((modeCfgEC O₁ mo).challMsgE tE bE m0E m1E)))
      Q (Bb + Bm) :=
  liftReE_ite hb hm1 hm0

end ModeCfg

/-! ## §3. Generic `SendHooksSOK` (`vSendStep1C` & `vSendC`) and `RevealHookSOK` (`corrEC*`) -/

section EngineSend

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

/-- Hook certificate bundle for `vSendStep1C` / `vSendC` (`3`-stage `VpPre → VpMid → VpPost`,
mirroring C4B's `RecvHooksSOK`). -/
structure SendHooksSOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (AuxOK : auxT.denote → Prop)
    (HsOK : (mapTy M.fSort hsT).denote → Prop)
    (CtxOK : (mapTy M.fSort (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))).denote → Prop)
    (VpPre VpMid VpPost : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)).denote → Prop)
    (MsgOK : (mapTy M.fSort (.base CKASort.msg)).denote → Prop)
    (CtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (epCap : ℕ) (BstartSend BfsSend BdefE : ℕ) : Prop where
  vpPre_mid : ∀ v, VpPre v → VpMid v
  vpMid_post : ∀ v, VpMid v → VpPost v
  vpPre_tcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ epCap
  vpMid_tcur : ∀ v, VpMid v → v.2.2.2.2.2.2 ≤ epCap + 1
  startSend_ok : ∀ {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat)
    (γvE : Expr OO Γ γvT) (σE : Expr OO Γ svT) (rE : Expr OO Γ (.opt (.base .ccoins)))
    (s0E : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}, (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) tE ∧
      ExprOps (fun _ => False) γvE ∧ ExprOps (fun _ => False) σE ∧
      ExprOps (fun _ => False) rE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M s0E).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.2.2 + 1 ∧
      (compilePureAuxExpr M γvE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.1 ∧
      (compilePureAuxExpr M σE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M γvE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M σE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ) →
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.startSend hE ctxE pE tE γvE σE rE)))
      (fun ρ y =>
        HsOK y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          let s0 := (compilePureAuxExpr M s0E).eval ρ
          VpMid (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1))
      BstartSend
  fsSend_ok : ∀ {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat) (ssE : Expr OO Γ ssvT)
    (hdrE : Expr OO Γ (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)) (mE : Expr OO Γ (.base .msg))
    (pairE : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg))))
    (s1E : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}, (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) tE ∧
      ExprOps (fun _ => False) ssE ∧ ExprOps (fun _ => False) hdrE ∧
      ExprOps (fun _ => False) mE ∧ ExprOps (fun _ => False) pairE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpMid ((compilePureAuxExpr M s1E).eval ρ) ∧
      ((compilePureAuxExpr M s1E).eval ρ).2.2.1 = some ((compilePureAuxExpr M ssE).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ = ((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.2 ∧
      (compilePureAuxExpr M hdrE).eval ρ =
        (((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.2, ((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.1) ∧
      MsgOK ((compilePureAuxExpr M mE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ssE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M hdrE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M mE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pairE) ρ) →
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y =>
        HsOK y.2 ∧
        ∀ v' ct, y.1 = some (v', ct) →
          let s1 := (compilePureAuxExpr M s1E).eval ρ
          VpPost (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
          CtOK ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct))
      BfsSend
  defaultE_ok :
    SessOK w enc A Wd (fun ρ => AuxOK (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro CKAOp.defaultE))
      (fun _ ct => ∀ ep ≤ epCap + 1, ∀ t?, CtOK ((ep, t?), ct))
      BdefE

/-- Two-point (`HsPre → HsPost`) send-hook contract for `vSendStep1C` / `vSendC`. -/
structure SendHooksStepSOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (AuxOK : auxT.denote → Prop)
    (HsPre HsPost : (mapTy M.fSort hsT).denote → Prop)
    (CtxOK : (mapTy M.fSort (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))).denote → Prop)
    (VpPre VpMid VpPost : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)).denote → Prop)
    (MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop)
    (CtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (epCap BstartSend BfsSend BdefE : ℕ) : Prop where
  hs_mono : ∀ hv, HsPre hv → HsPost hv
  vpPre_mid : ∀ v, VpPre v → VpMid v
  vpMid_post : ∀ v, VpMid v → VpPost v
  vpPre_tcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ epCap
  vpMid_tcur : ∀ v, VpMid v → v.2.2.2.2.2.2 ≤ epCap + 1
  startSend_ok : ∀ {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat) (γvE : Expr OO Γ γvT) (σE : Expr OO Γ svT)
    (rE : Expr OO Γ (.opt (.base .ccoins)))
    (s0E : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}, (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) tE ∧
      ExprOps (fun _ => False) γvE ∧ ExprOps (fun _ => False) σE ∧
      ExprOps (fun _ => False) rE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M s0E).eval ρ) ∧
      (compilePureAuxExpr M γvE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.1 ∧
      (compilePureAuxExpr M σE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.1 ∧
      (compilePureAuxExpr M tE).eval ρ = ((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.2.2 + 1 ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M γvE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M σE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ) →
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.startSend hE ctxE pE tE γvE σE rE)))
      (fun ρ y =>
        HsPost y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          let s0 := (compilePureAuxExpr M s0E).eval ρ
          VpMid (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1))
      BstartSend
  fsSend_ok : ∀ {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat) (ssE : Expr OO Γ ssvT)
    (hdrE : Expr OO Γ (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)) (mE : Expr OO Γ (.base .msg))
    (pairE : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg))))
    (s1E : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}, (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) tE ∧
      ExprOps (fun _ => False) ssE ∧ ExprOps (fun _ => False) hdrE ∧
      ExprOps (fun _ => False) mE ∧ ExprOps (fun _ => False) pairE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPost ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpMid ((compilePureAuxExpr M s1E).eval ρ) ∧
      ((compilePureAuxExpr M s1E).eval ρ).2.2.1 = some ((compilePureAuxExpr M ssE).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ = ((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.2 ∧
      (compilePureAuxExpr M hdrE).eval ρ =
        (((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.2, ((compilePureAuxExpr M s1E).eval ρ).2.2.2.2.2.1) ∧
      MsgOK ((compilePureAuxExpr M mE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ssE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M hdrE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M mE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pairE) ρ) →
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y =>
        HsPost y.2 ∧
        ∀ v' ct, y.1 = some (v', ct) →
          let s1 := (compilePureAuxExpr M s1E).eval ρ
          VpPost (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
          CtOK ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct))
      BfsSend
  defaultE_ok :
    SessOK w enc A Wd (fun ρ : Env [.unit, auxT] => AuxOK (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro CKAOp.defaultE))
      (fun _ ct => ∀ ep ≤ epCap + 1, ∀ t?, CtOK ((ep, t?), ct))
      BdefE

theorem vSendStep1C_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ} (hHk : SendHooksStepSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)} (hE : Expr OO Γ hsT)
    (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (sE : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (rE : Expr OO Γ (.opt (.base .ccoins))) {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M sE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M sE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ)
    (hNoOps : ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) sE ∧
      ExprOps (fun _ => False) rE) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vSendStep1C hk hE ctxE pE sE rE)))
      (fun _ y => HsPost y.2 ∧ ∀ s1, y.1 = some s1 → VpMid s1)
      BstartSend := by
  have h1 : Fits w 1 := fits_mono (by omega) h2
  dsimp only [vSendStep1C]
  refine sessOK_le (Nat.zero_add BstartSend).le ?_
  paux_bind M, (fun ρ tup =>
    AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    HsPre tup.1 ∧ CtxOK tup.2.1 ∧ VpPre tup.2.2.2.1)
  · paux_ret M; paux_noOps M
    · exact ⟨hNoOps.1, hNoOps.2.1, hNoOps.2.2.1, hNoOps.2.2.2.1, hNoOps.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · refine sessOK_le (Nat.zero_add BstartSend).le ?_
    paux_ite M, (fun _ _ => True)
    · paux_noOps M
      · es_no_ops
      · intro ρ hp _
        rcases ρ with _ | ⟨tup, r⟩
        exact exprFitsW_sendsInE h2 trivial ⟨trivial, h1,
          fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.2.2.2.2)) hEp1⟩
      · exact fun _ _ _ => trivial
    · refine sessOK_le (Nat.add_zero BstartSend).le ?_
      paux_bind M, (fun ρ y =>
        HsPost y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          let s0 := (compilePureAuxExpr M (.fst (.snd (.snd (.snd (.var .zero)))))).eval ρ
          VpMid (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1))
      · refine hHk.startSend_ok
          (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
          (.add (vpTcurNat (.fst (.snd (.snd (.snd (.var .zero)))))) (.nat 1))
          (vpΓ (.fst (.snd (.snd (.snd (.var .zero))))))
          (vpRoot (.fst (.snd (.snd (.snd (.var .zero))))))
          (.snd (.snd (.snd (.snd (.var .zero)))))
          (.fst (.snd (.snd (.snd (.var .zero)))))
          ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
          ?_
        intro ρ hp _
        rcases ρ with _ | ⟨tup, r⟩
        exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2, rfl, rfl, rfl,
          trivial, trivial, trivial,
          ⟨trivial, h1, fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.1.2.2.2.2)) hEp1⟩,
          trivial, trivial, trivial⟩
      · refine sessOK_le (Nat.zero_add 0).le ?_
        paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ x => (envHd ρ).1 = some x),
          (fun _ _ _ h => h.symm)
        · paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => trivial
          · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
        · paux_ret M; paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, trivial⟩
          · exact fun ρ hp _ => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
              exact ⟨hp.1.2.1, fun _ h => by cases h⟩
        · paux_ret M; paux_noOps M
          · es_no_ops
          · intro ρ hp _
            rcases ρ with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩
            exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
              ⟨trivial, h1, fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.1.1.1.2.2.2.2)) hEp1⟩⟩,
              trivial⟩
          · intro ρ hp _
            rcases ρ with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩
            refine ⟨hp.1.2.1, fun s1 hs1 => ?_⟩
            cases Option.some.inj hs1
            exact hp.1.2.2 γ' T' σ' ss hp.2
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret M; paux_noOps M
      · es_no_ops
      · exact fun _ _ _ => ⟨trivial, trivial⟩
      · intro ρ hp _
        rcases ρ with _ | ⟨tup, r⟩
        exact ⟨hHk.hs_mono _ hp.1.2.2.1, fun s1 hs1 => by
          cases Option.some.inj hs1; exact hHk.vpPre_mid _ hp.1.2.2.2.2⟩

/-- `vSendC` `SessOK` rule advancing `HsPre → HsPost` and `VpPre → VpPost`. -/
theorem vSendC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ} (hHk : SendHooksStepSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)} (hE : Expr OO Γ hsT)
    (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (sE : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (mE : Expr OO Γ (.base .msg)) (pairE : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ (.opt (.base .ccoins))) {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M sE).eval ρ) ∧
      MsgOK ((compilePureAuxExpr M mE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M sE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M mE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pairE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ)
    (hNoOps : ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) sE ∧
      ExprOps (fun _ => False) mE ∧ ExprOps (fun _ => False) pairE ∧
      ExprOps (fun _ => False) rE) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vSendC hk hE ctxE pE sE mE pairE rE)))
      (fun _ y => HsPost y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
      (BstartSend + max BdefE BfsSend) := by
  dsimp only [vSendC]
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup =>
    AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    HsPre tup.1 ∧ CtxOK tup.2.1 ∧ VpPre tup.2.2.2.1 ∧ MsgOK tup.2.2.2.2.1)
  · paux_ret M; paux_noOps M
    · exact ⟨hNoOps.1, hNoOps.2.1, hNoOps.2.2.1, hNoOps.2.2.2.1,
        hNoOps.2.2.2.2.1, hNoOps.2.2.2.2.2.1, hNoOps.2.2.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · paux_bind M, (fun _ y => HsPost y.2 ∧ ∀ s1, y.1 = some s1 → VpMid s1)
    · exact vSendStep1C_step_sessOK M hk hHk h2 hEp1
        (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
        (.fst (.snd (.snd (.snd (.var .zero)))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨tup, r⟩
          exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
            trivial, trivial, trivial, trivial, trivial⟩)
        ⟨trivial, trivial, trivial, trivial, trivial⟩
    · refine sessOK_le (Nat.zero_add _).le ?_
      paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ s1 => (envHd ρ).1 = some s1),
        (fun _ _ _ h => h.symm)
      · paux_noOps M
        · es_no_ops
        · exact fun _ _ _ => trivial
        · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
      · refine sessOK_le (Nat.zero_le _) ?_
        paux_ret M; paux_noOps M
        · es_no_ops
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact ⟨hp.1.2.1, fun _ _ h => by cases h⟩
      · refine sessOK_le (Nat.zero_add _).le ?_
        paux_caseOpt M, (fun ρ o => o = (envHd ρ).2.2.1),
          (fun ρ v => (envHd ρ).2.2.1 = some v), (fun _ _ _ h => h.symm)
        · paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => trivial
          · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
        · paux_ret M
          refine (liftReE_pair (liftReE_some (liftReE_pair (liftReE_var _ (mapVarAux M.fSort auxT .zero))
              (liftReE_pair (liftReE_pair
                  (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
                    (liftReE_var _ (mapVarAux M.fSort auxT .zero))))))))
                  (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
                    (liftReE_var _ (mapVarAux M.fSort auxT .zero)))))))))
                (pureAux_op M CKAOp.defaultE (a := .unit) (OuterDFPrngLiftE.liftReE_unit _)
                  (fun ρ _ hp _ => by
                    rcases ρ with _ | ⟨s1, _ | ⟨step, _ | ⟨tup, r⟩⟩⟩
                    exact hp.1.1.1.2.1)
                  hHk.defaultE_ok))))
            (liftReE_snd (liftReE_var _ (mapVarAux M.fSort auxT (.succ .zero))))).conseq
            (fun _ h => h) ?_ (by omega)
          intro ρ y hp hy
          rcases ρ with _ | ⟨s1, _ | ⟨step, _ | ⟨tup, r⟩⟩⟩
          have hMid : VpMid s1 := hp.1.1.2.2 s1 hp.1.2
          refine ⟨by rcases hy.2 with ⟨p2, hp2, hy2⟩; rw [hy2, hp2]; exact hp.1.1.2.1, fun st' hc hEq => ?_⟩
          rcases hy.1 with ⟨⟨s1', ⟨tNat, tCur⟩, ct⟩,
            ⟨hs1', ⟨⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htNatEq⟩,
                   ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htCurEq⟩⟩,
             _, _, hctPost⟩, hSome⟩
          dsimp only at hs1' htNatEq htCurEq
          cases Option.some.inj (hEq.symm.trans hSome)
          rw [hs1', htNatEq, htCurEq]
          exact ⟨hHk.vpMid_post _ hMid, hctPost _ (hHk.vpMid_tcur _ hMid) _⟩
        · refine sessOK_le (show BfsSend + 0 ≤ max BdefE BfsSend by omega) ?_
          paux_bind M, (fun ρ y =>
            HsPost y.2 ∧
            ∀ v' ct, y.1 = some (v', ct) →
              let s1 := (compilePureAuxExpr M (.var (.succ .zero))).eval ρ
              VpPost (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
              CtOK ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct))
          · refine hHk.fsSend_ok
              (.snd (.var (.succ (.succ .zero))))
              (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
              (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
              (vpTcurNat (.var (.succ .zero)))
              (.var .zero)
              (.pair (vpTcurNat (.var (.succ .zero))) (vpTcur (.var (.succ .zero))))
              (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))))
              (.var (.succ .zero))
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops,
                by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
              ?_
            intro ρ hp _
            rcases ρ with _ | ⟨v, _ | ⟨s1, _ | ⟨step, _ | ⟨tup, r⟩⟩⟩⟩
            exact ⟨hp.1.1.1.2.1, hp.1.1.2.1, hp.1.1.1.2.2.2.1,
              hp.1.1.2.2 s1 hp.1.2, hp.2, rfl, rfl, hp.1.1.1.2.2.2.2.2,
              trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩
          · refine sessOK_le (Nat.zero_add 0).le ?_
            paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ vc => (envHd ρ).1 = some vc),
              (fun _ _ _ h => h.symm)
            · paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial⟩
              · exact fun ρ hp _ => by
                  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                  exact ⟨hp.1.2.1, fun _ _ h => by cases h⟩
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩,
                  trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
                  ⟨trivial, trivial⟩, trivial⟩, trivial⟩
              · intro ρ hp _
                rcases ρ with _ | ⟨⟨v', ct⟩, _ | ⟨res2, _ | ⟨v, _ |
                  ⟨s1, _ | ⟨step, _ | ⟨tup, r⟩⟩⟩⟩⟩⟩
                refine ⟨hp.1.2.1, fun st' hc hEq => ?_⟩
                cases Option.some.inj hEq
                exact hp.1.2.2 v' ct hp.2


/-- Lift a 1-point `SendHooksSOK` (`HsOK → HsOK`) to a 2-point `SendHooksStepSOK`. -/
theorem SendHooksSOK.toStep {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    {M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT} {γvT svT ssvT rsvT hsT : Ty SrcS}
    {hk : HooksC OO I₁ γvT svT ssvT rsvT hsT} {AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ} (h : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE) :
    SendHooksStepSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE where
  hs_mono _ hh := hh
  vpPre_mid := h.vpPre_mid
  vpMid_post := h.vpMid_post
  vpPre_tcur := h.vpPre_tcur
  vpMid_tcur := h.vpMid_tcur
  startSend_ok := by
    intro _ hE ctxE pE tE γvE σE rE s0E _ hNo hPre
    exact h.startSend_ok hE ctxE pE tE γvE σE rE s0E hNo (fun ρ hp hρ => by
      have x := hPre ρ hp hρ
      exact ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩)
  fsSend_ok := h.fsSend_ok
  defaultE_ok := h.defaultE_ok

/-- **`SessOK` for `vSendStep1C hk`** (`VpPre → VpMid`). -/
theorem vSendStep1C_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ} (hHk : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)} (hE : Expr OO Γ hsT)
    (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool)
    (sE : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    (rE : Expr OO Γ (.opt (.base .ccoins))) {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M sE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M sE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ)
    (hNoOps : ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) sE ∧
      ExprOps (fun _ => False) rE) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vSendStep1C hk hE ctxE pE sE rE)))
      (fun _ y => HsOK y.2 ∧ ∀ s1, y.1 = some s1 → VpMid s1)
      BstartSend :=
  vSendStep1C_step_sessOK M hk hHk.toStep h2 hEp1 hE ctxE pE sE rE hPre hNoOps

/-- **`SessOK` for `vSendC hk`** (`VpPre → VpPost`, establishing `CtOK` on returned ciphertexts!). -/
theorem vSendC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK}
    {epCap BstartSend BfsSend BdefE : ℕ} (hHk : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)} (hE : Expr OO Γ hsT)
    (ctxE : Expr OO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool)
    (sE : Expr OO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
    (mE : Expr OO Γ (.base .msg)) (pairE : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ (.opt (.base .ccoins))) {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
      CtxOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
      VpPre ((compilePureAuxExpr M sE).eval ρ) ∧
      MsgOK ((compilePureAuxExpr M mE).eval ρ) ∧
      exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M sE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M mE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M pairE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M rE) ρ)
    (hNoOps : ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
      ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) sE ∧
      ExprOps (fun _ => False) mE ∧ ExprOps (fun _ => False) pairE ∧
      ExprOps (fun _ => False) rE) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vSendC hk hE ctxE pE sE mE pairE rE)))
      (fun _ y => HsOK y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
      (BstartSend + max BdefE BfsSend) :=
  vSendC_step_sessOK M hk hHk.toStep h2 hEp1 hE ctxE pE sE mE pairE rE hPre hNoOps

/-! ## §4. Full Engine Send & Corrupt Handlers (`transmitEC*`, `challEC`, `corrEC*`) -/

/-- **`SessOK` for `transmitEC hk L Δ qep π`** (covers `#54`–`#59` with `leakDoomE`):
preserves `GsOK epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK` and `HsOK`, and guarantees
`CtOK` on every returned ciphertext! -/
theorem transmitEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used BstartSend BfsSend BdefE : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
      HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
      MsgOK ((compilePureAuxExpr M argE).eval ρ).2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M esE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M argE) ρ)
    (hNoOps : ExprOps (fun _ => False) esE ∧ ExprOps (fun _ => False) argE) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (transmitEC hk L Δ qep π esE argE)))
      (fun _ y =>
        (∀ hc, y.1 = some hc → CtOK hc) ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1)
      (BstartSend + max BdefE BfsSend) := by
  have h1 : Fits w 1 := fits_mono (by omega) hFit.fit2
  have hL : Fits w L := fits_mono (by omega) hFit.fitL1
  have hQepFit : Fits w qep := fits_mono (by omega) hFit.fitQep1
  have hEp1 : Fits w (epCap + 1) := fits_mono (by omega) hFit.fitEpDelta
  have hEpD : Fits w (epCap + Δ) := fits_mono (by omega) hFit.fitEpDelta
  have hU1 : Fits w (used + 1) := fits_mono (by omega) hFit.fitUsed1
  have hU2 : Fits w (used + 2) := fits_mono (by omega) hFit.fitUsed1
  have hIdx1 : Fits w (idxCap + 1) := fits_mono (by omega) hFit.fitIdx1
  have hPiFit : Fits w π.tStar := fits_mono (by omega) hFit.fitTStar
  have hMono0 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega)
      (fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv))
  dsimp only [transmitEC]
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup =>
    AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
    HsOK tup.1.2.1 ∧ MsgOK tup.2.2.1)
  · paux_ret M; paux_noOps M
    · exact hNoOps
    · exact fun ρ hp hρ => ⟨(hPre ρ hp hρ).2.2.2.2.1, (hPre ρ hp hρ).2.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · refine sessOK_le (Nat.zero_add _).le ?_
    paux_ite M, (fun _ _ => True)
    · paux_noOps M
      · exact ⟨trivial, trivial, trivial⟩
      · exact fun _ _ _ => exprFitsW_orE trivial trivial
      · exact fun _ _ _ => trivial
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret M; paux_noOps M
      · es_no_ops
      · exact fun _ _ _ => ⟨trivial, trivial⟩
      · exact fun ρ hp _ => by
          rcases ρ with _ | ⟨tup, r⟩
          exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.2.2.1, hp.1.2.2.2.1⟩
    · refine sessOK_le (Nat.zero_add _).le ?_
      paux_caseOpt M,
        (fun ρ o => ∀ s1, o = some s1 → GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1 ∧
          s1.1 = (envHd ρ).1.1.1),
        (fun ρ s1 =>
          GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1 ∧
          s1.1 = (envHd ρ).1.1.1),
        (fun _ _ _ h => h _ rfl)
      · paux_noOps M
        · exact exprOps_false_cEpMgmtE Δ qep trivial trivial (by es_no_ops)
        · intro ρ hp _
          exact exprFitsW_cEpMgmtE M Δ qep _ _ _ ρ trivial trivial (exprFitsW_isSomeE trivial)
            (by rcases ρ with _ | ⟨tup, r⟩; exact hp.1.2.2.1)
            hFit.fit2 hQepFit hEp1 hEpD hU1
        · intro ρ hp _ s1 hs1
          have h := gsOK_cEpMgmtE M Δ qep hQep (esG (.fst .v0)) (.fst (.snd .v0))
            (isSomeE (.snd (.snd (.snd .v0)))) ρ
            (by rcases ρ with _ | ⟨tup, r⟩; exact hp.1.2.2.1) s1 hs1
          exact ⟨h.1, by rcases ρ with _ | ⟨tup, r⟩; exact h.2⟩
      · refine sessOK_le (Nat.zero_le _) ?_
        paux_ret M; paux_noOps M
        · es_no_ops
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by
            rcases ρ with _ | ⟨tup, r⟩
            exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.2.2.1, hp.1.1.2.2.2.1⟩
      · refine sessOK_le (Nat.zero_add _).le ?_
        paux_ite M, (fun _ _ => True)
        · paux_noOps M
          · exact exprOps_false_leakDoomE L π trivial trivial
          · exact fun ρ _ _ => exprFitsW_leakDoomE M L π _ _ ρ hL hPiFit hPiTL trivial trivial
          · exact fun _ _ _ => trivial
        · refine sessOK_le (Nat.zero_le _) ?_
          paux_ret M; paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
          · exact fun ρ hp _ => by
              rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
              exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1⟩
        · refine sessOK_le (Nat.add_zero _).le ?_
          paux_bind M, (fun _ y => HsOK y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
          · refine vSendC_sessOK M hk hHk hFit.fit2 hEp1
              (esH (.fst (.var (.succ .zero))))
              (.var .zero)
              (.fst (.snd (.var (.succ .zero))))
              (pGet (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero)))))
              (.fst (.snd (.snd (.var (.succ .zero)))))
              .none
              (.snd (.snd (.snd (.var (.succ .zero)))))
              ?_
              ⟨trivial, trivial, trivial, by es_no_ops, trivial, trivial, trivial⟩
            intro ρ hp _
            rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
            exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2.2.1, hp.1.2.1, hp.1.2.1.vpP tup.2.1, hp.1.1.1.2.2.2.2,
              trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
              trivial, trivial, trivial⟩
          · refine sessOK_le (Nat.zero_add 0).le ?_
            paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ sc => (envHd ρ).1 = some sc),
              (fun _ _ _ h => h.symm)
            · paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩
              · exact fun ρ hp _ => by
                  rcases ρ with _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩
                  exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.2.2.1, hp.1.2.1⟩
            · paux_ret M; paux_noOps M
              · exact ⟨trivial, exprOps_false_cRecordE L Δ trivial trivial trivial (by es_no_ops) trivial,
                  trivial, trivial⟩
              · intro ρ hp _
                refine ⟨trivial, exprFitsW_cRecordE (idxCap := idxCap) (maxAccCap := maxAccCap)
                    (VpOK := VpPre) (RecOK := RecOK) M L Δ _ _ _ _ _ ρ trivial trivial trivial
                    ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1, ?_⟩⟩,
                      trivial, trivial⟩
                    trivial ?_ hEpD hU2,
                  trivial, trivial⟩
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact fits_mono (Nat.succ_le_succ (hp.1.1.1.2.1.idxP tup.2.1)) hIdx1
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact hp.1.1.1.2.1
              · intro ρ hp _
                refine ⟨?_, gsOK_cRecordE M L Δ _ _ _ _ _ ρ ?_ (fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv))
                  (Nat.le_succ _) ?_ ?_ ?_ ?_ ?_, ?_⟩
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  intro hc' hEq; cases Option.some.inj hEq; exact (hp.1.2.2 st' hc hp.2).2
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact hp.1.1.1.2.1
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact (hp.1.2.2 st' hc hp.2).1
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact hRec tup.2.1 _ _ tup.2.2.1 hc (hp.1.1.1.2.1.epP tup.2.1)
                    (Nat.succ_le_succ (hp.1.1.1.2.1.idxP tup.2.1))
                    hp.1.1.1.1.1.2.2.2.2 (hp.1.2.2 st' hc hp.2).2
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact hp.1.1.1.2.1.epP tup.2.1
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact Nat.succ_le_succ (hp.1.1.1.2.1.idxP tup.2.1)
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact Nat.le_trans (Nat.succ_le_succ (hp.1.1.1.2.1.idxP tup.2.1)) hIdxMa
                · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                  exact hp.1.2.1

/-- **`SessOK` for `challEC hk L Δ qep cfg π`** (`#54`–`#56` challenge arm) with `ExprOps` guards on
`bE, m0E, m1E` in `hChallMsg` so `cfg.challMsgE` (`Expr.ite bE m1E m0E` under `modeCfgEC`) is
provably op-free on op-free arguments. -/
theorem challEC_sessOK_fixed {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO) {AuxOK HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used BstartSend BfsSend BdefE BchOK : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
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
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
      HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
      MsgOK ((compilePureAuxExpr M argE).eval ρ).2.1 ∧
      MsgOK ((compilePureAuxExpr M argE).eval ρ).2.2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M esE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M argE) ρ)
    (hNoOps : ExprOps (fun _ => False) esE ∧ ExprOps (fun _ => False) argE) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (challEC hk L Δ qep cfg π esE argE)))
      (fun _ y =>
        (∀ hc, y.1 = some hc → CtOK hc) ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1)
      (BchOK + (BstartSend + max BdefE BfsSend)) := by
  have h1 : Fits w 1 := lt_of_le_of_lt (by omega) hFit.fit2
  have hL : Fits w L := lt_of_le_of_lt (by omega) hFit.fitL1
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hFit.fitEpDelta
  have hQepFit : Fits w qep := lt_of_le_of_lt (by omega) hFit.fitQep1
  have hEp1 : Fits w (epCap + 1) := lt_of_le_of_lt (by omega) hFit.fitEpDelta
  have hEpD : Fits w (epCap + Δ) := lt_of_le_of_lt (by omega) hFit.fitEpDelta
  have hU1 : Fits w (used + 1) := lt_of_le_of_lt (by omega) hFit.fitUsed1
  have hU2 : Fits w (used + 2) := lt_of_le_of_lt (by omega) hFit.fitUsed1
  have hIdx1 : Fits w (idxCap + 1) := lt_of_le_of_lt (by omega) hFit.fitIdx1
  have hPiFit : Fits w π.tStar := lt_of_le_of_lt (by omega) hFit.fitTStar
  have hMono0 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega)
      (fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv))
  dsimp only [challEC]
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup =>
    AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
    HsOK tup.1.2.1 ∧ MsgOK tup.2.2.1 ∧ MsgOK tup.2.2.2.1)
  · paux_ret M; paux_noOps M
    · exact hNoOps
    · exact fun ρ hp hρ => ⟨(hPre ρ hp hρ).2.2.2.2.2.1, (hPre ρ hp hρ).2.2.2.2.2.2⟩
    · intro ρ hp hρ
      have h := hPre ρ hp hρ
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · refine sessOK_le (Nat.zero_add _).le ?_
    paux_ite M, (fun _ _ => True)
    · paux_noOps M
      · exact ⟨trivial, trivial, trivial⟩
      · exact fun _ _ _ => exprFitsW_orE trivial trivial
      · exact fun _ _ _ => trivial
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret M; paux_noOps M
      · es_no_ops
      · exact fun _ _ _ => ⟨trivial, trivial⟩
      · exact fun ρ hp _ => by
          rcases ρ with _ | ⟨tup, r⟩
          exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.2.2.1, hp.1.2.2.2.1⟩
    · refine sessOK_le (Nat.zero_add _).le ?_
      paux_caseOpt M,
        (fun ρ o => ∀ s1, o = some s1 → GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1 ∧
          s1.1 = (envHd ρ).1.1.1),
        (fun ρ s1 =>
          GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1 ∧
          s1.1 = (envHd ρ).1.1.1),
        (fun _ _ _ h => h _ rfl)
      · paux_noOps M
        · exact exprOps_false_cEpMgmtE Δ qep trivial trivial (by es_no_ops)
        · intro ρ hp _
          exact exprFitsW_cEpMgmtE M Δ qep _ _ _ ρ trivial trivial (exprFitsW_isSomeE trivial)
            (by rcases ρ with _ | ⟨tup, r⟩; exact hp.1.2.2.1)
            hFit.fit2 hQepFit hEp1 hEpD hU1
        · intro ρ hp _ s1 hs1
          have h := gsOK_cEpMgmtE M Δ qep hQep (esG (.fst .v0)) (.fst (.snd .v0))
            (isSomeE (.snd (.snd (.snd (.snd .v0))))) ρ
            (by rcases ρ with _ | ⟨tup, r⟩; exact hp.1.2.2.1) s1 hs1
          exact ⟨h.1, by rcases ρ with _ | ⟨tup, r⟩; exact h.2⟩
      · refine sessOK_le (Nat.zero_le _) ?_
        paux_ret M; paux_noOps M
        · es_no_ops
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by
            rcases ρ with _ | ⟨tup, r⟩
            exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.2.2.1, hp.1.1.2.2.2.1⟩
      · paux_ite M, (fun _ _ => True)
        · refine sessOK_le (Nat.zero_add BchOK).le (liftReE_ite (Qc := fun _ _ => True) ?_ ?_ ?_)
          · paux_noOps M
            · es_no_ops
            · intro ρ hp _
              rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
              exact ⟨⟨trivial, trivial⟩,
                OuterDFEnginePureSOK.exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
                  fun x hx =>
                    ⟨hΔ, lt_of_le_of_lt (Nat.add_le_add_right (hp.2.1.tL_le x hx) Δ) hEpD⟩⟩
            · exact fun _ _ _ => trivial
          · exact sessOK_le (Nat.zero_le BchOK)
              ((liftReE_bool _ true) <~T le_rfl)
          · refine SessOK.conseq (OuterDFPrngLiftE.liftReE_not (Qa := fun _ _ => True) ?_)
              (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            exact hChallOK (pGet (cGsEpoch (.var .zero)) (.fst (.snd (.var (.succ .zero)))))
              (by es_no_ops) (fun _ _ _ => exprFitsW_pGet trivial trivial)
        · refine sessOK_le (Nat.zero_le _) ?_
          paux_ret M; paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, trivial⟩
          · exact fun ρ hp _ => by
              rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
              exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1⟩
        · refine sessOK_le (Nat.zero_add _).le ?_
          paux_ite M, (fun _ _ => True)
          · paux_noOps M
            · exact exprOps_false_leakDoomE L π trivial trivial
            · exact fun ρ _ _ => exprFitsW_leakDoomE M L π _ _ ρ hL hPiFit hPiTL trivial trivial
            · exact fun _ _ _ => trivial
          · refine sessOK_le (Nat.zero_le _) ?_
            paux_ret M; paux_noOps M
            · es_no_ops
            · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
            · exact fun ρ hp _ => by
                rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
                exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1⟩
          · let vpT0 := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
              γvT svT ssvT rsvT
            let hcT0 := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
            let Γ₁ : List (Ty SrcS) :=
              cGsTy vpT0 ::
              .prod (esTy vpT0 hsT)
                (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))) :: Γ
            let Γ₂ : List (Ty SrcS) := .prod vpT0 hcT0 :: .prod (.opt (.prod vpT0 hcT0)) hsT :: Γ₁
            have hMsgSpec := hChallMsg (Γ' := Γ₁) (pGet (cGsEpoch (.var .zero)) (.fst (.snd (.var (.succ .zero)))))
              (cGsB (esG (.fst (.var (.succ .zero)))))
              (.fst (.snd (.snd (.var (.succ .zero)))))
              (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
              (by es_no_ops) (by es_no_ops) trivial trivial
            have hMsgSpec2 := hChallMsg (Γ' := Γ₂)
              (pGet (cGsEpoch (.var (.succ (.succ .zero)))) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
              (cGsB (esG (.fst (.var (.succ (.succ (.succ .zero)))))))
              (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
              (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))
              (by es_no_ops) (by es_no_ops) trivial trivial
            refine sessOK_le (Nat.add_zero _).le ?_
            paux_bind M,
              (fun _ y => HsOK y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
            · refine vSendC_sessOK M hk hHk hFit.fit2 hEp1
                (esH (.fst (.var (.succ .zero))))
                (.var .zero)
                (.fst (.snd (.var (.succ .zero))))
                (pGet (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero)))))
                (cfg.challMsgE (pGet (cGsEpoch (.var .zero)) (.fst (.snd (.var (.succ .zero)))))
                  (cGsB (esG (.fst (.var (.succ .zero)))))
                  (.fst (.snd (.snd (.var (.succ .zero)))))
                  (.fst (.snd (.snd (.snd (.var (.succ .zero)))))))
                (.some (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
                  (.fst (.snd (.snd (.snd (.var (.succ .zero))))))))
                (.snd (.snd (.snd (.snd (.var (.succ .zero))))))
                ?_
                ⟨trivial, trivial, trivial, by es_no_ops, hMsgSpec.1, ⟨trivial, trivial⟩, trivial⟩
              intro ρ hp _
              rcases ρ with _ | ⟨s1, _ | ⟨tup, r⟩⟩
              exact ⟨hp.1.1.1.1.2.1, hp.1.1.1.1.2.2.2.1, hp.1.1.2.1, hp.1.1.2.1.vpP tup.2.1,
                hMsgSpec.2.2 _ hp.1.1.1.1.2.2.2.2.1 hp.1.1.1.1.2.2.2.2.2,
                trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
                hMsgSpec.2.1 _ trivial trivial trivial, ⟨trivial, trivial⟩, trivial⟩
            · refine sessOK_le (Nat.zero_add 0).le ?_
              paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ sc => (envHd ρ).1 = some sc),
                (fun _ _ _ h => h.symm)
              · paux_noOps M
                · es_no_ops
                · exact fun _ _ _ => trivial
                · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
              · paux_ret M; paux_noOps M
                · es_no_ops
                · exact fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩
                · exact fun ρ hp _ => by
                    rcases ρ with _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩
                    exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.2.2.1, hp.1.2.1⟩
              · paux_ret M; paux_noOps M
                · exact ⟨trivial, exprOps_false_cRecordE L Δ trivial trivial trivial
                      ⟨by es_no_ops, hMsgSpec2.1, trivial⟩ trivial,
                    trivial, trivial⟩
                · intro ρ hp _
                  refine ⟨trivial, exprFitsW_cRecordE (idxCap := idxCap) (maxAccCap := maxAccCap)
                      (VpOK := VpPre) (RecOK := RecOK) M L Δ _ _ _ _ _ ρ trivial trivial trivial
                      ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1, ?_⟩⟩,
                        hMsgSpec2.2.1 _ trivial trivial trivial, trivial⟩
                      trivial ?_ hEpD hU2,
                    trivial, trivial⟩
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact lt_of_le_of_lt (Nat.succ_le_succ (hp.1.1.1.1.2.1.idxP tup.2.1)) hIdx1
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact hp.1.1.1.1.2.1
                · intro ρ hp _
                  refine ⟨?_, gsOK_cRecordE M L Δ _ _ _ _ _ ρ ?_
                    (fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv))
                    (Nat.le_succ _) ?_ ?_ ?_ ?_ ?_, ?_⟩
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    intro hc' hEq; cases Option.some.inj hEq; exact (hp.1.2.2 st' hc hp.2).2
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact hp.1.1.1.1.2.1
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact (hp.1.2.2 st' hc hp.2).1
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    let ρ' : Env (mapCtx M.fSort auxT
                      (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)
                        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) ::
                       .prod (.opt (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)
                        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))) hsT ::
                       cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) ::
                       .prod (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT)
                        (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))) :: Γ)) :=
                      Env.cons (t := mapTy M.fSort (.prod _ _)) (st', hc)
                        (Env.cons res (Env.cons s1 (Env.cons tup r)))
                    exact hRec tup.2.1 _ _ _ hc (hp.1.1.1.1.2.1.epP tup.2.1)
                      (Nat.succ_le_succ (hp.1.1.1.1.2.1.idxP tup.2.1))
                      (hMsgSpec2.2.2 ρ' hp.1.1.1.1.1.1.2.2.2.2.1 hp.1.1.1.1.1.1.2.2.2.2.2)
                      (hp.1.2.2 st' hc hp.2).2
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact hp.1.1.1.1.2.1.epP tup.2.1
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact Nat.succ_le_succ (hp.1.1.1.1.2.1.idxP tup.2.1)
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact Nat.le_trans (Nat.succ_le_succ (hp.1.1.1.1.2.1.idxP tup.2.1)) hIdxMa
                  · rcases ρ with _ | ⟨⟨st', hc⟩, _ | ⟨res, _ | ⟨s1, _ | ⟨tup, r⟩⟩⟩⟩
                    exact hp.1.2.1

/-- **`SessOK` for `challEC hk L Δ qep cfg π`** (`#54`–`#59` challenge arm). -/
theorem challEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO) {AuxOK HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used BstartSend BfsSend BdefE BchOK : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hChallOK : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ) →
      SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (cfg.challOKE tE)))
        (fun _ _ => True) BchOK)
    (hChallMsg : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) (bE : Expr OO Γ' .bool)
      (m0E m1E : Expr OO Γ' (.base .msg)),
      ExprOps (fun _ => False) (cfg.challMsgE tE bE m0E m1E) ∧
      (∀ ρ, exprFitsW w enc (compilePureAuxExpr M bE) ρ → exprFitsW w enc (compilePureAuxExpr M m0E) ρ →
        exprFitsW w enc (compilePureAuxExpr M m1E) ρ →
        exprFitsW w enc (compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)) ρ) ∧
      (∀ ρ, MsgOK ((compilePureAuxExpr M m0E).eval ρ) → MsgOK ((compilePureAuxExpr M m1E).eval ρ) →
        MsgOK ((compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)).eval ρ)))
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
      HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
      MsgOK ((compilePureAuxExpr M argE).eval ρ).2.1 ∧
      MsgOK ((compilePureAuxExpr M argE).eval ρ).2.2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M esE) ρ ∧
      exprFitsW w enc (compilePureAuxExpr M argE) ρ)
    (hNoOps : ExprOps (fun _ => False) esE ∧ ExprOps (fun _ => False) argE) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (challEC hk L Δ qep cfg π esE argE)))
      (fun _ y =>
        (∀ hc, y.1 = some hc → CtOK hc) ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1)
      (BchOK + (BstartSend + max BdefE BfsSend)) :=
  challEC_sessOK_fixed M hk cfg π hFit hTStarPi hPiTL hQep hIdxMa hRec hHk hChallOK
    (fun tE bE m0E m1E _ _ _ _ => hChallMsg tE bE m0E m1E) esE argE hPre hNoOps

local macro "prove_corrEC" M:term "," Γ:term "," auxT:term "," L:term "," used:term "," π:term "," epCap:term "," idxCap:term "," maxAccCap:term "," AuxOK:term "," HsOK:term "," VpOK:term "," RecOK:term "," PsOK:term "," hFit:term "," hPiTL:term "," hNoOps:term "," hPre:term "," hReveal:term "," allowNo:term "," allowFit:term "," afterNo:term "," afterFit:term "," afterGs:term : tactic =>
  `(tactic| (
    have hL : Fits _ $L := fits_mono (by omega) ($hFit).fitL1
    have hU1 : Fits _ ($used + 1) := fits_mono (by omega) ($hFit).fitUsed1
    have hPiFit : Fits _ ($π).tStar := fits_mono (by omega) ($hFit).fitTStar
    have hMono0 : ∀ s, GsOK ($M).fSort $epCap $idxCap $maxAccCap $used $VpOK $RecOK s →
        GsOK ($M).fSort $epCap $idxCap $maxAccCap ($used + 1) $VpOK $RecOK s :=
      fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h)
    refine sessOK_le (Nat.zero_add _).le ?_
    paux_bind $M, (fun ρ tup =>
      $AuxOK (ρ.get (auxVar ($M).fSort $auxT $Γ)) ∧
      GsOK ($M).fSort $epCap $idxCap $maxAccCap $used $VpOK $RecOK tup.1.1 ∧ $HsOK tup.1.2.1)
    · paux_ret $M; paux_noOps $M
      · exact $hNoOps
      · exact fun ρ hp hρ => ⟨($hPre ρ hp hρ).2.2.2.1, ($hPre ρ hp hρ).2.2.2.2⟩
      · exact fun ρ hp hρ => ⟨($hPre ρ hp hρ).1, ($hPre ρ hp hρ).2.1, ($hPre ρ hp hρ).2.2.1⟩
    · refine sessOK_le (Nat.zero_add _).le ?_
      paux_ite $M, (fun _ _ => True)
      · paux_noOps $M
        · exact ⟨trivial, trivial, trivial, trivial, $allowNo⟩
        · exact fun ρ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial ($allowFit hL _ _ ρ trivial trivial))
        · exact fun _ _ _ => trivial
      · refine sessOK_le (Nat.zero_le _) ?_
        paux_ret $M; paux_noOps $M
        · es_no_ops
        · exact fun _ _ _ => ⟨trivial, trivial⟩
        · exact fun ρ hp _ => by rcases ρ with _ | ⟨tup, r⟩; exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.2.2.1, hp.1.2.2.2⟩
      · refine sessOK_le (Nat.zero_add _).le ?_
        paux_ite $M, (fun _ _ => True)
        · paux_noOps $M
          · exact ⟨exprOps_false_leakDoomE $L $π trivial ($afterNo), trivial, exprOps_false_corrDoomE $π trivial trivial⟩
          · intro ρ hp _
            exact exprFitsW_orE
              (exprFitsW_leakDoomE $M $L $π _ _ ρ hL hPiFit $hPiTL trivial
                ($afterFit hL hU1 _ _ ρ (by rcases ρ with _ | ⟨tup, r⟩; exact hp.1.2.2.1) trivial trivial))
              (exprFitsW_corrDoomE $M $π _ _ ρ hPiFit $hPiTL trivial trivial)
          · exact fun _ _ _ => trivial
        · refine sessOK_le (Nat.zero_le _) ?_
          paux_ret $M; paux_noOps $M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
          · exact fun ρ hp _ => by rcases ρ with _ | ⟨tup, r⟩; exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.2.2.1, hp.1.1.2.2.2⟩
        · refine sessOK_le (Nat.add_zero _).le ?_
          paux_bind $M, (fun _ y => $HsOK y.2 ∧ ∀ ps, y.1 = some ps → $PsOK ps)
          · refine $hReveal (esH (.fst (.var .zero))) (esG (.fst (.var .zero))) (.snd (.var .zero))
              (pGet (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero)))
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩ ?_
            intro ρ hp _; rcases ρ with _ | ⟨tup, r⟩
            exact ⟨hp.1.1.2.1, hp.1.1.2.2.2, hp.1.1.2.2.1, hp.1.1.2.2.1.vpP tup.2, trivial, trivial, trivial, exprFitsW_pGet trivial trivial⟩
          · refine sessOK_le (Nat.zero_add 0).le ?_
            paux_caseOpt $M, (fun ρ o => o = (envHd ρ).1), (fun ρ ps => (envHd ρ).1 = some ps), (fun _ _ _ h => h.symm)
            · paux_noOps $M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
            · paux_ret $M; paux_noOps $M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩
              · exact fun ρ hp _ => by rcases ρ with _ | ⟨res, _ | ⟨tup, r⟩⟩; exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.2.2.1, hp.1.2.1⟩
            · paux_ret $M; paux_noOps $M
              · exact ⟨trivial, $afterNo, trivial, trivial⟩
              · intro ρ hp _
                exact ⟨trivial, $afterFit hL hU1 _ _ ρ (by rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩; exact hp.1.1.1.1.2.2.1) trivial trivial, trivial, trivial⟩
              · intro ρ hp _
                refine ⟨?_, $afterGs _ _ ρ ?_, ?_⟩
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩; intro ps' hEq; cases Option.some.inj hEq; exact hp.1.2.2 ps hp.2
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩; exact hp.1.1.1.1.2.2.1
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨tup, r⟩⟩⟩; exact hp.1.2.1))

/-- **`SessOK` for `corrECShiftedPaper hk L l π`** (`#54/#55/#56/#58/#59` corrupt arm). -/
theorem corrECShiftedPaper_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {AuxOK : auxT.denote → Prop} {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {VpOK : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
    {PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used Breveal : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 1))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x) (hlCap : l - 1 ≤ epCap)
    (hReveal : ∀ {Γ' : List (Ty SrcS)} (hE : Expr OO Γ' hsT)
      (ctxE : Expr OO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr OO Γ' .bool)
      (vpE : Expr OO Γ' (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧ ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ →
        AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧ HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpOK ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M vpE) ρ) →
      SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    {Γ : List (Ty SrcS)}
    (esE : Expr OO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (pE : Expr OO Γ .bool) {P : Env (mapCtx M.fSort auxT Γ) → Prop} (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
      HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M esE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M pE) ρ)
    (hNoOps : ExprOps (fun _ => False) esE ∧ ExprOps (fun _ => False) pE) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (corrECShiftedPaper hk L l π esE pE)))
      (fun _ y => (∀ ps, y.1 = some ps → PsOK ps) ∧ GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK y.2.1 ∧ HsOK y.2.2.1)
      Breveal := by
  have hlFit : Fits w l := fits_mono (by omega) hFit.fitLShift
  have hEp1 : Fits w (epCap + 1) := fits_mono (by omega) hFit.fitEpDelta
  dsimp only [corrECShiftedPaper]
  prove_corrEC M, Γ, auxT, L, used, π, epCap, idxCap, maxAccCap, AuxOK, HsOK, VpOK, RecOK, PsOK, hFit, hPiTL, hNoOps, hPre, hReveal,
    exprOps_false_cCorrAllowedPaperE L trivial trivial,
    (fun hL => exprFitsW_cCorrAllowedPaperE M L hL), exprOps_false_cAfterCorrShiftedE L l trivial trivial,
    (fun hL hU1 => exprFitsW_cAfterCorrShiftedE M L l hL hlFit hEp1 hU1), gsOK_cAfterCorrShiftedE M L l hlCap

/-- **`SessOK` for `corrEC hk L π`** (unshifted engine `corrEC` with `leakDoomE`/`corrDoomE`). -/
theorem corrEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) OO (aFig8Ops) I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {AuxOK : auxT.denote → Prop} {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {VpOK : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
    {PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used Breveal : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 1))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hReveal : ∀ {Γ' : List (Ty SrcS)} (hE : Expr OO Γ' hsT)
      (ctxE : Expr OO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr OO Γ' .bool)
      (vpE : Expr OO Γ' (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧ ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ →
        AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧ HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpOK ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M vpE) ρ) →
      SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    {Γ : List (Ty SrcS)}
    (esE : Expr OO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (pE : Expr OO Γ .bool) {P : Env (mapCtx M.fSort auxT Γ) → Prop} (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
      HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
      exprFitsW w enc (compilePureAuxExpr M esE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M pE) ρ)
    (hNoOps : ExprOps (fun _ => False) esE ∧ ExprOps (fun _ => False) pE) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (corrEC hk L π esE pE)))
      (fun _ y => (∀ ps, y.1 = some ps → PsOK ps) ∧ GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK y.2.1 ∧ HsOK y.2.2.1)
      Breveal := by
  dsimp only [corrEC]
  prove_corrEC M, Γ, auxT, L, used, π, epCap, idxCap, maxAccCap, AuxOK, HsOK, VpOK, RecOK, PsOK, hFit, hPiTL, hNoOps, hPre, hReveal,
    exprOps_false_cCorrAllowedE L trivial trivial,
    (fun hL => exprFitsW_cCorrAllowedE M L hL), exprOps_false_cAfterCorrE L trivial trivial,
    (fun hL hU1 => exprFitsW_cAfterCorrE M L hL hU1), gsOK_cAfterCorrE M L

end EngineSend

/-! ## §5. `#57` (`B_cka_u`) 6-Arm `handle` Dispatcher (`redCKAAuthDFPaperBucketProgGen`) -/

section BucketHandle

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}

local notation "lRC" => liftReC C K Dh encPt encT decT lam

abbrev ckaDFQueryTy (ℓ : ℕ) (Pt : Type) : Ty (ckaSrcSig ℓ Pt) :=
  (ckaSMCodecDF (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
    (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)).Q

private theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {a : Ty S} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by
  cases ρ; rfl

private theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {a b : Ty S} (v : Var Γ a) (ρ : Env (b :: Γ)) :
    ρ.get (.succ v) = (envTl ρ).get v := by
  cases ρ; rfl

private theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {a : Ty S} (x : a.denote) (ρ : Env Γ) :
    envHd (Env.cons x ρ) = x := rfl

private theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {a : Ty S} (x : a.denote) (ρ : Env Γ) :
    envTl (Env.cons x ρ) = ρ := rfl

private theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

local macro "eval_env_proj" : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsEpoch, cGsIdx, cRecPos, posIdx, pGet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, mapVarAux, get_auxVar_cons, env_get_succ, env_get_zero,
    envHd_cons, envTl_cons])

-- Needed because 6-arm caseSum + pure-aux elaboration on redCKAAuthDFPaperBucketProgGen.handle takes ~210k heartbeats (> 200k default).
set_option maxHeartbeats 400000 in
/-- **Complete 6-arm `SessOK` dispatcher for `(redCKAAuthDFPaperBucketProgGen …).handle` (`#57`)**:
* `.tr` (`inl (inl (inl (inl x)))`): closed in-house via `vSendC_sessOK` + `gsOK_cEpMgmtE` +
  `gsOK_cRecordE`!
* `.ch` (`inl (inl (inl (inr _)))`): closed at **`0` work** (`pureAux_of_noOps`)!
* `.dl` (`inl (inl (inr x))`): delegates to `hDl` (`deliverEC`)!
* `.ij` (`inl (inr x)`): delegates to `hIj` (`injectEC`) + closes `winEp'` tracker!
* `.cr` (`inr p0`): closed in-house via `ckaRevealC` (`hReveal`) + `gsOK_cAfterCorrE`!
* `.df` (`inr x`): delegates to `hDf` (`deliverForgeEC`) + closes `winEp'` tracker! -/
theorem redCKAAuthDFPaperBucketProgGen_handle_sessOK (idOf : Party → IdentityKey)
    {B0 L B Δcka Δbucket qep maxSkip epCap idxCap maxAccCap used : ℕ} (tL : Option ℕ) (par : Bool)
    {Qquery : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (ckaDFQueryTy ℓ Pt)).denote → Prop}
    {HsOK VpPre VpMid VpPost MsgOK CtOK RecOK} {RrOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote → Prop}
    {PsOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote → Prop}
    {BstartSend BfsSend BdefE Breveal Bdl Bij Bdf : ℕ}
    (hFit : EngineWordFit w L (2 + Δcka) qep maxSkip 0 0 epCap idxCap maxAccCap (used + 2))
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap) (hVpMono : ∀ v, VpPre v → VpPost v)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hTrMsg : ∀ x, Qquery (.inl (.inl (.inl (.inl (.inl x))))) → ValFitsW w (aEnc ℓ Pt)
        (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .msg)) x.2.1 → MsgOK x.2.1)
    (hHk : SendHooksSOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (enc := aEnc ℓ Pt)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksCKABucketParPaperC B Δcka Δbucket tL par)
      (fun aux => aux = (idOf .A, idOf .B)) HsOK
      (GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hReveal : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' ckaHsTy)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy ckaVpTy))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' ckaVpTy)
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
        HsOK ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpPre ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M vpE) ρ) →
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      SessOK w (aEnc ℓ Pt) A Wd P'
        (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
            ((hooksCKABucketParPaperC B Δcka Δbucket tL par).reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (hDl : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' ckaEsTy)
      (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (.prod .bool (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
          (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
          (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
          (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))))
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      ExprOps (fun _ => False) esE → ExprOps (fun _ => False) xE →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
        HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
        Qquery (.inl (.inl (.inl (.inr ((compilePureAuxExpr M xE).eval ρ))))) ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M esE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M xE) ρ) →
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      SessOK w (aEnc ℓ Pt) A Wd P'
        (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
            (deliverEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L maxSkip
              (bucketParPaperAuthCfgEC Δbucket tL par) esE xE)))
        (fun _ y =>
          (∀ rr, y.1 = some rr → RrOK rr) ∧
          GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
          HsOK y.2.2.1) Bdl)
    (hIj : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' ckaEsTy)
      (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (.prod .bool (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
          (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
          (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
          (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))))
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      ExprOps (fun _ => False) esE → ExprOps (fun _ => False) xE →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
        HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
        Qquery (.inl (.inl (.inr ((compilePureAuxExpr M xE).eval ρ)))) ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M esE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M xE) ρ) →
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      SessOK w (aEnc ℓ Pt) A Wd P'
        (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
            (injectEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L (2 + Δcka) qep
              (bucketParPaperAuthCfgEC Δbucket tL par) esE xE)))
        (fun _ y =>
          (∀ rr, y.1 = some rr → RrOK rr) ∧
          GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
          HsOK y.2.2.1) Bij)
    (hDf : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (esE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' ckaEsTy)
      (xE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.prod .bool (.prod
          (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
            (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
            (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
            (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
          (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
            (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
            (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
            (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)))))
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      ExprOps (fun _ => False) esE → ExprOps (fun _ => False) xE →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M esE).eval ρ).1 ∧
        HsOK ((compilePureAuxExpr M esE).eval ρ).2.1 ∧
        Qquery (.inr ((compilePureAuxExpr M xE).eval ρ)) ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M esE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M xE) ρ) →
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      SessOK w (aEnc ℓ Pt) A Wd P'
        (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
            (deliverForgeEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L (2 + Δcka) qep
              (bucketParPaperAuthCfgEC Δbucket tL par) esE xE)))
        (fun _ y =>
          (∀ rr, y.1 = some rr → RrOK rr) ∧
          GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
          HsOK y.2.2.1) Bdf)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [ckaBucketEsTy, ckaDFQueryTy ℓ Pt]) → Prop}
    (hPre : ∀ ρ, P ρ → ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        [ckaBucketEsTy, ckaDFQueryTy ℓ Pt]) = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK (envHd ρ).1.1 ∧
      HsOK (envHd ρ).1.2.1 ∧
      Qquery (envHd (envTl ρ))) :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.handle))
      (fun _ y =>
        (match y.1 with
         | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → CtOK hc
         | .inl (.inl (.inl (.inl (.inr ct?)))) => ct? = none
         | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → RrOK rr
         | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → RrOK rr
         | .inl (.inr ps?) => ∀ ps, ps? = some ps → PsOK ps
         | .inr rr? => ∀ rr, rr? = some rr → RrOK rr) ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsOK y.2.1.2.1)
      (max (max (max (max (BstartSend + max BdefE BfsSend) Bdl) Bij) Breveal) Bdf) := by
  intro R M
  have h1 : Fits w 1 := fits_mono (by omega) hFit.fit2
  have hL : Fits w L := fits_mono (by omega) hFit.fitL1
  have hQepFit : Fits w qep := fits_mono (by omega) hFit.fitQep1
  have hEp1 : Fits w (epCap + 1) := fits_mono (by omega) hFit.fitEpDelta
  have hEpD : Fits w (epCap + (2 + Δcka)) := fits_mono (by omega) hFit.fitEpDelta
  have hU1 : Fits w (used + 1) := fits_mono (by omega) hFit.fitUsed1
  have hU2 : Fits w (used + 2) := fits_mono (by omega) hFit.fitUsed1
  have hIdx1 : Fits w (idxCap + 1) := fits_mono (by omega) hFit.fitIdx1
  have hMono0 : ∀ s, GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK s →
      GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono
  have hMono1 : ∀ s, GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) VpPre RecOK s →
      GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _) hVpMono
  let Bmax := max (max (max (max (BstartSend + max BdefE BfsSend) Bdl) Bij) Breveal) Bdf
  dsimp only [R, redCKAAuthDFPaperBucketProgGen]
  refine sessOK_le (Nat.zero_add Bmax).le ?_
  paux_bind M, (fun ρ tup =>
    (Qquery tup.2.2 ∧ ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        [ckaBucketEsTy, ckaDFQueryTy ℓ Pt]) = (idOf .A, idOf .B)) ∧
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
    HsOK tup.1.2.1)
  · paux_ret M; paux_noOps M
    · es_no_ops
    · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
    · intro ρ hp _
      have h := hPre ρ hp
      rcases ρ with _ | ⟨st, _ | ⟨q, r⟩⟩
      exact ⟨⟨h.2.2.2, h.1⟩, h.2.1, h.2.2.1⟩
  · refine sessOK_le (Nat.zero_add Bmax).le ?_
    paux_caseSum M, (fun _ q0 => Qquery q0), (fun _ qb => Qquery (.inl qb)),
      (fun _ xdf => Qquery (.inr xdf)),
      (fun _ _ _ h => h), (fun _ _ _ h => h)
    · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
      intro ρ hp _; rcases ρ with _ | ⟨tup, r⟩; exact hp.2.1.1
    · -- `.inl qBase`: 5 base SM queries
      refine sessOK_le (Nat.zero_add Bmax).le ?_
      paux_caseSum M, (fun _ qb => Qquery (.inl qb)), (fun _ q4 => Qquery (.inl (.inl q4))),
        (fun _ p0 => Qquery (.inl (.inr p0))),
        (fun _ _ _ h => h), (fun _ _ _ h => h)
      · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
        intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
      · -- `.inl (.inl | .inr ij)`
        refine sessOK_le (Nat.zero_add Bmax).le ?_
        paux_caseSum M, (fun _ q4 => Qquery (.inl (.inl q4))),
          (fun _ q3 => Qquery (.inl (.inl (.inl q3)))),
          (fun _ xij => Qquery (.inl (.inl (.inr xij)))),
          (fun _ _ _ h => h), (fun _ _ _ h => h)
        · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
          intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
        · -- `.inl (.inl (.inl | .inr dl))`
          refine sessOK_le (Nat.zero_add Bmax).le ?_
          paux_caseSum M, (fun _ q3 => Qquery (.inl (.inl (.inl q3)))),
            (fun _ q2 => Qquery (.inl (.inl (.inl (.inl q2))))),
            (fun _ xdl => Qquery (.inl (.inl (.inl (.inr xdl))))),
            (fun _ _ _ h => h), (fun _ _ _ h => h)
          · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
            intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
          · -- `.tr` | `.ch`
            refine sessOK_le (Nat.zero_add Bmax).le ?_
            paux_caseSum M, (fun _ q2 => Qquery (.inl (.inl (.inl (.inl q2))))),
              (fun _ xtr => Qquery (.inl (.inl (.inl (.inl (.inl xtr)))))),
              (fun _ xch => Qquery (.inl (.inl (.inl (.inl (.inr xch)))))),
              (fun _ _ _ h => h), (fun _ _ _ h => h)
            · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
              intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
            · -- **Arm 1: `.tr` (`inl (inl (inl (inl (inl x))))`)**
              refine sessOK_le
                (show 0 + (BstartSend + max BdefE BfsSend) ≤ Bmax by dsimp [Bmax]; omega) ?_
              paux_bind M, (fun _ x => MsgOK x.2.1)
              · paux_ret M; paux_noOps M
                · es_no_ops
                · exact fun _ _ _ => trivial
                · intro ρ hp hρ
                  rcases ρ with _ | ⟨x, r⟩
                  exact hTrMsg x hp.2 hρ.1.2.1
              · refine sessOK_le (Nat.zero_add _).le ?_
                paux_ite M, (fun _ _ => True)
                · paux_noOps M
                  · es_no_ops
                  · exact fun _ _ _ => exprFitsW_orE trivial trivial
                  · exact fun _ _ _ => trivial
                · refine sessOK_le (Nat.zero_le _) ?_
                  paux_ret M; paux_noOps M
                  · es_no_ops
                  · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
                  · intro ρ hp _
                    eval_env_proj
                    exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.2.2.1, hp.1.1.1.1.1.1.1.2.2.2⟩
                · refine sessOK_le (Nat.zero_add _).le ?_
                  paux_caseOpt M,
                    (fun _ o => ∀ s1, o = some s1 →
                      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) VpPre RecOK s1),
                    (fun _ s1 =>
                      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) VpPre RecOK s1),
                    (fun _ _ _ h => h _ rfl)
                  · paux_noOps M
                    · exact exprOps_false_cEpMgmtE (2 + Δcka) qep trivial trivial (by es_no_ops)
                    · intro ρ hp _
                      exact exprFitsW_cEpMgmtE M (2 + Δcka) qep _ _ _ ρ trivial trivial (exprFitsW_isSomeE trivial)
                        (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1)
                        hFit.fit2 hQepFit hEp1 hEpD hU1
                    · intro ρ hp _ s1 hs1
                      exact (gsOK_cEpMgmtE M (2 + Δcka) qep hQep
                        (esG (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                        (.fst (.var .zero))
                        (isSomeE (.snd (.snd (.var .zero)))) ρ
                        (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1) s1 hs1).1
                  · refine sessOK_le (Nat.zero_le _) ?_
                    paux_ret M; paux_noOps M
                    · es_no_ops
                    · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
                    · intro ρ hp _
                      eval_env_proj
                      exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.2.2.1, hp.1.1.1.1.1.1.1.1.2.2.2⟩
                  · refine sessOK_le (Nat.add_zero _).le ?_
                    paux_bind M,
                      (fun _ y => HsOK y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
                    · refine vSendC_sessOK (I := ckaTargetIface ℓ Pt) M
                        (hooksCKABucketParPaperC B Δcka Δbucket tL par)
                        hHk hFit.fit2 hEp1
                        (esH (.fst Expr.v7))
                        Expr.v0
                        (.fst Expr.v1)
                        (pGet (cGsSt Expr.v0) (.fst Expr.v1))
                        (.fst (.snd Expr.v1))
                        .none
                        (.snd (.snd Expr.v1))
                        ?_ ?_
                      · intro ρ hp _
                        refine ⟨?_, ?_, ?_, ?_, ?_,
                          trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
                          trivial, trivial, trivial⟩
                        · have haux := hp.1.1.1.1.1.1.1.1.2.1.2
                          rw [get_auxVar_cons, get_auxVar_cons] at haux
                          eval_env_proj; exact haux
                        · eval_env_proj; exact hp.1.1.1.1.1.1.1.1.2.2.2
                        · eval_env_proj; exact hp.2
                        · eval_env_proj; exact hp.2.vpP (envHd (envTl ρ)).1
                        · eval_env_proj; exact hp.1.1.2
                      · exact ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops,
                          by es_no_ops, by es_no_ops, by es_no_ops⟩
                    · refine sessOK_le (Nat.zero_add 0).le ?_
                      paux_caseOpt M, (fun ρ o => o = (envHd ρ).1),
                        (fun ρ sc => (envHd ρ).1 = some sc), (fun _ _ _ h => h.symm)
                      · paux_noOps M
                        · es_no_ops
                        · exact fun _ _ _ => trivial
                        · exact fun _ _ _ => by eval_env_proj
                      · paux_ret M; paux_noOps M
                        · es_no_ops
                        · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
                        · intro ρ hp _
                          eval_env_proj
                          exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.1.1.2.2.1, hp.1.2.1⟩
                      · paux_ret M; paux_noOps M
                        · exact ⟨trivial, ⟨exprOps_false_cRecordE L (2 + Δcka) (by es_no_ops) (by es_no_ops)
                              (by es_no_ops) (by es_no_ops) (by es_no_ops),
                              trivial, trivial⟩,
                            trivial⟩
                        · intro ρ hp _
                          refine ⟨trivial, ⟨exprFitsW_cRecordE (ρ := ρ) (idxCap := idxCap) (maxAccCap := maxAccCap)
                                (VpOK := VpPre) (RecOK := RecOK)
                                M L (2 + Δcka) Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                                (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3))
                                      (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                                  (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0)))
                                (.bool false)
                                trivial trivial trivial
                              ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1, ?_⟩⟩,
                                trivial, trivial⟩
                              trivial ?_ hEpD hU2,
                              trivial, trivial⟩,
                            trivial⟩
                          · eval_env_proj
                            exact fits_mono (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hIdx1
                          · eval_env_proj; exact hp.1.1.2
                        · intro ρ hp _
                          refine ⟨?_, gsOK_cRecordE (ρ := ρ) (VpOK := VpPre) M L (2 + Δcka)
                            Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                            (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3))
                                  (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                              (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0)))
                            (.bool false) ?_
                            hVpMono (Nat.le_succ _) ?_ ?_ ?_ ?_ ?_, ?_⟩
                          · eval_env_proj
                            intro hc' hEq; cases Option.some.inj hEq
                            exact (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).2
                          · eval_env_proj; exact hp.1.1.2
                          · eval_env_proj; exact (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).1
                          · eval_env_proj
                            exact hRec (envHd (envTl (envTl (envTl ρ)))).1 _ _
                              (envHd (envTl (envTl (envTl ρ)))).2.1 (envHd ρ).2
                              (hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1)
                              (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hp.1.1.1.1.2
                              (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).2
                          · eval_env_proj
                            exact hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1
                          · eval_env_proj
                            exact Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1)
                          · eval_env_proj
                            exact Nat.le_trans
                              (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hIdxMa
                          · eval_env_proj; exact hp.1.2.1
            · -- **Arm 2: `.ch` (`inl (inl (inl (inr _)))`) — `0` work!**
              refine sessOK_le (Nat.zero_le Bmax) ?_
              paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
              · intro ρ hp _
                eval_env_proj
                exact ⟨trivial, hMono0 _ hp.1.1.1.1.1.2.2.1, hp.1.1.1.1.1.2.2.2⟩
          · -- **Arm 3: `.dl` (`inl (inl (inr x))`)**
            refine sessOK_le (show Bdl + 0 ≤ Bmax by dsimp [Bmax]; omega) ?_
            paux_bind M, (fun _ y =>
              (∀ rr, y.1 = some rr → RrOK rr) ∧
              GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
              HsOK y.2.2.1)
            · refine hDl (.fst Expr.v4) Expr.v0 ?_ ?_ ?_
              · es_no_ops
              · es_no_ops
              · intro ρ hp _
                refine ⟨?_, by eval_env_proj; exact hp.1.1.1.1.2.2.1, by eval_env_proj; exact hp.1.1.1.1.2.2.2,
                  by eval_env_proj; exact hp.2,
                  trivial, trivial⟩
                have haux := hp.1.1.1.1.2.1.2
                rw [get_auxVar_cons, get_auxVar_cons] at haux
                eval_env_proj; exact haux
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
              · intro ρ hp _
                eval_env_proj
                exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
        · -- **Arm 4: `.ij` (`inl (inr x)`) + `winEp'` tracker**
          refine sessOK_le (show Bij + 0 ≤ Bmax by dsimp [Bmax]; omega) ?_
          paux_bind M, (fun _ y =>
            (∀ rr, y.1 = some rr → RrOK rr) ∧
            GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
            HsOK y.2.2.1)
          · refine hIj (.fst Expr.v3) Expr.v0 ?_ ?_ ?_
            · es_no_ops
            · es_no_ops
            · intro ρ hp _
              refine ⟨?_, by eval_env_proj; exact hp.1.1.1.2.2.1, by eval_env_proj; exact hp.1.1.1.2.2.2,
                by eval_env_proj; exact hp.2,
                trivial, trivial⟩
              have haux := hp.1.1.1.2.1.2
              rw [get_auxVar_cons, get_auxVar_cons] at haux
              eval_env_proj; exact haux
          · paux_ret M; paux_noOps M
            · es_no_ops
            · intro _ _ _
              refine ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ?_⟩⟩
              split <;> exact trivial
            · intro ρ hp _
              eval_env_proj
              exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
      · -- **Arm 5: `.cr` (`inr p0`) — `cCorrAllowedPaperE` + `ckaRevealC` + `cAfterCorrE`**
        refine sessOK_le (show 0 + Breveal ≤ Bmax by dsimp [Bmax]; omega) ?_
        paux_ite M, (fun _ _ => True)
        · paux_noOps M
          · exact ⟨trivial, trivial, trivial, trivial, exprOps_false_cCorrAllowedPaperE L trivial trivial⟩
          · exact fun ρ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial
              (exprFitsW_cCorrAllowedPaperE M L hL _ _ ρ trivial trivial))
          · exact fun _ _ _ => trivial
        · refine sessOK_le (Nat.zero_le Breveal) ?_
          paux_ret M; paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
          · intro ρ hp _
            rcases ρ with _ | ⟨p0, _ | ⟨_, _ | ⟨tup, r⟩⟩⟩
            exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.2.2.1, hp.1.1.1.2.2.2⟩
        · refine sessOK_le (Nat.add_zero Breveal).le ?_
          paux_bind M, (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps)
          · refine hReveal (esH (.fst Expr.v2)) (esG (.fst Expr.v2)) Expr.v0
              (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0)
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩ ?_
            intro ρ hp _
            rcases ρ with _ | ⟨p0, _ | ⟨_, _ | ⟨tup, r⟩⟩⟩
            exact ⟨hp.1.1.1.2.1.2, hp.1.1.1.2.2.2, hp.1.1.1.2.2.1, hp.1.1.1.2.2.1.vpP p0,
              trivial, trivial, trivial, exprFitsW_pGet trivial trivial⟩
          · refine sessOK_le (Nat.zero_add 0).le ?_
            paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ ps => (envHd ρ).1 = some ps),
              (fun _ _ _ h => h.symm)
            · paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
              · intro ρ hp _
                rcases ρ with _ | ⟨res, _ | ⟨p0, _ | ⟨_, _ | ⟨tup, r⟩⟩⟩⟩
                exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.2.2.1, hp.1.2.1⟩
            · paux_ret M; paux_noOps M
              · exact ⟨trivial, ⟨exprOps_false_cAfterCorrE L trivial trivial, trivial, trivial⟩,
                  trivial⟩
              · intro ρ hp _
                exact ⟨trivial, ⟨exprFitsW_cAfterCorrE M L hL hU1 (esG (.fst Expr.v4)) Expr.v2 ρ
                    (by
                      rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨p0, _ | ⟨qb, _ | ⟨tup, r⟩⟩⟩⟩⟩
                      exact hp.1.1.1.1.1.2.2.1)
                    trivial trivial,
                    trivial, trivial⟩,
                  trivial⟩
              · intro ρ hp _
                refine ⟨?_, hMono1 _ (gsOK_cAfterCorrE M L (esG (.fst Expr.v4)) Expr.v2 ρ ?_), ?_⟩
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨p0, _ | ⟨qb, _ | ⟨tup, r⟩⟩⟩⟩⟩
                  intro ps' hEq; cases Option.some.inj hEq; exact hp.1.2.2 ps hp.2
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨p0, _ | ⟨qb, _ | ⟨tup, r⟩⟩⟩⟩⟩
                  exact hp.1.1.1.1.1.2.2.1
                · rcases ρ with _ | ⟨ps, _ | ⟨res, _ | ⟨p0, _ | ⟨qb, _ | ⟨tup, r⟩⟩⟩⟩⟩
                  exact hp.1.2.1
    · -- **Arm 6: `.df` (`inr x`) + `winEp'` tracker**
      refine sessOK_le (show Bdf + 0 ≤ Bmax by dsimp [Bmax]; omega) ?_
      paux_bind M, (fun _ y =>
        (∀ rr, y.1 = some rr → RrOK rr) ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1)
      · refine hDf (.fst Expr.v1) Expr.v0 ?_ ?_ ?_
        · es_no_ops
        · es_no_ops
        · intro ρ hp _
          refine ⟨?_, by eval_env_proj; exact hp.1.2.2.1, by eval_env_proj; exact hp.1.2.2.2,
            by eval_env_proj; exact hp.2,
            trivial, trivial⟩
          have haux := hp.1.2.1.2
          rw [get_auxVar_cons, get_auxVar_cons] at haux
          eval_env_proj; exact haux
      · paux_ret M; paux_noOps M
        · es_no_ops
        · intro _ _ _
          refine ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ?_⟩⟩
          split <;> exact trivial
        · intro ρ hp _
          rcases ρ with _ | ⟨_, _⟩
          exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩

end BucketHandle

end Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
