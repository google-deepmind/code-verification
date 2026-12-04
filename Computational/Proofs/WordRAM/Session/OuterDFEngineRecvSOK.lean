/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK, EngineWordFit, and lifted Engine helpers appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim  -- proof-setup: allow-public-import injectECB1 and deliverForgeECB1 appear in exported signatures

/-!
# Shared Receive-Side `DeliverForge` Engine `SessOK` Combinators (`OuterDFEngineRecvSOK`)

**Not trusted.** Hook-parametric `SessOK` combinators for the receive-side handlers of
`CryptoGames.SM.Engine` (`Engine.lean`, `DeliverForge.lean`, and `DeliverForgePaperTMinusSim.lean`),
built directly on `OuterDFPureAuxSOK` and `OuterDFEnginePureSOK` (`04de1426f9`) with zero duplicate
bookkeeping lemmas and reusable verbatim across all 6 `OuterDF` reduction families
(`#54` `B_cka`, `#55` `B_prng`, `#56` `B_fs`, `#57` `B_cka_u`, `#58` `B_prng_u`, `#59` `B_fs_u`):

* **§1. Small combinators & `cSafeInjE`**: `qFree`-agnostic `liftReE_orE_ok`, `liftReE_isSomeE_ok`,
  `esSetG_sessOK`, and `exprOps_false_cSafeInjE` / `exprFitsW_cSafeInjE`.
* **§2. Parametric receive-hook bundle (`RecvHooksSOK`) & core subroutines**:
  - `vRecvStep1C_sessOK` (`≤ B_sr`),
  - `vRecvC_sessOK` (`≤ B_sr + B_fr`),
  - `commitEC_sessOK` (`≤ B_cm`),
  propagating a two-point party invariant `VpPre → VpMid → VpPost` (so callers can bound per-query
  `skippedSum` growth by `≤ maxForwardJumps`!) and `GsOK` at unchanged `used` / `epCap` / `maxAccCap`.
* **§3. Outer receive-oracle handlers**:
  `deliverEC_sessOK`, `injectEC_sessOK`, `deliverForgeEC_sessOK`, `injectECB1_sessOK`, and
  `deliverForgeECB1_sessOK`, tracking `GsOK`, monotonic `cGsWin` / `esAbort`, and `OutMsgOK` on
  `some (.inr (t', i', some m'))` outputs.

LEAVES: none (no `sorry`, no axioms beyond `[propext, Classical.choice, Quot.sound]`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaOps ckaRrTy ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxAccGet maxAccSet maxN minN orE otherE pGet
  pSet posEpoch posEq posIdx posSender posTy sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC cAcceptE cChallContainsE cCompContainsE cDeleteE
  cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin
  cGsSt cGsTL cGsTrans cGsTy cGsWin cInTransitE cMustBeCorrectE cRecCt cRecMsg cRecPos cRecTy
  cSafeInjE cTrivialB1E cTrivialE commitEC deliverEC deliverForgeEC deliverForgeECB1 esAbort
  esG esH esMk esSetG esSetH esTy hdrCtEqE hdrEqE injectEC injectECB1 optTEqE vRecvC vRecvStep1C
  vpΓ vpId vpMk vpRoot vpSetVR vpTcur vpTcurNat vpTblTy vpTy vpVR vpVS)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  cInTransitE_sessOK eval_orE eval_pGet exprFitsW_cAcceptE exprFitsW_cChallContainsE
  exprFitsW_cCompContainsE exprFitsW_cMustBeCorrectE exprFitsW_cTrivialB1E exprFitsW_cTrivialE
  exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leN exprFitsW_minN exprFitsW_orE
  exprFitsW_otherE exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE exprOps_false_cAcceptE
  exprOps_false_cChallContainsE exprOps_false_cCompContainsE exprOps_false_cMustBeCorrectE
  exprOps_false_cTrivialB1E exprOps_false_cTrivialE gsOK_cAcceptE hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and
  liftReE_bool liftReE_caseOpt liftReE_eqN liftReE_fst liftReE_ite liftReE_ite_notQFree
  liftReE_letE liftReE_not liftReE_of_qFree liftReE_pair liftReE_snd liftReE_var qFree_extract)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Small `qFree`-agnostic combinators & `cSafeInjE` -/

section Helpers

private theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

private theorem ite_of_both {P Q R : Prop} [d : Decidable P] (hQ : Q) (hR : R) :
    if P then Q else R := by
  cases d with
  | isFalse _ => exact hR
  | isTrue _ => exact hQ

theorem exprOps_false_cSafeInjE {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
    (Δ : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} (hs : ExprOps (fun _ => False) s) :
    ExprOps (fun _ => False) (cSafeInjE Δ s) := by
  simp [cSafeInjE, healedByE, minN, leN, cGsTL, cGsEpoch, ExprOps, Expr.v0, Expr.v1, hs]

theorem exprFitsW_cSafeInjE {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {O₂ : Ops S₂}
    {ι : Type} {TSpec : OracleSpec ι} {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
    {I₂ : Iface S₂ TSpec} {auxT : Ty S₂} {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (Δ : ℕ) (hEpD : Fits w (epCap + Δ)) (s : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ))
    (hsF : exprFitsW w enc (compilePureAuxExpr M s) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cSafeInjE Δ s)) ρ :=
  ⟨hsF, exprFitsW_healedByE trivial (exprFitsW_minN trivial trivial) fun x hx =>
    ⟨fits_mono (by omega) hEpD, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpD⟩⟩

theorem exprOps_false_cGsSetWin {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
    {s : Expr O₁ Γ (cGsTy vpT)} {win : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hw : ExprOps (fun _ => False) win) :
    ExprOps (fun _ => False) (cGsSetWin s win) :=
  ⟨⟨hs, hw⟩, by dsimp [cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, ExprOps]; repeat constructor⟩

theorem exprFitsW_cGsSetWin {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {O₂ : Ops S₂}
    {ι : Type} {TSpec : OracleSpec ι} {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
    {I₂ : Iface S₂ TSpec} {auxT : Ty S₂} {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
    {s : Expr O₁ Γ (cGsTy vpT)} {win : Expr O₁ Γ .bool} {ρ : Env (mapCtx M.fSort auxT Γ)}
    (hs : exprFitsW w enc (compilePureAuxExpr M s) ρ) (hw : exprFitsW w enc (compilePureAuxExpr M win) ρ) :
    exprFitsW w enc (compilePureAuxExpr M (cGsSetWin s win)) ρ :=
  ⟨⟨hs, hw⟩, by dsimp [compilePureAuxExpr, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL,
    cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, exprFitsW]; repeat constructor⟩

theorem gsOK_cGsSetWin {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} {O₂ : Ops S₂}
    {ι : Type} {TSpec : OracleSpec ι} {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
    {I₂ : Iface S₂ TSpec} {auxT : Ty S₂}
    (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    (s : Expr O₁ Γ (cGsTy vpT)) (win : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((compilePureAuxExpr M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((compilePureAuxExpr M (cGsSetWin s win)).eval ρ) := by
  simp only [cGsSetWin, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, compilePureAuxExpr, Expr.v0,
    Computational.Proofs.ReductionDsl.MacroLift.mapVarAux, Expr.eval, Env.get_cons_zero]
  rcases h : (compilePureAuxExpr M s).eval ρ with
    ⟨st, b, w0, ep, idx, tL, tr, ch, cp, ma, lk, cr⟩
  rw [h] at hs
  exact hs.setWin _

section LiftedComb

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

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0

/-- `qFree`-agnostic `orE a b` (`= .ite a (.bool true) b`) `SessOK` rule (`Q = True`). -/
theorem liftReE_orE_ok {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {a b : Expr O₁ Γ .bool}
    {Qa : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ} (ha : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M a)) Qa Ba)
    (hb : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M b)) (fun _ _ => True) Bb) : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M (orE a b)))
      (fun _ _ => True) (Ba + Bb) := by
  change SessOK w enc A Wd P (lRE0 (.ite (compilePureAuxExpr M a) (.bool true) (compilePureAuxExpr M b))) _ _
  exact liftReE_ite ha ((liftReE_bool P true) <~T (Nat.zero_le Bb)) hb

/-- `qFree`-agnostic `isSomeE e` (`= .caseOpt e (.bool false) (.bool true)`) `SessOK` rule. -/
theorem liftReE_isSomeE_ok {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ (.opt t)}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort t).denote → Prop} {Be : ℕ} (he : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M e)) Qe Be) :
    SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M (isSomeE e)))
      (fun ρ y => (Qe ρ none ∧ y = false) ∨ (∃ x, Qe ρ (some x) ∧ y = true)) Be := by
  change SessOK w enc A Wd P (lRE0 (.caseOpt (compilePureAuxExpr M e) (.bool false) (.bool true))) _ _
  exact (liftReE_caseOpt he (Qa := fun ρ x => Qe ρ (some x)) (fun _ _ _ h => h)
    ((liftReE_bool (fun ρ => P ρ ∧ Qe ρ none) false).conseq (fun _ h => h)
      (fun _ _ h hy => Or.inl ⟨h.2, hy⟩) le_rfl)
    ((liftReE_bool (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) true).conseq (fun _ h => h)
      (fun ρ' _ h hy => Or.inr ⟨envHd ρ', h.2, hy⟩) le_rfl)) <~ (Nat.add_zero Be).le

/-- `qFree`-agnostic `esSetG es g` rule when `es` is deterministic (`esVal`) and `g` has `SessOK`. -/
theorem esSetG_sessOK {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)} (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
      (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {vpT hsT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {es : Expr O₁ Γ (esTy vpT hsT)} {g : Expr O₁ Γ (cGsTy vpT)}
    {esVal : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (esTy vpT hsT)).denote}
    {Qg : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (cGsTy vpT)).denote → Prop} {Bes Bg : ℕ}
    (hes : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M es)) (fun ρ y => y = esVal ρ) Bes)
    (hg : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M g)) Qg Bg) : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M (esSetG es g)))
      (fun ρ y => Qg ρ y.1 ∧ y.2 = (esVal ρ).2) (Bes + Bg) := by
  dsimp only [esSetG, compilePureAuxExpr]
  refine (liftReE_letE (liftReE_pair hes hg) ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero (Bes + Bg)).le
  exact pureAux_of_noOps M
    (esMk (.snd .v0) (esH (.fst .v0)) (esAbort (.fst .v0)) :
      Expr O₁ (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ) (esTy vpT hsT))
    (by dsimp [esMk, esH, esAbort, ExprOps]; repeat constructor)
    (fun _ _ _ => by dsimp [compilePureAuxExpr, esMk, esH, esAbort, exprFitsW]; trivial) (fun ρ' hp _ => by
      rcases ρ' with _ | ⟨⟨esv, gv⟩, ρ⟩
      dsimp only [compilePureAuxExpr, Expr.v0, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
        esMk, esH, esAbort, Expr.eval, Env.get]
      exact ⟨hp.2.2, Prod.ext (congrArg (fun x => x.2.1) hp.2.1) (congrArg (fun x => x.2.2) hp.2.1)⟩)

/-- `qFree`-agnostic `orE a b` (`= .ite a (.bool true) b`) `SessOK` rule when `a` evaluates
deterministically to `aVal ρ` and `b` is proved under `P`. -/
theorem liftReE_orE_det {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {a b : Expr O₁ Γ .bool}
    {aVal : Env (mapCtx M.fSort auxT Γ) → Bool} {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ}
    (ha : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M a)) (fun ρ y => y = aVal ρ) Ba) (hb : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M b)) Qb Bb) :
    SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M (orE a b)))
      (fun ρ y => y = false → aVal ρ = false ∧ Qb ρ false) (Ba + Bb) := by
  let ca := compilePureAuxExpr M a
  let cb := compilePureAuxExpr M b
  change SessOK w enc A Wd P (lRE0 (.ite ca (.bool true) cb)) _ _
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite ca (.bool true) cb)
  · have hq3 : LiftQFree (W := W) C K Dh encPt encT decT lam ca ∧
        LiftQFree (W := W) C K Dh encPt encT decT lam cb := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.2⟩
    refine liftReE_of_qFree (.ite ca (.bool true) cb) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have rc := qFree_extract hq3.1 ha hp hρ
      have rb := qFree_extract hq3.2 hb hp hρ
      refine ⟨rc.1, ?_⟩
      split_ifs
      · trivial
      · exact rb.1
    · intro ρ hp hρ hy
      have rc := qFree_extract hq3.1 ha hp hρ
      have rb := qFree_extract hq3.2 hb hp hρ
      change (if ca.eval ρ then true else cb.eval ρ) = false at hy
      cases hca : ca.eval ρ
      · rw [hca] at hy
        dsimp at hy
        exact ⟨rc.2.1.symm.trans hca, hy ▸ rb.2.1⟩
      · rw [hca] at hy
        exact Bool.noConfusion hy
    · intro ρ hp hρ
      have rc := qFree_extract hq3.1 ha hp hρ
      have rb := qFree_extract hq3.2 hb hp hρ
      change exprWork _ ca ρ + max 0 (exprWork _ cb ρ) ≤ Ba + Bb
      exact Nat.add_le_add rc.2.2 (max_le (Nat.zero_le _) rb.2.2)
  · have hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.ite ca (.bool true) cb)) = false := by
      cases h : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.ite ca (.bool true) cb))
      · rfl
      · exact False.elim (hq h)
    exact liftReE_ite_notQFree hnq ha
      ((liftReE_bool (fun ρ => P ρ ∧ true = aVal ρ) true).conseq (fun _ h => h)
        (fun _ _ _ hy hf => Bool.noConfusion (hy.symm.trans hf))
        (Nat.zero_le Bb))
      (hb.conseq (fun _ h => h.1) (fun _ _ h hQb hf => ⟨h.2.symm, hf ▸ hQb⟩) le_rfl)

/-- Fast path for `Comp.ret e` when `e` is op-free, valid at any budget `B` (`0 ≤ B`). -/
theorem pureAux_ret_noOps {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ t}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ} (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.ret e))) Q B :=
  (pureAux_ret M (pureAux_of_noOps M e hno hfit hpost)) <~ (Nat.zero_le B)

end LiftedComb

end Helpers

/-! ## §2. `RecvHooksSOK` bundle & core subroutines (`vRecvStep1C`, `vRecvC`, `commitEC`) -/

section CoreSubroutines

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

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt}
  {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase}
  {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → Mty → SS × Ety}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool}
  {eqM : Mty → Mty → Bool} {eqE : Ety → Ety → Bool}
  {lamB : Ibase} {defaultE : Ety}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE

/-- **Receive-side `HooksC` `SessOK` contract** supporting a 3-stage party invariant
`VpPre → VpMid → VpPost` and hook-state invariant `HsOK`:
* `VpPre` holds on both parties of the incoming `cGsTy`;
* `startRecv` advances `VpPre s0` (when `t0 = s0.tcur + 1`) to `VpMid s1` (with `VpPre → VpMid`
  covering the no-advance branch);
* `fsRecv` advances `VpMid s1` (updating `vR t0 := some v'`) to `VpPost s2` (with `VpMid → VpPost`
  covering the untouched party `other p`), while establishing `OutMsgOK t0 idx mOut`;
* `commit` preserves `VpPost` (`new0` → `new'`) and `HsOK` on the `cAcceptE`-updated state `s1`.

Every hook field is only invoked on `0`-work pure variable/projection expressions! -/
structure RecvHooksSOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop) (VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop)
    (HsOK : (mapTy M.fSort hsT).denote → Prop)
    (RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop)
    (HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop) (B_sr B_fr B_cm : ℕ) : Prop where
  vp_pre_mid : ∀ v, VpPre v → VpMid v
  vp_mid_post : ∀ v, VpMid v → VpPost v
  tcur_succ_le : ∀ v, VpPre v → v.2.2.2.2.2.2 + 1 ≤ epCap
  startRecv_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (ctxE : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat)
      (γE : Expr SrcOO Γ' γvT) (σE : Expr SrcOO Γ' svT) (tnE : Expr SrcOO Γ' (.base .t))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop}
      {sVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
      {cVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsOK hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctxE))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tE))
        (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv = (sVal ρ).2.2.2.2.2.2 + 1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M γE))
        (fun ρ γv => γv = (sVal ρ).2.2.2.2.1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M σE))
        (fun ρ σv => σv = (sVal ρ).2.1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tnE))
        (fun ρ tnv => (cVal ρ).1.2 = some tnv) 0 →
      (∀ ρ, P ρ → VpPre (sVal ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 = (sVal ρ).2.2.2.2.2.2 + 1) →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.startRecv hE ctxE pE tE γE σE tnE)))
        (fun ρ y => HsOK y.2 ∧ ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → VpMid ((sVal ρ).1, σ', (sVal ρ).2.2.1,
            (fun k => if k = (cVal ρ).1.1 then some rs else (sVal ρ).2.2.2.1 k),
            γ', (sVal ρ).2.2.2.2.2.1, (cVal ρ).1.1))
        B_sr
  fsRecv_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (ctxE : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat)
      (vE : Expr SrcOO Γ' rsvT)
      (hdrE : Expr SrcOO Γ' (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (ctE : Expr SrcOO Γ' (.base .ct))
      (recE : Expr SrcOO Γ' (.opt cRecTy))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop}
      {s1Val : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
      {cVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsOK hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctxE))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tE))
        (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv ≤ (s1Val ρ).2.2.2.2.2.2) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M vE))
        (fun ρ vv => (s1Val ρ).2.2.2.1 (cVal ρ).1.1 = some vv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hdrE))
        (fun ρ hv => hv = (cVal ρ).1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctE))
        (fun ρ cv => cv = (cVal ρ).2) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M recE))
        (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) 0 →
      (∀ ρ, P ρ → VpMid (s1Val ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 ≤ (s1Val ρ).2.2.2.2.2.2) →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0
          (compilePureAuxComp M (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)))
        (fun ρ y => HsOK y.2 ∧ ∀ v' idx mOut, y.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ OutMsgOK (cVal ρ).1.1 idx mOut ∧
          VpPost ((s1Val ρ).1, (s1Val ρ).2.1, (s1Val ρ).2.2.1,
            (fun k => if k = (cVal ρ).1.1 then some v' else (s1Val ρ).2.2.2.1 k),
            (s1Val ρ).2.2.2.2.1, (s1Val ρ).2.2.2.2.2.1, (s1Val ρ).2.2.2.2.2.2))
        B_fr
  commit_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (s1E : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool)
      (oldE newE : Expr SrcOO Γ' (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsOK hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s1E))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M oldE))
        (fun _ ov => VpPre ov) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M newE))
        (fun _ nv => VpPost nv) 0 →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.commit hE s1E pE oldE newE)))
        (fun _ y => HsOK y.2 ∧ ∀ new', y.1 = some new' → VpPost new')
        B_cm

@[simp] private theorem envHd_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envHd (.cons x ρ) = x := rfl

@[simp] private theorem envTl_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envTl (.cons x ρ) = ρ := rfl

@[simp] private theorem mapVarAux_zero {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} : mapVarAux f auxT (Var.zero : Var (a :: Γ) a) = .zero := rfl

@[simp] private theorem mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a b : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ b) :
    mapVarAux f auxT (Var.succ v : Var (a :: Γ) b) = .succ (mapVarAux f auxT v) := rfl

private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

/-- Two-point (`HsPre → HsPost`) receive-hook contract for `vRecvStep1C` / `vRecvC` / `commitEC` /
`deliverEC` / `injectEC` / `deliverForgeEC`. -/
structure RecvHooksStepSOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop) (VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop)
    (HsPre HsPost : (mapTy M.fSort hsT).denote → Prop)
    (RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop)
    (HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop) (B_sr B_fr B_cm : ℕ) : Prop where
  hs_mono : ∀ hv, HsPre hv → HsPost hv
  vp_pre_mid : ∀ v, VpPre v → VpMid v
  vp_mid_post : ∀ v, VpMid v → VpPost v
  tcur_succ_le : ∀ v, VpPre v → v.2.2.2.2.2.2 + 1 ≤ epCap
  startRecv_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (ctxE : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat)
      (γE : Expr SrcOO Γ' γvT) (σE : Expr SrcOO Γ' svT) (tnE : Expr SrcOO Γ' (.base .t))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop}
      {sVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
      {cVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsPre hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctxE))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tE))
        (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv = (sVal ρ).2.2.2.2.2.2 + 1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M γE))
        (fun ρ γv => γv = (sVal ρ).2.2.2.2.1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M σE))
        (fun ρ σv => σv = (sVal ρ).2.1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tnE))
        (fun ρ tnv => (cVal ρ).1.2 = some tnv) 0 →
      (∀ ρ, P ρ → VpPre (sVal ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 = (sVal ρ).2.2.2.2.2.2 + 1) →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.startRecv hE ctxE pE tE γE σE tnE)))
        (fun ρ y => HsPost y.2 ∧ ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
          VpMid ((sVal ρ).1, σ', (sVal ρ).2.2.1,
            (fun k => if k = (cVal ρ).1.1 then some rs else (sVal ρ).2.2.2.1 k),
            γ', (sVal ρ).2.2.2.2.2.1, (cVal ρ).1.1))
        B_sr
  fsRecv_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (ctxE : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat)
      (vE : Expr SrcOO Γ' rsvT)
      (hdrE : Expr SrcOO Γ' (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (ctE : Expr SrcOO Γ' (.base .ct))
      (recE : Expr SrcOO Γ' (.opt cRecTy))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop}
      {s1Val : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
      {cVal : Env (mapCtx M.fSort auxT Γ') →
        (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsPost hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctxE))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M tE))
        (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv ≤ (s1Val ρ).2.2.2.2.2.2) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M vE))
        (fun ρ vv => (s1Val ρ).2.2.2.1 (cVal ρ).1.1 = some vv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hdrE))
        (fun ρ hv => hv = (cVal ρ).1) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctE))
        (fun ρ cv => cv = (cVal ρ).2) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M recE))
        (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) 0 →
      (∀ ρ, P ρ → VpMid (s1Val ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 ≤ (s1Val ρ).2.2.2.2.2.2) →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0
          (compilePureAuxComp M (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)))
        (fun ρ y => HsPost y.2 ∧ ∀ v' idx mOut, y.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ OutMsgOK (cVal ρ).1.1 idx mOut ∧
          VpPost ((s1Val ρ).1, (s1Val ρ).2.1, (s1Val ρ).2.2.1,
            (fun k => if k = (cVal ρ).1.1 then some v' else (s1Val ρ).2.2.2.1 k),
            (s1Val ρ).2.2.2.2.1, (s1Val ρ).2.2.2.2.2.1, (s1Val ρ).2.2.2.2.2.2))
        B_fr
  commit_ok :
    ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
      (s1E : Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
      (pE : Expr SrcOO Γ' .bool)
      (oldE newE : Expr SrcOO Γ' (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))
      {P : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M hE))
        (fun _ hv => HsPost hv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s1E))
        (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK gv) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M pE))
        (fun _ _ => True) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M oldE))
        (fun _ ov => VpPre ov) 0 →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M newE))
        (fun _ nv => VpPost nv) 0 →
      SessOK w enc A Wd P
        (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (hk.commit hE s1E pE oldE newE)))
        (fun _ y => HsPost y.2 ∧ ∀ new', y.1 = some new' → VpPost new')
        B_cm

theorem vRecvStep1C_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK}
    {B_sr B_fr B_cm : ℕ} (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (h1Fit : Fits w 1) (hEpFit : Fits w epCap) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (h : Expr SrcOO Γ hsT)
    (ctx : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (s : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (c : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
    {sVal : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT)).denote}
    {cVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote}
    {Bh Bctx Bp Bs Bc : ℕ} (hh : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M h))
      (fun _ hv => HsPre hv) Bh)
    (hctx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctx))
      (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) Bctx)
    (hp : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M p))
      (fun _ _ => True) Bp)
    (hs : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s))
      (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c))
      (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vRecvStep1C hk h ctx p s c)))
      (fun ρ res => HsPost res.2 ∧ ∀ s1, res.1 = some (some s1) →
        VpMid s1 ∧ ((cVal ρ).1.1 ≤ (sVal ρ).2.2.2.2.2.2 + 1 → (cVal ρ).1.1 ≤ s1.2.2.2.2.2.2))
      ((Bh + (Bctx + (Bp + (Bs + Bc)))) + B_sr) := by
  dsimp only [vRecvStep1C]
  refine (pureAux_bind M
    (pureAux_ret M (liftReE_pair hh (liftReE_pair hctx (liftReE_pair hp (liftReE_pair hs hc))))) ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let tupT : Ty SrcS := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT hct)))
  have hCond : SessOK w enc A Wd
      (fun ρ' : Env (mapCtx M.fSort auxT (tupT :: Γ)) =>
        P (envTl ρ') ∧ HsPre (envHd ρ').1 ∧ GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ').2.1 ∧
          True ∧ ((envHd ρ').2.2.2.1 = sVal (envTl ρ') ∧ VpPre (envHd ρ').2.2.2.1) ∧
          ((envHd ρ').2.2.2.2 = cVal (envTl ρ') ∧ HdrCtOK (envHd ρ').2.2.2.2))
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M
          (.eqN (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))
            (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1)) :
            Expr SrcOO (tupT :: Γ) .bool)))
      (fun ρ' b => b = decide ((cVal (envTl ρ')).1.1 = (sVal (envTl ρ')).2.2.2.2.2.2 + 1)) 0 :=
    pureAux_of_noOps M _ (by dsimp [vpTcurNat, ExprOps]; repeat constructor)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp'
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, vpTcurNat, exprFitsW, Expr.eval, Env.get]
        exact ⟨trivial, trivial, h1Fit, fits_mono (hHk.tcur_succ_le _ hp'.2.2.2.2.1.2) hEpFit⟩)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp' ⊢
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, vpTcurNat, Expr.eval, Env.get]
        congr 1
        rw [hp'.2.2.2.2.2.1, hp'.2.2.2.2.1.1])
  refine (pureAux_iteC M (Bb := 0) (Bbody := B_sr) hCond ?_ ?_).conseq
    (fun ρ' ⟨hP, h1, h2, h3, h4, h5⟩ => ⟨hP, h1, h2, h3, h4, h5⟩) (fun _ _ _ h => h) (by omega)
  · refine (pureAux_caseOptC M (Γ := tupT :: Γ) (Be := 0) (Bbody := B_sr) (pureAux_of_noOps M
        (.snd (.fst (.snd (.snd (.snd (.snd .v0))))) : Expr SrcOO (tupT :: Γ) (.opt (.base .t)))
        (Q := fun ρ' y => y = (cVal (envTl ρ')).1.2)
        trivial (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by
          rcases ρ' with _ | ⟨tup, ρ⟩
          simp only [envHd_cons, envTl_cons] at hp' ⊢
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
          rw [hp'.1.2.2.2.2.2.1]))
      (Qa := fun ρ' tn => (cVal (envTl ρ')).1.2 = some tn)
      (fun _ _ _ h => h.symm)
      ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add B_sr).le
    · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
        (fun ρ' hp' _ => by
          rcases ρ' with _ | ⟨tup, ρ⟩
          exact ⟨hHk.hs_mono _ hp'.1.1.2.1, fun _ hs => nomatch hs⟩)
    · let Γ2 : List (Ty SrcS) := (.base .t) :: tupT :: Γ
      let srInnerT : Ty SrcS := .prod γvT (.prod svT rsvT)
      let srResT : Ty SrcS := .prod (.opt (.opt srInnerT)) hsT
      have hCall := hHk.startRecv_ok (Γ' := Γ2) (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ .zero))))
        (.fst (.snd (.snd (.var (.succ .zero)))))
        (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
        (vpΓ (.fst (.snd (.snd (.snd (.var (.succ .zero)))))))
        (vpRoot (.fst (.snd (.snd (.snd (.var (.succ .zero)))))))
        (.var .zero)
        (P := fun ρ'' =>
          let ρ' := envTl ρ''
          (P (envTl ρ') ∧ HsPre (envHd ρ').1 ∧
            GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ').2.1 ∧
            True ∧ ((envHd ρ').2.2.2.1 = sVal (envTl ρ') ∧ VpPre (envHd ρ').2.2.2.1) ∧
            ((envHd ρ').2.2.2.2 = cVal (envTl ρ') ∧ HdrCtOK (envHd ρ').2.2.2.2)) ∧
          (true = decide ((cVal (envTl ρ')).1.1 = (sVal (envTl ρ')).2.2.2.2.2.2 + 1)) ∧
          (cVal (envTl ρ')).1.2 = some (envHd ρ''))
        (sVal := fun ρ'' => sVal (envTl (envTl ρ'')))
        (cVal := fun ρ'' => cVal (envTl (envTl ρ'')))
        (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact haux ρ hp''.1.1)
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp''.1.2.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp''.1.2.2.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by
            rcases ρ'' with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            simp only [envHd_cons, envTl_cons] at hp'' ⊢
            dsimp [compilePureAuxExpr, Expr.eval, Env.get]
            have ht : (cVal ρ).1.1 = (sVal ρ).2.2.2.2.2.2 + 1 := of_decide_eq_true hp''.2.1.symm
            exact ⟨congrArg (fun x => x.1.1) hp''.1.2.2.2.2.2.1,
              (congrArg (fun x => x.1.1) hp''.1.2.2.2.2.2.1).trans ht⟩))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by
            rcases ρ'' with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            simp only [envHd_cons, envTl_cons] at hp'' ⊢
            dsimp [compilePureAuxExpr, vpΓ, Expr.eval, Env.get]
            exact congrArg (fun x => x.2.2.2.2.1) hp''.1.2.2.2.2.1.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by
            rcases ρ'' with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            simp only [envHd_cons, envTl_cons] at hp'' ⊢
            dsimp [compilePureAuxExpr, vpRoot, Expr.eval, Env.get]
            exact congrArg (fun x => x.2.1) hp''.1.2.2.2.2.1.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp''.2.2))
        (fun ρ'' hp'' => by
          rcases ρ'' with _ | ⟨_, _ | ⟨_, ρ⟩⟩
          exact ⟨hp''.1.2.2.2.2.1.1 ▸ hp''.1.2.2.2.2.1.2, hp''.1.2.2.2.2.2.1 ▸ hp''.1.2.2.2.2.2.2,
            of_decide_eq_true hp''.2.1.symm⟩)
      refine (pureAux_bind M (Bc := B_sr) (Bk := 0)
        (hCall.conseq (fun ρ'' ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (fun _ _ _ h => h) le_rfl)
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero B_sr).le
      refine (pureAux_caseOptC M (Γ := srResT :: Γ2) (a := .opt srInnerT) (Be := 0) (Bbody := 0)
        (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO (srResT :: Γ2) (.opt (.opt srInnerT)))
          (Q := fun ρ3 y => y = (envHd ρ3).1)
          trivial (fun _ _ _ => trivial) (fun ρ3 _ _ => by cases ρ3; rfl))
        (Qa := fun ρ3 inner => (envHd ρ3).1 = some inner)
        (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
      · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
          (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨resSR, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            exact ⟨hp3.1.2.1, fun _ hs => nomatch hs⟩)
      · refine (pureAux_caseOptC M (Γ := .opt srInnerT :: srResT :: Γ2) (a := srInnerT) (Be := 0) (Bbody := 0)
          (pureAux_of_noOps M (.var .zero : Expr SrcOO (.opt srInnerT :: srResT :: Γ2) (.opt srInnerT))
            (Q := fun ρ4 y => y = envHd ρ4)
            trivial (fun _ _ _ => trivial) (fun ρ4 _ _ => by cases ρ4; rfl))
          (Qa := fun ρ4 triple => envHd ρ4 = some triple)
          (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
        · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨_, _ | ⟨resSR, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
              exact ⟨hp4.1.1.2.1, fun _ hs => nomatch hs⟩)
        · exact pureAux_ret_noOps M (Γ := srInnerT :: .opt srInnerT :: srResT :: Γ2)
            (by dsimp [vpMk, vpId, vpVS, vpVR, vpTcur, ExprOps]; repeat constructor)
            (fun _ _ _ => by
              dsimp [compilePureAuxExpr, vpMk, vpId, vpVS, vpVR, vpTcur, exprFitsW]
              repeat constructor)
            (fun ρ5 hp5 _ => by
              rcases ρ5 with _ | ⟨⟨γ', σ', rs⟩, _ | ⟨inner, _ | ⟨resSR, _ | ⟨tn, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
              simp only [envHd_cons, envTl_cons] at hp5
              refine ⟨hp5.1.1.2.1, fun s1 hs1 => ?_⟩
              have hs1Eq := Option.some.inj (Option.some.inj hs1)
              subst hs1Eq
              have hsEq : tup.2.2.2.1 = sVal ρ := hp5.1.1.1.1.1.2.2.2.2.1.1
              have hcEq : tup.2.2.2.2 = cVal ρ := hp5.1.1.1.1.1.2.2.2.2.2.1
              have hresEq : resSR.1 = some (some (γ', σ', rs)) := hp5.1.2.trans (congrArg some hp5.2)
              have hmid := hp5.1.1.2.2 γ' σ' rs hresEq
              simp only [compilePureAuxExpr, Expr.v0, Expr.v4,
                mapVarAux_zero, mapVarAux_succ, vpMk, vpId, vpVS, vpVR, vpTcur,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hsEq, hcEq]
              exact ⟨hmid, fun _ => le_rfl⟩)
  · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp' ⊢
        refine ⟨hHk.hs_mono _ hp'.1.2.1, fun s1 hs1 => ?_⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get] at hs1
        have hs1Eq : tup.2.2.2.1 = s1 := Option.some.inj (Option.some.inj hs1)
        subst hs1Eq
        have hsEq : tup.2.2.2.1 = sVal ρ := hp'.1.2.2.2.2.1.1
        have hne : (cVal ρ).1.1 ≠ (sVal ρ).2.2.2.2.2.2 + 1 := by
          intro he
          have : false = true := hp'.2.trans (decide_eq_true he)
          exact Bool.noConfusion this
        refine ⟨hHk.vp_pre_mid _ hp'.1.2.2.2.2.1.2, fun hle => ?_⟩
        rw [hsEq]
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne))

theorem vRecvC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK}
    {B_sr B_fr B_cm : ℕ} (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (h2Fit : Fits w 2) (hEpFit : Fits w epCap) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (h : Expr SrcOO Γ hsT)
    (ctx : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (s : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (c : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
    (rec_ : Expr SrcOO Γ (.opt cRecTy)) {sVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
    {cVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote}
    {Bh Bctx Bp Bs Bc Brec : ℕ} (hh : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M h))
      (fun _ hv => HsPre hv) Bh)
    (hctx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctx))
      (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) Bctx)
    (hp : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M p))
      (fun _ _ => True) Bp)
    (hs : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s))
      (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c))
      (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc)
    (hrec : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M rec_))
      (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) Brec) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vRecvC hk h ctx p s c rec_)))
      (fun ρ res => HsPost res.2 ∧ ∀ s2 t' i' m', res.1 = some (some (s2, t', i', m')) →
        t' = (cVal ρ).1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧ VpPost s2 ∧ OutMsgOK t' i' m')
      ((Bh + (Bctx + (Bp + (Bs + (Bc + Brec))))) + (B_sr + B_fr)) := by
  have h1Fit : Fits w 1 := lt_of_le_of_lt (by norm_num : 1 ≤ 2) h2Fit
  dsimp only [vRecvC]
  refine (pureAux_bind M (pureAux_ret M (liftReE_pair hh
      (liftReE_pair hctx (liftReE_pair hp (liftReE_pair hs (liftReE_pair hc hrec))))))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let tupT : Ty SrcS := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT (.prod hct (.opt cRecTy)))))
  have hGuard : SessOK w enc A Wd
      (fun ρ' : Env (mapCtx M.fSort auxT (tupT :: Γ)) =>
        P (envTl ρ') ∧ HsPre (envHd ρ').1 ∧ GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ').2.1 ∧
          True ∧ ((envHd ρ').2.2.2.1 = sVal (envTl ρ') ∧ VpPre (envHd ρ').2.2.2.1) ∧
          ((envHd ρ').2.2.2.2.1 = cVal (envTl ρ') ∧ HdrCtOK (envHd ρ').2.2.2.2.1) ∧
          (∀ r, (envHd ρ').2.2.2.2.2 = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r))
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M
          (orE (sendsInE (vpId (.fst (.snd (.snd (.snd .v0)))))
              (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))))
            (.lt (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
              (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))))) :
            Expr SrcOO (tupT :: Γ) .bool)))
      (fun ρ' b => b = false → (cVal (envTl ρ')).1.1 ≤ (sVal (envTl ρ')).2.2.2.2.2.2 + 1) 0 :=
    pureAux_of_noOps M _ (by dsimp [orE, sendsInE, vpId, vpTcurNat, ExprOps]; repeat constructor)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp'
        refine exprFitsW_orE (exprFitsW_sendsInE h2Fit trivial trivial) ⟨⟨trivial, h1Fit, ?_⟩, trivial⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, vpTcurNat, Expr.eval, Env.get]
        exact fits_mono (hHk.tcur_succ_le _ hp'.2.2.2.2.1.2) hEpFit)
      (fun ρ' hp' _ hb => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp' ⊢
        change (orE (compilePureAuxExpr M (sendsInE (vpId (.fst (.snd (.snd (.snd .v0)))))
              (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))))))
            (compilePureAuxExpr M (.lt (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
                (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))))))).eval (.cons tup ρ) =
          false at hb
        rw [eval_orE, Bool.or_eq_false_iff] at hb
        have hb2 := hb.2
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, vpTcurNat, Expr.eval, Env.get] at hb2
        have hnotlt : ¬ (tup.2.2.2.1.2.2.2.2.2.2 + 1 < tup.2.2.2.2.1.1.1) := of_decide_eq_false hb2
        rw [hp'.2.2.2.2.1.1, hp'.2.2.2.2.2.1.1] at hnotlt
        exact Nat.not_lt.mp hnotlt)
  refine (pureAux_iteC M (Bb := 0) (Bbody := B_sr + B_fr) hGuard ?_ ?_).conseq
    (fun ρ' ⟨hP, h1, h2, h3, h4, h5, h6⟩ => ⟨hP, h1, h2, h3, h4, h5, h6⟩) (fun _ _ _ h => h) (by omega)
  · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        exact ⟨hHk.hs_mono _ hp'.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
  · let step1ResT : Ty SrcS := .prod (.opt (.opt vpT)) hsT
    have hStep1 := vRecvStep1C_step_sessOK M hk hHk h1Fit hEpFit (Γ := tupT :: Γ)
      (P := fun ρ' =>
        (P (envTl ρ') ∧ HsPre (envHd ρ').1 ∧ GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ').2.1 ∧
          True ∧ ((envHd ρ').2.2.2.1 = sVal (envTl ρ') ∧ VpPre (envHd ρ').2.2.2.1) ∧
          ((envHd ρ').2.2.2.2.1 = cVal (envTl ρ') ∧ HdrCtOK (envHd ρ').2.2.2.2.1) ∧
          (∀ r, (envHd ρ').2.2.2.2.2 = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r)) ∧
        ((false = false) → (cVal (envTl ρ')).1.1 ≤ (sVal (envTl ρ')).2.2.2.2.2.2 + 1))
      (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; exact haux ρ hp'.1.1)
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd (.snd .v0)))))
      (sVal := fun ρ' => sVal (envTl ρ'))
      (cVal := fun ρ' => cVal (envTl ρ'))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.1.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.1.2.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.1.2.2.2.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.1.2.2.2.2.2.1))
    refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + 0)))) + B_sr) (Bk := B_fr) hStep1 ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    refine (pureAux_caseOptC M (Γ := step1ResT :: tupT :: Γ) (a := .opt vpT) (Be := 0) (Bbody := B_fr)
      (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO (step1ResT :: tupT :: Γ) (.opt (.opt vpT)))
        (Q := fun ρ2 y => y = (envHd ρ2).1)
        trivial (fun _ _ _ => trivial) (fun ρ2 _ _ => by cases ρ2; rfl))
      (Qa := fun ρ2 step1Inner => (envHd ρ2).1 = some step1Inner)
      (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add B_fr).le
    · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
          exact ⟨hp2.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
    · refine (pureAux_caseOptC M (Γ := .opt vpT :: step1ResT :: tupT :: Γ) (a := vpT) (Be := 0) (Bbody := B_fr)
        (pureAux_of_noOps M (.var .zero : Expr SrcOO (.opt vpT :: step1ResT :: tupT :: Γ) (.opt vpT))
          (Q := fun ρ3 y => y = envHd ρ3)
          trivial (fun _ _ _ => trivial) (fun ρ3 _ _ => by cases ρ3; rfl))
        (Qa := fun ρ3 s1 => envHd ρ3 = some s1)
        (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add B_fr).le
      · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
          (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            exact ⟨hp3.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
      · refine (pureAux_caseOptC M (Γ := vpT :: .opt vpT :: step1ResT :: tupT :: Γ) (a := rsvT)
          (Be := 0) (Bbody := B_fr)
          (pureAux_of_noOps M (.tget (vpVR .v0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd
                (.var (.succ (.succ (.succ .zero))))))))))) :
              Expr SrcOO (vpT :: .opt vpT :: step1ResT :: tupT :: Γ) (.opt rsvT))
            (Q := fun ρ4 y =>
              y = (envHd ρ4).2.2.2.1 (cVal (envTl (envTl (envTl (envTl ρ4))))).1.1)
            (by dsimp [vpVR, ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp [compilePureAuxExpr, vpVR, exprFitsW]; trivial)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ | ⟨tup, ρ⟩⟩⟩⟩
              simp only [envHd_cons, envTl_cons] at hp4 ⊢
              dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, vpVR, Expr.eval, Env.get]
              rw [hp4.1.1.1.1.2.2.2.2.2.1.1]))
          (Qa := fun ρ4 v =>
            (envHd ρ4).2.2.2.1 (cVal (envTl (envTl (envTl (envTl ρ4))))).1.1 = some v)
          (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add B_fr).le
        · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
              exact ⟨hp4.1.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
        · let Γ5 : List (Ty SrcS) := rsvT :: vpT :: .opt vpT :: step1ResT :: tupT :: Γ
          let fsInnerT : Ty SrcS := .prod rsvT (.prod .nat (.base .msg))
          let fsResT : Ty SrcS := .prod (.opt (.opt fsInnerT)) hsT
          let v4 : Var Γ5 tupT := .succ (.succ (.succ (.succ .zero)))
          let P5 : Env (mapCtx M.fSort auxT Γ5) → Prop := fun ρ5 =>
            let ρ4 := envTl ρ5
            let ρ3 := envTl ρ4
            let ρ2 := envTl ρ3
            let ρ1 := envTl ρ2
            ((((((P (envTl ρ1) ∧ HsPre (envHd ρ1).1 ∧
              GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ1).2.1 ∧
              True ∧ ((envHd ρ1).2.2.2.1 = sVal (envTl ρ1) ∧ VpPre (envHd ρ1).2.2.2.1) ∧
              ((envHd ρ1).2.2.2.2.1 = cVal (envTl ρ1) ∧ HdrCtOK (envHd ρ1).2.2.2.2.1) ∧
              (∀ r, (envHd ρ1).2.2.2.2.2 = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r)) ∧
              ((false = false) → (cVal (envTl ρ1)).1.1 ≤ (sVal (envTl ρ1)).2.2.2.2.2.2 + 1)) ∧
              (HsPost (envHd ρ2).2 ∧ ∀ s1, (envHd ρ2).1 = some (some s1) →
                VpMid s1 ∧ ((cVal (envTl ρ1)).1.1 ≤ (sVal (envTl ρ1)).2.2.2.2.2.2 + 1 →
                  (cVal (envTl ρ1)).1.1 ≤ s1.2.2.2.2.2.2))) ∧
              (envHd ρ2).1 = some (envHd ρ3)) ∧
              envHd ρ3 = some (envHd ρ4)) ∧
              (envHd ρ4).2.2.2.1 (cVal (envTl ρ1)).1.1 = some (envHd ρ5))
          have hFs := hHk.fsRecv_ok (Γ' := Γ5) (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.snd (.var v4)))
            (.fst (.snd (.snd (.var v4))))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd (.var v4))))))))
            (.var .zero)
            (.fst (.fst (.snd (.snd (.snd (.snd (.var v4)))))))
            (.snd (.fst (.snd (.snd (.snd (.snd (.var v4)))))))
            (.snd (.snd (.snd (.snd (.snd (.var v4))))))
            (P := P5)
            (s1Val := fun ρ5 => envHd (envTl ρ5))
            (cVal := fun ρ5 => cVal (envTl (envTl (envTl (envTl (envTl ρ5))))))
            (fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
              exact haux ρ hp5.1.1.1.1.1.1)
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                exact hp5.1.1.1.2.1))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                exact hp5.1.1.1.1.1.2.2.1))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨v, _ | ⟨s1, _ | ⟨si, _ | ⟨st1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                dsimp only [P5] at hp5
                simp only [envHd_cons, envTl_cons] at hp5 ⊢
                dsimp [compilePureAuxExpr, v4, mapVarAux, Expr.eval, Env.get]
                have hstEq : st1.1 = some (some s1) := hp5.1.1.2.trans (congrArg some hp5.1.2)
                have hs1Ok := hp5.1.1.1.2.2 s1 hstEq
                exact ⟨congrArg (fun x => x.1.1) hp5.1.1.1.1.1.2.2.2.2.2.1.1,
                  (congrArg (fun x => x.1.1) hp5.1.1.1.1.1.2.2.2.2.2.1.1).trans_le
                    (hs1Ok.2 (hp5.1.1.1.1.2 trivial))⟩))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by rcases ρ5 with _ | ⟨_, _⟩; exact hp5.2))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                dsimp only [P5] at hp5
                simp only [envHd_cons, envTl_cons] at hp5 ⊢
                dsimp [compilePureAuxExpr, v4, mapVarAux, Expr.eval, Env.get]
                exact congrArg Prod.fst hp5.1.1.1.1.1.2.2.2.2.2.1.1))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                dsimp only [P5] at hp5
                simp only [envHd_cons, envTl_cons] at hp5 ⊢
                dsimp [compilePureAuxExpr, v4, mapVarAux, Expr.eval, Env.get]
                exact congrArg Prod.snd hp5.1.1.1.1.1.2.2.2.2.2.1.1))
            (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                dsimp only [P5] at hp5
                simp only [envHd_cons, envTl_cons] at hp5 ⊢
                dsimp [compilePureAuxExpr, v4, mapVarAux, Expr.eval, Env.get]
                exact hp5.1.1.1.1.1.2.2.2.2.2.2))
            (fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨v, _ | ⟨s1, _ | ⟨si, _ | ⟨st1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
              dsimp only [P5] at hp5
              simp only [envHd_cons, envTl_cons] at hp5
              have hstEq : st1.1 = some (some s1) := hp5.1.1.2.trans (congrArg some hp5.1.2)
              have hs1Ok := hp5.1.1.1.2.2 s1 hstEq
              exact ⟨hs1Ok.1, hp5.1.1.1.1.1.2.2.2.2.2.1.1 ▸ hp5.1.1.1.1.1.2.2.2.2.2.1.2,
                hs1Ok.2 (hp5.1.1.1.1.2 trivial)⟩)
          refine (pureAux_bind M (Bc := B_fr) (Bk := 0) hFs ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero B_fr).le
          refine (pureAux_caseOptC M (Γ := fsResT :: Γ5) (a := .opt fsInnerT) (Be := 0) (Bbody := 0)
            (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO (fsResT :: Γ5) (.opt (.opt fsInnerT)))
              (Q := fun ρ6 y => y = (envHd ρ6).1)
              trivial (fun _ _ _ => trivial) (fun ρ6 _ _ => by cases ρ6; rfl))
            (Qa := fun ρ6 resI => (envHd ρ6).1 = some resI)
            (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
          · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
              (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
              (fun ρ6 hp6 _ => by
                rcases ρ6 with _ | ⟨_, _⟩
                exact ⟨hp6.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
          · refine (pureAux_caseOptC M (Γ := .opt fsInnerT :: fsResT :: Γ5) (a := fsInnerT) (Be := 0) (Bbody := 0)
              (pureAux_of_noOps M (.var .zero : Expr SrcOO (.opt fsInnerT :: fsResT :: Γ5) (.opt fsInnerT))
                (Q := fun ρ7 y => y = envHd ρ7)
                trivial (fun _ _ _ => trivial) (fun ρ7 _ _ => by cases ρ7; rfl))
              (Qa := fun ρ7 outTup => envHd ρ7 = some outTup)
              (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
            · exact pureAux_ret_noOps M (by dsimp [ExprOps]; repeat constructor)
                (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
                (fun ρ7 hp7 _ => by
                  rcases ρ7 with _ | ⟨_, _ | ⟨_, _⟩⟩
                  exact ⟨hp7.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩)
            · exact pureAux_ret_noOps M (Γ := fsInnerT :: .opt fsInnerT :: fsResT :: Γ5)
                (by dsimp [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, ExprOps]
                    repeat constructor)
                (fun _ _ _ => by
                  dsimp [compilePureAuxExpr, vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ,
                    vpTcur, vpTcurNat, exprFitsW]
                  repeat constructor)
                (fun ρ8 hp8 _ => by
                  rcases ρ8 with _ | ⟨⟨v', idx, mOut⟩, _ | ⟨resI, _ | ⟨resF, _ | ⟨v, _ |
                    ⟨s1, _ | ⟨si, _ | ⟨st1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩⟩⟩
                  dsimp only [P5] at hp8
                  simp only [envHd_cons, envTl_cons] at hp8
                  simp only [compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v4, Expr.v7,
                    mapVarAux_zero, mapVarAux_succ, vpSetVR, vpMk,
                    vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, Expr.eval,
                    Env.get_cons_zero, Env.get_cons_succ]
                  refine ⟨hp8.1.1.2.1, fun s2 t' i' m' hs2 => ?_⟩
                  have heq := Option.some.inj (Option.some.inj hs2)
                  rcases Prod.mk.inj heq with ⟨hs2Eq, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨htEq, hrest2⟩
                  rcases Prod.mk.inj hrest2 with ⟨hiEq, hmEq⟩
                  subst hs2Eq; subst htEq; subst hiEq; subst hmEq
                  have hresEq : resF.1 = some (some (v', idx, mOut)) := hp8.1.2.trans (congrArg some hp8.2)
                  have hsEq : tup.2.2.2.1 = sVal ρ := hp8.1.1.1.1.1.1.1.1.2.2.2.2.1.1
                  have hsPre : VpPre tup.2.2.2.1 := hp8.1.1.1.1.1.1.1.1.2.2.2.2.1.2
                  have hcEq : tup.2.2.2.2.1 = cVal ρ := hp8.1.1.1.1.1.1.1.1.2.2.2.2.2.1.1
                  have htLe : (cVal ρ).1.1 ≤ epCap :=
                    (hp8.1.1.1.1.1.1.1.2 trivial).trans (hsEq ▸ hHk.tcur_succ_le _ hsPre)
                  have hfOut := hp8.1.1.2.2 v' idx mOut hresEq
                  simp only [hcEq]
                  exact ⟨rfl, htLe, hfOut.1, hfOut.2.2, hfOut.2.1⟩)

theorem commitEC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1)) {epCap idxCap maxAccCap used : ℕ}
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK} {B_sr B_fr B_cm : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (s : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (old new : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (pos : Expr SrcOO Γ posTy) {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    {sVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))).denote}
    (hesNo : ExprOps (fun _ => False) es) (hsNo : ExprOps (fun _ => False) s) (hpNo : ExprOps (fun _ => False) p)
    (holdNo : ExprOps (fun _ => False) old) (hnewNo : ExprOps (fun _ => False) new)
    (hposNo : ExprOps (fun _ => False) pos)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hsFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M s) ρ)
    (hpFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M p) ρ)
    (holdFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M old) ρ)
    (hnewFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M new) ρ)
    (hposFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M pos) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      (compilePureAuxExpr M s).eval ρ = sVal ρ ∧
      HsPost (esVal ρ).2.1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (sVal ρ) ∧
      VpPre ((compilePureAuxExpr M old).eval ρ) ∧
      VpPost ((compilePureAuxExpr M new).eval ρ) ∧
      ((compilePureAuxExpr M pos).eval ρ).2.1 ≤ epCap ∧
      ((compilePureAuxExpr M pos).eval ρ).2.2 ≤ maxAccCap) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (commitEC hk L es s p old new pos)))
      (fun ρ res =>
        res.2.1 = (esVal ρ).1 ∧ HsPost res.2.2.1 ∧
        (res.1 = none ∧ res.2.2.2 = true ∨ ∃ s_acc, res.1 = some s_acc ∧ res.2.2.2 = (esVal ρ).2.2 ∧
           s_acc.2.2.1 = (sVal ρ).2.2.1 ∧
           GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK s_acc))
      B_cm := by
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let tupT : Ty SrcS := .prod (esTy vpT hsT) (.prod (cGsTy vpT) (.prod .bool (.prod vpT vpT)))
  dsimp only [commitEC]
  let cmResT : Ty SrcS := .prod (.opt vpT) hsT
  refine (pureAux_bind M (Bc := 0) (Bk := B_cm)
    (Qa := fun ρ (tup : (mapTy M.fSort tupT).denote) =>
      tup.1 = esVal ρ ∧ HsPost (esVal ρ).2.1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK tup.2.1 ∧
      tup.2.1.2.2.1 = (sVal ρ).2.2.1 ∧
      VpPre tup.2.2.2.1 ∧ VpPost tup.2.2.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es (.pair (cAcceptE L s p new pos) (.pair p (.pair old new))))
      ⟨hesNo, exprOps_false_cAcceptE L hsNo hpNo hnewNo hposNo, hpNo, holdNo, hnewNo⟩
      (fun ρ hp hρ =>
        ⟨hesFit ρ hp hρ, exprFitsW_cAcceptE M L hL hL1 s p new pos ρ
            (hsFit ρ hp hρ) (hpFit ρ hp hρ) (hnewFit ρ hp hρ) (hposFit ρ hp hρ),
          hpFit ρ hp hρ, holdFit ρ hp hρ, hnewFit ρ hp hρ⟩)
      (fun ρ hp hρ => by
        obtain ⟨hesE, hsE, hHs, hGsEs, hGsS, hOld, hNew, hpEp, hpIdx⟩ := hPre ρ hp hρ
        have hGsPost : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK ((compilePureAuxExpr M s).eval ρ) :=
          hsE ▸ hGsS.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
        have hGsAcc : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK
            ((compilePureAuxExpr M (cAcceptE L s p new pos)).eval ρ) :=
          gsOK_cAcceptE M L s p new pos ρ hGsPost hNew hpEp hpIdx
        have hWinAcc : ((compilePureAuxExpr M (cAcceptE L s p new pos)).eval ρ).2.2.1 = (sVal ρ).2.2.1 := by
          dsimp [cAcceptE, cDeleteE, cGsMk, cGsWin, compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
          exact congrArg (fun g => g.2.2.1) hsE
        exact ⟨hesE, hHs, hGsEs, hGsAcc, hWinAcc, hOld, hNew⟩)))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add B_cm).le
  have hCm := hHk.commit_ok (Γ' := tupT :: Γ) (esH (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
    (P := fun ρ' : Env (mapCtx M.fSort auxT (tupT :: Γ)) =>
      P (envTl ρ') ∧
      ((envHd ρ').1 = esVal (envTl ρ') ∧ HsPost (esVal (envTl ρ')).2.1 ∧
       GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ')).1 ∧
       GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK (envHd ρ').2.1 ∧
       (envHd ρ').2.1.2.2.1 = (sVal (envTl ρ')).2.2.1 ∧
       VpPre (envHd ρ').2.2.2.1 ∧ VpPost (envHd ρ').2.2.2.2))
    (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; exact haux ρ hp'.1)
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp'
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esH, Expr.eval, Env.get]
        rw [hp'.2.1]; exact hp'.2.2.1))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨_, _⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        exact hp'.2.2.2.2.1))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨_, _⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        exact hp'.2.2.2.2.2.2.1))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨_, _⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        exact hp'.2.2.2.2.2.2.2))
  refine (pureAux_bind M (Bc := B_cm) (Bk := 0) hCm ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero B_cm).le
  refine (pureAux_caseOptC M (Γ := cmResT :: tupT :: Γ) (a := vpT) (Be := 0) (Bbody := 0)
    (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO (cmResT :: tupT :: Γ) (.opt vpT))
      (Q := fun ρ2 y => y = (envHd ρ2).1)
      trivial (fun _ _ _ => trivial) (fun ρ2 _ _ => by cases ρ2; rfl))
    (Qa := fun ρ2 new' => (envHd ρ2).1 = some new')
    (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  · exact pureAux_ret_noOps M
      (by dsimp [esMk, esG, ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, esMk, esG, exprFitsW]; trivial)
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨resC, _ | ⟨tup, ρ⟩⟩
        simp only [envHd_cons, envTl_cons] at hp2
        dsimp [compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, esMk, esG, Expr.eval, Env.get]
        exact ⟨congrArg Prod.fst hp2.1.1.2.1, hp2.1.2.1, Or.inl ⟨rfl, rfl⟩⟩)
  · exact pureAux_ret_noOps M (Γ := vpT :: cmResT :: tupT :: Γ)
      (by dsimp [cGsSetStP, cGsMk, pSet, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL,
            cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, esMk, esG, esAbort,
            ExprOps]
          repeat constructor)
      (fun _ _ _ => by
        dsimp [compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux,
          cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
          cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
          esMk, esG, esAbort, exprFitsW]
        exact ⟨⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial trivial,
          by repeat constructor⟩, by repeat constructor⟩)
      (fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨new', _ | ⟨resC, _ | ⟨tup, ρ⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at hp3 ⊢
        have hNewOk := hp3.1.2.2 new' hp3.2
        have hGsSt := hp3.1.1.2.2.2.2.1.setStP tup.2.2.1 new' hNewOk
        dsimp [compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux, cGsSetStP, cGsMk, pSet,
          cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc,
          cGsLeaks, cGsCorrs, esMk, esG, esAbort, Expr.eval, Env.get]
        refine ⟨congrArg Prod.fst hp3.1.1.2.1, hp3.1.2.1, Or.inr ⟨_, rfl,
          congrArg (fun x => x.2.2) hp3.1.1.2.1, hp3.1.1.2.2.2.2.2.1, hGsSt⟩⟩)


/-- Lift a 1-point `RecvHooksSOK` (`HsOK → HsOK`) to a 2-point `RecvHooksStepSOK`. -/
theorem RecvHooksSOK.toStep {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT}
    {γvT svT ssvT rsvT hsT : Ty SrcS} {hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT}
    {epCap idxCap maxAccCap used : ℕ} {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK} {B_sr B_fr B_cm : ℕ}
    (h : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm) :
    RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm where
  hs_mono _ hh := hh
  vp_pre_mid := h.vp_pre_mid
  vp_mid_post := h.vp_mid_post
  tcur_succ_le := h.tcur_succ_le
  startRecv_ok := h.startRecv_ok
  fsRecv_ok := h.fsRecv_ok
  commit_ok := h.commit_ok

/-- **`vRecvStep1C_sessOK`**: establishes `HsOK res.2` and, whenever `res.1 = some (some s1)`,
`VpMid s1` together with `(cVal ρ).1.1 ≤ s1.tcur` (whenever `(cVal ρ).1.1 ≤ (sVal ρ).tcur + 1`).
Dynamic budget: **`(Bh + (Bctx + (Bp + (Bs + Bc)))) + B_sr`**. -/
theorem vRecvStep1C_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop} {B_sr B_fr B_cm : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (h1Fit : Fits w 1) (hEpFit : Fits w epCap) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (h : Expr SrcOO Γ hsT)
    (ctx : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (s : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (c : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
    {sVal : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT)).denote}
    {cVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote}
    {Bh Bctx Bp Bs Bc : ℕ} (hh : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M h))
      (fun _ hv => HsOK hv) Bh)
    (hctx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctx))
      (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) Bctx)
    (hp : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M p))
      (fun _ _ => True) Bp)
    (hs : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s))
      (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c))
      (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vRecvStep1C hk h ctx p s c)))
      (fun ρ res => HsOK res.2 ∧ ∀ s1, res.1 = some (some s1) →
        VpMid s1 ∧ ((cVal ρ).1.1 ≤ (sVal ρ).2.2.2.2.2.2 + 1 → (cVal ρ).1.1 ≤ s1.2.2.2.2.2.2))
      ((Bh + (Bctx + (Bp + (Bs + Bc)))) + B_sr) :=
  vRecvStep1C_step_sessOK M hk hHk.toStep h1Fit hEpFit haux h ctx p s c hh hctx hp hs hc

/-- **`vRecvC_sessOK`**: runs the parity/skip guard (`0` work), `vRecvStep1C` (`B_sr`), table
lookup (`0` work), and `hk.fsRecv` (`B_fr`). Dynamic budget:
**`(Bh + (Bctx + (Bp + (Bs + (Bc + Brec))))) + (B_sr + B_fr)`**. -/
theorem vRecvC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop} {B_sr B_fr B_cm : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (h2Fit : Fits w 2) (hEpFit : Fits w epCap) {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ))) (h : Expr SrcOO Γ hsT)
    (ctx : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (s : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (c : Expr SrcOO Γ (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
    (rec_ : Expr SrcOO Γ (.opt cRecTy)) {sVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote}
    {cVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote}
    {Bh Bctx Bp Bs Bc Brec : ℕ} (hh : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M h))
      (fun _ hv => HsOK hv) Bh)
    (hctx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M ctx))
      (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) Bctx)
    (hp : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M p))
      (fun _ _ => True) Bp)
    (hs : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M s))
      (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c))
      (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc)
    (hrec : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M rec_))
      (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) Brec) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (vRecvC hk h ctx p s c rec_)))
      (fun ρ res => HsOK res.2 ∧ ∀ s2 t' i' m', res.1 = some (some (s2, t', i', m')) →
        t' = (cVal ρ).1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧ VpPost s2 ∧ OutMsgOK t' i' m')
      ((Bh + (Bctx + (Bp + (Bs + (Bc + Brec))))) + (B_sr + B_fr)) :=
  vRecvC_step_sessOK M hk hHk.toStep h2Fit hEpFit haux h ctx p s c rec_ hh hctx hp hs hc hrec

/-- **`commitEC_sessOK`**: applies op-free `cAcceptE L s p new pos` (`0` work, preserving `GsOK`
via `OuterDFEnginePureSOK.gsOK_cAcceptE`) followed by `hk.commit` (`B_cm`). -/
theorem commitEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1)) {epCap idxCap maxAccCap used : ℕ} {AuxOK : auxT.denote → Prop}
    {VpPre VpMid VpPost : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop} {B_sr B_fr B_cm : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (s : Expr SrcOO Γ (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)))
    (p : Expr SrcOO Γ .bool) (old new : Expr SrcOO Γ (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT))
    (pos : Expr SrcOO Γ posTy) {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    {sVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))).denote}
    (hesNo : ExprOps (fun _ => False) es) (hsNo : ExprOps (fun _ => False) s) (hpNo : ExprOps (fun _ => False) p)
    (holdNo : ExprOps (fun _ => False) old) (hnewNo : ExprOps (fun _ => False) new)
    (hposNo : ExprOps (fun _ => False) pos)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hsFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M s) ρ)
    (hpFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M p) ρ)
    (holdFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M old) ρ)
    (hnewFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M new) ρ)
    (hposFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M pos) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      (compilePureAuxExpr M s).eval ρ = sVal ρ ∧
      HsOK (esVal ρ).2.1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (sVal ρ) ∧
      VpPre ((compilePureAuxExpr M old).eval ρ) ∧
      VpPost ((compilePureAuxExpr M new).eval ρ) ∧
      ((compilePureAuxExpr M pos).eval ρ).2.1 ≤ epCap ∧
      ((compilePureAuxExpr M pos).eval ρ).2.2 ≤ maxAccCap) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (commitEC hk L es s p old new pos)))
      (fun ρ res =>
        res.2.1 = (esVal ρ).1 ∧ HsOK res.2.2.1 ∧
        (res.1 = none ∧ res.2.2.2 = true ∨ ∃ s_acc, res.1 = some s_acc ∧ res.2.2.2 = (esVal ρ).2.2 ∧
           s_acc.2.2.1 = (sVal ρ).2.2.1 ∧
           GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK s_acc))
      B_cm :=
  commitEC_step_sessOK M hk L hL hL1 hHk.toStep haux es s p old new pos
    hesNo hsNo hpNo holdNo hnewNo hposNo hesFit hsFit hpFit holdFit hnewFit hposFit hPre

end CoreSubroutines

/-! ## §3. Outer receive-oracle handlers (`deliverEC`, `injectEC`, `deliverForgeEC`, `B1` variants) -/

section OuterHandlers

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

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt}
  {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase}
  {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → Mty → SS × Ety}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool}
  {eqM : Mty → Mty → Bool} {eqE : Ety → Ety → Bool}
  {lamB : Ibase} {defaultE : Ety}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE

/-- **Receive-side pure-op (`eqT`, `eqE`, `eqM`) `SessOK` bundle** shared across all 5 outer
receive handlers (`deliverEC`, `injectEC`, `deliverForgeEC`, `injectECB1`, `deliverForgeECB1`). -/
structure RecvOpSOK
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    (epCap maxAccCap : ℕ) (AuxOK : auxT.denote → Prop)
    (RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop)
    (HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop)
    (OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop)
    (EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop)
    (EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop)
    (EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop)
    (B_eqT B_eqE B_eqM : ℕ) : Prop where
  eqT_rec : ∀ r c x y aux, AuxOK aux → RecOK r → HdrCtOK c →
    r.2.2.1.2 = some x → c.1.2 = some y → EqTPre x y aux
  eqT_hdr : ∀ c₁ c₂ x y aux, AuxOK aux → HdrCtOK c₁ → HdrCtOK c₂ →
    c₁.1.2 = some x → c₂.1.2 = some y → EqTPre x y aux
  eqE_rec : ∀ r c aux, AuxOK aux → RecOK r → HdrCtOK c → EqEPre r.2.2.2 c.2 aux
  eqM_out : ∀ t' i' m' r aux, AuxOK aux → t' ≤ epCap → i' ≤ maxAccCap →
    OutMsgOK t' i' m' → RecOK r → EqMPre m' r.2.1 aux
  heqT : SessOK w enc A Wd
    (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
      EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
    (lRE I hw0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT
  heqE : SessOK w enc A Wd
    (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
      EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
    (lRE I hw0 (M.opMacro .eqE)) (fun _ _ => True) B_eqE
  heqM : SessOK w enc A Wd
    (fun ρ : Env [.prod (mapTy M.fSort (.base .msg)) (mapTy M.fSort (.base .msg)), auxT] =>
      EqMPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
    (lRE I hw0 (M.opMacro .eqM)) (fun _ _ => True) B_eqM

/-- **Standard postcondition on `(out, es')` for all 5 outer receive handlers**:
* `GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK es'.1` (unchanged `epCap`, `idxCap`,
  `maxAccCap`, and `used`!);
* `HsOK es'.2.1`;
* monotonicity of `cGsWin` (`es0.1.2.2.1 = true → es'.1.2.2.1 = true`) and `esAbort`
  (`es0.2.2 = true → es'.2.2 = true`);
* early-exit identity when already aborted or won:
  `(es0.2.2 = true ∨ es0.1.2.2.1 = true) → out = none ∧ es' = es0`;
* accepted-output bounds on `some (.inr (t', i', mOut))`:
  `t' ≤ epCap ∧ i' ≤ maxAccCap ∧ (∀ m', mOut = some m' → OutMsgOK t' i' m')`. -/
@[expose] def RecvOutPost
    {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)} (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops)
      I₁ (withAtomicSmp I) auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (epCap idxCap maxAccCap used : ℕ) (VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop)
    (HsOK : (mapTy M.fSort hsT).denote → Prop)
    (RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop)
    (OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop)
    (es0 : (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT)).denote)
    (res : (mapTy M.fSort (.prod (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
        (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))).denote) : Prop :=
  GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1 ∧
  HsOK res.2.2.1 ∧
  (es0.1.2.2.1 = true → res.2.1.2.2.1 = true) ∧
  (es0.2.2 = true → res.2.2.2 = true) ∧
  ((es0.2.2 = true ∨ es0.1.2.2.1 = true) → res.1 = none ∧ res.2 = es0) ∧
  (∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
    t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m')

omit [BitCodec Pt] in
private theorem recvOutPost_of_active {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    {epCap idxCap maxAccCap used : ℕ} {VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {es0 : (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT)).denote}
    {res : (mapTy M.fSort (.prod (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
        (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))).denote}
    (hab : es0.2.2 = false) (hwin : es0.1.2.2.1 = false)
    (hGs : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1) (hHs : HsOK res.2.2.1)
    (hOut : ∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
      t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') :
    RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK es0 res :=
  ⟨hGs, hHs, fun h => Bool.noConfusion (hwin.symm.trans h), fun h => Bool.noConfusion (hab.symm.trans h),
    fun h => h.elim (fun h1 => Bool.noConfusion (hab.symm.trans h1))
      (fun h2 => Bool.noConfusion (hwin.symm.trans h2)),
    hOut⟩

omit [BitCodec Pt] in
private theorem recvOutPost_idle_step {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    {epCap idxCap maxAccCap used : ℕ} {VpPre VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop} (hVp : ∀ v, VpPre v → VpPost v)
    {es0 : (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT)).denote}
    (hGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK es0.1) (hHs : HsPost es0.2.1) :
    RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK es0 (none, es0) :=
  ⟨hGs.mono le_rfl le_rfl le_rfl le_rfl hVp, hHs, id, id, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => nomatch h⟩

omit [BitCodec Pt] in
private theorem recvOutPost_of_active_step {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    {epCap idxCap maxAccCap used : ℕ} {VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {es0 : (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) hsT)).denote}
    {res : (mapTy M.fSort (.prod (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
        (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))).denote}
    (hab : es0.2.2 = false) (hwin : es0.1.2.2.1 = false)
    (hGs : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1) (hHs : HsPost res.2.2.1)
    (hOut : ∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
      t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') :
    RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK es0 res :=
  ⟨hGs, hHs, fun h => Bool.noConfusion (hwin.symm.trans h), fun h => Bool.noConfusion (hab.symm.trans h),
    fun h => h.elim (fun h1 => Bool.noConfusion (hab.symm.trans h1))
      (fun h2 => Bool.noConfusion (hwin.symm.trans h2)),
    hOut⟩

/-- `deliverEC` `SessOK` rule advancing `HsPre → HsPost`. -/
theorem deliverEC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L maxSkip : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverEC hk L maxSkip cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v :=
    fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let tupT : Ty SrcS := .prod esT (.prod .bool hct)
  let Γ1 : List (Ty SrcS) := tupT :: Γ
  let Bbody := used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM
  dsimp only [deliverEC]
  refine (pureAux_bind M (Bc := 0) (Bk := Bbody)
    (Qa := fun ρ (tup : (mapTy M.fSort tupT).denote) =>
      tup.1 = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK tup.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es arg) ⟨hesNo, hargNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, hargFit ρ hp hρ⟩)
      (fun ρ hp hρ => hPre ρ hp hρ)))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add Bbody).le
  have hAbWin : SessOK w enc A Wd
      (fun ρ1 : Env (mapCtx M.fSort auxT Γ1) =>
        P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
          GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ1)).1 ∧
          HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2)
      (lRE I hw0 (compilePureAuxExpr M (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0))) : Expr SrcOO Γ1 .bool)))
      (fun ρ1 b => b = ((esVal (envTl ρ1)).2.2 || (esVal (envTl ρ1)).1.2.2.1)) 0 :=
    pureAux_of_noOps M _ (by dsimp [orE, esAbort, cGsWin, esG, ExprOps]; repeat constructor)
      (fun _ _ _ => exprFitsW_orE trivial trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1 ⊢
        change (orE (compilePureAuxExpr M (esAbort (.fst .v0)))
          (compilePureAuxExpr M (cGsWin (esG (.fst .v0))))).eval (.cons tup ρ) = _
        rw [eval_orE]
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esAbort, cGsWin, esG, Expr.eval, Env.get]
        rw [hp1.2.1])
  refine (pureAux_iteC M (Bb := 0) (Bbody := Bbody) hAbWin ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add Bbody).le
  · exact pureAux_ret_noOps M (Γ := Γ1)
      (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        rw [hp1.1.2.1]
        exact recvOutPost_idle_step M hVpPrePost hp1.1.2.2.1 (hHk.hs_mono _ hp1.1.2.2.2.1))
  · let P1 : Env (mapCtx M.fSort auxT Γ1) → Prop := fun ρ1 =>
      (P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ1)).1 ∧
        HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2) ∧
      false = ((esVal (envTl ρ1)).2.2 || (esVal (envTl ρ1)).1.2.2.1)
    have hInTr := cInTransitE_sessOK M (Γ := Γ1) (P := P1) L hLFit
      (s := esG (.fst .v0)) (qp := otherE (.fst (.snd .v0))) (c := .snd (.snd .v0))
      (Qc := fun _ cv => HdrCtOK cv)
      (pureAux_of_noOps M _ (by dsimp [esG, ExprOps]; trivial) (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esG, Expr.eval, Env.get]
          exact hp1.1.2.1 ▸ hp1.1.2.2.1))
      (pureAux_of_noOps M _ (by dsimp [otherE, ExprOps]; trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (pureAux_of_noOps M _ (by dsimp [ExprOps]; trivial) (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.1.2.2.2.2))
      (fun ρ1 r cval x y hp1 hr hc hrx hcy => by
        rcases ρ1 with _ | ⟨_, ρ⟩
        exact hOps.eqT_rec r cval x y _ (haux ρ hp1.1.1) hr hc hrx hcy)
      (fun ρ1 r cval hp1 hr hc => by
        rcases ρ1 with _ | ⟨_, ρ⟩
        exact hOps.eqE_rec r cval _ (haux ρ hp1.1.1) hr hc)
      hOps.heqT hOps.heqE
    let Brest := (B_sr + B_fr) + B_cm + B_eqM
    refine (pureAux_caseOptC M (Γ := Γ1) (a := cRecTy)
      (Be := (0 + (0 + 0)) + used * (B_eqT + B_eqE)) (Bbody := Brest)
      hInTr
      (Qa := fun _ r1 => r1.1.2.1 ≤ epCap ∧ r1.1.2.2 ≤ maxAccCap ∧ RecOK r1)
      (fun _ r1 _ hr => hr r1 rfl) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [Bbody, Brest]; omega)
    · exact pureAux_ret_noOps M (Γ := Γ1)
        (by dsimp [ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp only [P1] at hp1
          simp only [envHd_cons, envTl_cons] at hp1
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
          rw [hp1.1.1.2.1]
          exact recvOutPost_idle_step M hVpPrePost hp1.1.1.2.2.1 (hHk.hs_mono _ hp1.1.1.2.2.2.1))
    · let Γ2 : List (Ty SrcS) := cRecTy :: Γ1
      let P2 : Env (mapCtx M.fSort auxT Γ2) → Prop := fun ρ2 =>
        P1 (envTl ρ2) ∧ ((envHd ρ2).1.2.1 ≤ epCap ∧ (envHd ρ2).1.2.2 ≤ maxAccCap ∧ RecOK (envHd ρ2))
      let vrInnerT : Ty SrcS := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
      let vrResT : Ty SrcS := .prod (.opt (.opt vrInnerT)) hsT
      have hVR := vRecvC_step_sessOK M hk hHk h2Fit hEpFit (Γ := Γ2) (P := P2)
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact haux ρ hp2.1.1.1)
        (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
        (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1)))
        (.snd (.snd .v1)) (.some .v0)
        (sVal := fun ρ2 =>
          if (envHd (envTl ρ2)).2.1 then (esVal (envTl (envTl ρ2))).1.1.2
          else (esVal (envTl (envTl ρ2))).1.1.1)
        (cVal := fun ρ2 => (envHd (envTl ρ2)).2.2)
        (pureAux_of_noOps M _ (by dsimp [esH, ExprOps]; trivial) (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            dsimp only [P2, P1] at hp2
            simp only [envHd_cons, envTl_cons] at hp2
            dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, esH, Expr.eval, Env.get]
            exact hp2.1.1.2.1 ▸ hp2.1.1.2.2.2.1))
        (pureAux_of_noOps M _ (by dsimp [esG, ExprOps]; trivial) (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            dsimp only [P2, P1] at hp2
            simp only [envHd_cons, envTl_cons] at hp2
            dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, esG, Expr.eval, Env.get]
            exact hp2.1.1.2.1 ▸ hp2.1.1.2.2.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps M _ (by dsimp [pGet, cGsSt, esG, ExprOps]; repeat constructor)
          (fun _ _ _ => exprFitsW_pGet trivial trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            dsimp only [P2, P1] at hp2
            simp only [envHd_cons, envTl_cons] at hp2 ⊢
            simp only [compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux_zero, mapVarAux_succ,
              pGet, cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp2.1.1.2.1]
            exact ⟨rfl, hp2.1.1.2.2.1.vpP tup.2.1⟩))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact ⟨rfl, hp2.1.1.2.2.2.2⟩))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨r1, _⟩
            intro r hr; cases Option.some.inj hr; exact hp2.2))
      refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + (0 + 0))))) + (B_sr + B_fr))
        (Bk := B_cm + B_eqM) hVR ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [Brest]; omega)
      let Γ3 : List (Ty SrcS) := vrResT :: Γ2
      refine (pureAux_caseOptC M (Γ := Γ3) (a := .opt vrInnerT) (Be := 0) (Bbody := B_cm + B_eqM)
        (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO Γ3 (.opt (.opt vrInnerT)))
          (Q := fun ρ3 y => y = (envHd ρ3).1)
          trivial (fun _ _ _ => trivial) (fun ρ3 _ _ => by cases ρ3; rfl))
        (Qa := fun ρ3 ri => (envHd ρ3).1 = some ri)
        (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
      · exact pureAux_ret_noOps M (Γ := Γ3)
          (by dsimp [esMk, esG, ExprOps]; repeat constructor)
          (fun _ _ _ => by dsimp [compilePureAuxExpr, esMk, esG, exprFitsW]; repeat constructor)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩
            dsimp only [P2, P1] at hp3
            simp only [envHd_cons, envTl_cons] at hp3 ⊢
            have habw := Bool.or_eq_false_iff.mp hp3.1.1.1.2.symm
            simp only [compilePureAuxExpr, Expr.v0, Expr.v2, mapVarAux_zero, mapVarAux_succ,
              esMk, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp3.1.1.1.1.2.1]
            exact recvOutPost_of_active_step M habw.1 habw.2
              (hp3.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
              hp3.1.2.1 (fun _ _ _ h => nomatch h))
      · let Γ4 : List (Ty SrcS) := .opt vrInnerT :: Γ3
        refine (pureAux_caseOptC M (Γ := Γ4) (a := vrInnerT) (Be := 0) (Bbody := B_cm + B_eqM)
          (pureAux_of_noOps M (.var .zero : Expr SrcOO Γ4 (.opt vrInnerT)) (Q := fun ρ4 y => y = envHd ρ4)
            trivial (fun _ _ _ => trivial) (fun ρ4 _ _ => by cases ρ4; rfl))
          (Qa := fun ρ4 vtup => envHd ρ4 = some vtup)
          (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
        · exact pureAux_ret_noOps M (Γ := Γ4)
            (⟨trivial, ⟨⟨⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip trivial
                trivial trivial⟩, exprOps_false_cGsSetWin trivial trivial, trivial⟩,
              trivial, trivial⟩⟩)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨a4, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩
              dsimp only [P2, P1] at hp4
              simp only [envHd_cons, envTl_cons] at hp4
              have hsGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
                  ((compilePureAuxExpr M (esG (.fst .v3) : Expr SrcOO Γ4 (cGsTy vpT))).eval
                    (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ))))) := by
                simp only [compilePureAuxExpr, Expr.v3, mapVarAux_zero, mapVarAux_succ, esG,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp4.1.1.1.1.1.2.1]
                exact hp4.1.1.1.1.1.2.2.1
              have hmustF := exprFitsW_cMustBeCorrectE (w := w) (enc := enc) M L maxSkip
                (esG (.fst .v3) : Expr SrcOO Γ4 (cGsTy vpT)) (.fst (.snd .v3)) .v2
                (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ))))
                hSkipFit hsGs trivial trivial trivial
              refine ⟨trivial, ⟨⟨trivial, hmustF⟩, ?_⟩, trivial, trivial⟩
              dsimp only [esMk, compilePureAuxExpr, exprFitsW]
              exact ite_of_both
                (exprFitsW_cGsSetWin (w := w) (enc := enc) M (s := esG (.fst .v3)) (win := .bool true)
                  (by dsimp [esG, compilePureAuxExpr, exprFitsW]; trivial)
                  (by dsimp [compilePureAuxExpr, exprFitsW]))
                (by dsimp [esG, compilePureAuxExpr, exprFitsW]; trivial))
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨a4, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩
              dsimp only [P2, P1] at hp4
              simp only [envHd_cons, envTl_cons] at hp4 ⊢
              have habw := Bool.or_eq_false_iff.mp hp4.1.1.1.1.2.symm
              have hsGsPost : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK
                  ((compilePureAuxExpr M (esG (.fst .v3) : Expr SrcOO Γ4 (cGsTy vpT))).eval
                    (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ))))) := by
                simp only [compilePureAuxExpr, Expr.v3, mapVarAux_zero, mapVarAux_succ, esG,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp4.1.1.1.1.1.2.1]
                exact hp4.1.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
              refine recvOutPost_of_active_step M habw.1 habw.2 ?_ ?_ ?_
              · change GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK
                  (if ((compilePureAuxExpr M (.and (.bool cfg.deliverWin)
                      (cMustBeCorrectE L maxSkip (esG (.fst .v3)) (.fst (.snd .v3)) .v2) :
                      Expr SrcOO Γ4 .bool)).eval
                      (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ))))) then
                    (compilePureAuxExpr M (cGsSetWin (esG (.fst .v3)) (.bool true) :
                      Expr SrcOO Γ4 (cGsTy vpT))).eval
                      (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ))))
                  else
                    (compilePureAuxExpr M (esG (.fst .v3) : Expr SrcOO Γ4 (cGsTy vpT))).eval
                      (.cons a4 (.cons vrRes (.cons r1 (.cons tup ρ)))))
                split_ifs
                · exact gsOK_cGsSetWin M (esG (.fst .v3)) (.bool true) _ hsGsPost
                · exact hsGsPost
              · simp only [compilePureAuxExpr, Expr.v1, Expr.v3, mapVarAux_zero, mapVarAux_succ,
                  esMk, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                exact hp4.1.1.2.1
              · intro _ _ _ h
                dsimp only [compilePureAuxExpr, Expr.eval] at h
                exact nomatch h)
        · let Γ5 : List (Ty SrcS) := vrInnerT :: Γ4
          let P5 : Env (mapCtx M.fSort auxT Γ5) → Prop := fun ρ5 =>
            let ρ4 := envTl ρ5
            let ρ3 := envTl ρ4
            let ρ2 := envTl ρ3
            (((P2 ρ2 ∧ (HsPost (envHd ρ3).2 ∧ ∀ s2 t' i' m', (envHd ρ3).1 = some (some (s2, t', i', m')) →
                  t' = (envHd (envTl ρ2)).2.2.1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧
                  VpPost s2 ∧ OutMsgOK t' i' m')) ∧
              (envHd ρ3).1 = some (envHd ρ4)) ∧
              envHd ρ4 = some (envHd ρ5))
          have hCm := commitEC_step_sessOK M hk L hLFit hL1Fit hHk (Γ := Γ5) (P := P5)
            (fun ρ5 hp5 => by
              rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
              exact haux ρ hp5.1.1.1.1.1.1)
            (esSetH (.fst .v4) (.snd .v2))
            (esG (.fst .v4))
            (.fst (.snd .v4))
            (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
            (.fst .v0)
            (cRecPos .v3)
            (esVal := fun ρ5 =>
              let ρ := envTl (envTl (envTl (envTl (envTl ρ5))))
              let vrRes := envHd (envTl (envTl ρ5))
              ((esVal ρ).1, vrRes.2, (esVal ρ).2.2))
            (sVal := fun ρ5 => (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).1)
            (by dsimp [esSetH, esMk, esG, esAbort, ExprOps]; repeat constructor)
            (by dsimp [esG, ExprOps]; trivial)
            trivial
            (by dsimp [pGet, cGsSt, esG, ExprOps]; repeat constructor)
            trivial
            (by dsimp [cRecPos, ExprOps]; trivial)
            (fun _ _ _ => by
              dsimp [compilePureAuxExpr, esSetH, esMk, esG, esAbort, exprFitsW]
              repeat constructor)
            (fun _ _ _ => trivial)
            (fun _ _ _ => trivial)
            (fun _ _ _ => exprFitsW_pGet trivial trivial)
            (fun _ _ _ => trivial)
            (fun _ _ _ => trivial)
            (fun ρ5 hp5 _ => by
              rcases ρ5 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
              dsimp only [P5, P2, P1] at hp5
              simp only [envHd_cons, envTl_cons] at hp5 ⊢
              have hvrEq : vrRes.1 = some (some (st', t', i', m')) := hp5.1.2.trans (congrArg some hp5.2)
              have hvrOk := hp5.1.1.2.2 st' t' i' m' hvrEq
              have hesSetEq : (compilePureAuxExpr M (esSetH (.fst .v4) (.snd .v2) : Expr SrcOO Γ5 esT)).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ))))) =
                  ((esVal ρ).1, vrRes.2, (esVal ρ).2.2) := by
                simp only [compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v4,
                  mapVarAux_zero, mapVarAux_succ, esSetH, esMk, esG, esAbort,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp5.1.1.1.1.1.2.1]
              have hsEq : (compilePureAuxExpr M (esG (.fst .v4) : Expr SrcOO Γ5 (cGsTy vpT))).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ))))) =
                  (esVal ρ).1 := by
                simp only [compilePureAuxExpr, Expr.v4, mapVarAux_zero, mapVarAux_succ, esG,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp5.1.1.1.1.1.2.1]
              have holdOk : VpPre ((compilePureAuxExpr M
                  (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)) : Expr SrcOO Γ5 vpT)).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ)))))) := by
                simp only [compilePureAuxExpr, Expr.v4, mapVarAux_zero, mapVarAux_succ,
                  pGet, cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
                  hp5.1.1.1.1.1.2.1]
                exact hp5.1.1.1.1.1.2.2.1.vpP tup.2.1
              have hnewOk : VpPost ((compilePureAuxExpr M (.fst .v0 : Expr SrcOO Γ5 vpT)).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ)))))) := by
                simp only [compilePureAuxExpr, Expr.v0, mapVarAux_zero, Expr.eval, Env.get_cons_zero]
                exact hvrOk.2.2.2.1
              have hposEp : ((compilePureAuxExpr M (cRecPos .v3 : Expr SrcOO Γ5 posTy)).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ)))))).2.1 ≤
                  epCap := by
                simp only [compilePureAuxExpr, Expr.v3, mapVarAux_zero, mapVarAux_succ, cRecPos,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                exact hp5.1.1.1.2.1
              have hposIdx : ((compilePureAuxExpr M (cRecPos .v3 : Expr SrcOO Γ5 posTy)).eval
                  (.cons (st', t', i', m') (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ)))))).2.2 ≤
                  maxAccCap := by
                simp only [compilePureAuxExpr, Expr.v3, mapVarAux_zero, mapVarAux_succ, cRecPos,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                exact hp5.1.1.1.2.2.1
              exact ⟨hesSetEq, hsEq, hp5.1.1.2.1, hp5.1.1.1.1.1.2.2.1, hp5.1.1.1.1.1.2.2.1,
                holdOk, hnewOk, hposEp, hposIdx⟩)
          refine (pureAux_bind M (Bc := B_cm) (Bk := B_eqM) hCm ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
          let cmOutT : Ty SrcS := .prod (.opt (cGsTy vpT)) esT
          let Γ6 : List (Ty SrcS) := cmOutT :: Γ5
          refine (pureAux_caseOptC M (Γ := Γ6) (a := cGsTy vpT) (Be := 0) (Bbody := B_eqM)
            (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO Γ6 (.opt (cGsTy vpT)))
              (Q := fun ρ6 y => y = (envHd ρ6).1)
              trivial (fun _ _ _ => trivial) (fun ρ6 _ _ => by cases ρ6; rfl))
            (Qa := fun ρ6 s_acc => (envHd ρ6).1 = some s_acc)
            (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
          · exact pureAux_ret_noOps M (Γ := Γ6)
              (by dsimp [ExprOps]; repeat constructor)
              (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
              (fun ρ6 hp6 _ => by
                rcases ρ6 with _ | ⟨cmOut, _ | ⟨vtup, _ | ⟨ri, _ |
                  ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩
                dsimp only [P5, P2, P1] at hp6
                simp only [envHd_cons, envTl_cons] at hp6 ⊢
                obtain ⟨⟨⟨⟨⟨⟨⟨_, _, hGs0, _⟩, habwEq⟩, _⟩, _⟩, _⟩, _⟩, hcm1, hcmHs, hcmOr⟩ := hp6.1
                have habw := Bool.or_eq_false_iff.mp habwEq.symm
                rcases hcmOr with ⟨_, _⟩ | ⟨_, hsnd, _⟩
                · simp only [compilePureAuxExpr, Expr.v0, mapVarAux_zero, Expr.eval, Env.get_cons_zero]
                  refine recvOutPost_of_active_step M habw.1 habw.2 ?_ hcmHs (fun _ _ _ h => nomatch h)
                  rw [hcm1]
                  exact hGs0.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
                · exact nomatch hp6.2.trans hsnd)
          · let Γ7 : List (Ty SrcS) := cGsTy vpT :: Γ6
            let P7 : Env (mapCtx M.fSort auxT Γ7) → Prop := fun ρ7 =>
              let ρ6 := envTl ρ7
              let ρ5 := envTl ρ6
              ((P5 ρ5 ∧ ((envHd ρ6).2.1 = (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).1 ∧
                  HsPost (envHd ρ6).2.2.1 ∧
                  ((envHd ρ6).1 = none ∧ (envHd ρ6).2.2.2 = true ∨ ∃ s_acc, (envHd ρ6).1 = some s_acc ∧
                      (envHd ρ6).2.2.2 = (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).2.2 ∧
                      s_acc.2.2.1 = (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).1.2.2.1 ∧
                      GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK s_acc))) ∧
                (envHd ρ6).1 = some (envHd ρ7))
            let lhsE : Expr SrcOO Γ7 (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)) :=
              .some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                  (.ite (cChallContainsE L (esG (.fst .v6)) (cRecPos .v5))
                    .none (.some (.snd (.snd (.snd .v2))))))))
            have hlhs : SessOK w enc A Wd P7 (lRE I hw0 (compilePureAuxExpr M lhsE))
                (fun _ y => ∀ t' i' mOut, y = some (.inr (t', i', mOut)) →
                  t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') 0 :=
              pureAux_of_noOps M lhsE
                (by
                  dsimp only [lhsE]; exact ⟨trivial, trivial,
                  exprOps_false_cChallContainsE L trivial trivial, trivial, trivial⟩)
                (fun ρ7 _ _ => by
                  dsimp only [lhsE, compilePureAuxExpr, exprFitsW]
                  exact ⟨trivial, trivial, exprFitsW_cChallContainsE M L hLFit (esG (.fst .v6)) (cRecPos .v5) ρ7
                      trivial trivial, ite_of_both trivial trivial⟩)
                (fun ρ7 hp7 _ t' i' mOut hy => by
                  rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _ | ⟨⟨st0, t0, i0, m0⟩, _ |
                    ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩⟩
                  dsimp only [P7, P5, P2, P1] at hp7
                  simp only [envHd_cons, envTl_cons] at hp7
                  have hvrEq : vrRes.1 = some (some (st0, t0, i0, m0)) :=
                    hp7.1.1.1.2.trans (congrArg some hp7.1.1.2)
                  have hvrOk := hp7.1.1.1.1.2.2 st0 t0 i0 m0 hvrEq
                  dsimp only [lhsE, compilePureAuxExpr, Expr.v2, mapVarAux_zero, mapVarAux_succ,
                    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hy
                  have hinr := Sum.inr.inj (Option.some.inj hy)
                  rcases Prod.mk.inj hinr with ⟨htEq, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨hiEq, hmEq⟩
                  subst htEq; subst hiEq
                  refine ⟨hvrOk.2.1, hvrOk.2.2.1, fun m' hm' => ?_⟩
                  rw [hm'] at hmEq
                  split_ifs at hmEq
                  cases Option.some.inj hmEq
                  exact hvrOk.2.2.2.2)
            have hMust : SessOK w enc A Wd P7 (lRE I hw0 (compilePureAuxExpr M (.and (.bool cfg.deliverWin)
                      (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5) :
                      Expr SrcOO Γ7 .bool)))
                (fun _ _ => True) 0 :=
              pureAux_of_noOps M _ ⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip trivial trivial trivial⟩
                (fun ρ7 hp7 _ => by
                  rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _ | ⟨vtup, _ |
                    ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩⟩
                  dsimp only [P7, P5, P2, P1] at hp7
                  simp only [envHd_cons, envTl_cons] at hp7
                  obtain ⟨⟨⟨⟨⟨⟨⟨_, hesEq, hGs0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hp7.1
                  have hsGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
                      ((compilePureAuxExpr M (esG (.fst .v6) : Expr SrcOO Γ7 (cGsTy vpT))).eval
                        (.cons s_acc (.cons cmOut (.cons vtup (.cons ri (.cons vrRes
                          (.cons r1 (.cons tup ρ)))))))) := by
                    simp only [compilePureAuxExpr, Expr.v6, mapVarAux_zero, mapVarAux_succ, esG,
                      Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hesEq]
                    exact hGs0
                  exact ⟨trivial, exprFitsW_cMustBeCorrectE M L maxSkip
                    (esG (.fst .v6)) (.fst (.snd .v6)) .v5 _ hSkipFit hsGs trivial trivial trivial⟩)
                (fun _ _ _ => trivial)
            have hEqM := pureAux_op M CKAOp.eqM (Γ := Γ7) (P := P7)
              (a := .pair (.snd (.snd (.snd .v2))) (cRecMsg .v5))
              (pureAux_of_noOps M _ (by dsimp [cRecMsg, ExprOps]; repeat constructor)
                (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl))
              (fun ρ7 x hp7 hx => by
                subst hx
                rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _ | ⟨⟨st0, t0, i0, m0⟩, _ |
                  ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩⟩
                dsimp only [P7, P5, P2, P1] at hp7
                simp only [envHd_cons, envTl_cons] at hp7
                obtain ⟨⟨⟨⟨⟨⟨⟨hPρ, _⟩, _⟩, _, _, hRec1⟩, _, hvrPost⟩, hvr1⟩, hri⟩, _⟩ := hp7.1
                have hvrEq : vrRes.1 = some (some (st0, t0, i0, m0)) := hvr1.trans (congrArg some hri)
                have hvrOk := hvrPost st0 t0 i0 m0 hvrEq
                simp only [compilePureAuxExpr, Expr.v2, Expr.v5, mapVarAux_zero, mapVarAux_succ,
                  cRecMsg, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                exact hOps.eqM_out t0 i0 m0 r1 _ (haux ρ hPρ)
                  hvrOk.2.1 hvrOk.2.2.1 hvrOk.2.2.2.2 hRec1)
              hOps.heqM
            have hEqOut : SessOK w enc A Wd P7 (lRE I hw0 (compilePureAuxExpr M
                    (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                      (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5))) (Expr.op (O := SrcOO) CKAOp.eqM
                          (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                (fun _ _ => True) B_eqM := by
              dsimp only [compilePureAuxExpr]
              exact SessOK.conseq (liftReE_and (pureAux_of_noOps M
                  (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)) : Expr SrcOO Γ7 .bool)
                  (Q := fun _ _ => True)
                  (by dsimp [posEpoch, cRecPos, ExprOps]; repeat constructor)
                  (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
                (liftReE_and (pureAux_of_noOps M
                    (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)) : Expr SrcOO Γ7 .bool)
                    (Q := fun _ _ => True)
                    (by dsimp [posIdx, cRecPos, ExprOps]; repeat constructor)
                    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
                  hEqM)) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
            have hBad : SessOK w enc A Wd P7 (lRE I hw0 (compilePureAuxExpr M (.and (.and (.bool cfg.deliverWin)
                        (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                      (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                        (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                          (Expr.op (O := SrcOO) CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))))
                (fun _ _ => True) B_eqM := by
              dsimp only [compilePureAuxExpr]
              exact SessOK.conseq (liftReE_and hMust (liftReE_not hEqOut))
                (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
            let gFinalE : Expr SrcOO Γ7 (cGsTy vpT) :=
              .ite
                (.and (.and (.bool cfg.deliverWin)
                    (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                  (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                    (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5))) (Expr.op (O := SrcOO) CKAOp.eqM
                        (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                (cGsSetWin .v0 (.bool true))
                .v0
            have hgFinal : SessOK w enc A Wd P7 (lRE I hw0 (compilePureAuxExpr M gFinalE))
                (fun _ g => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK g) B_eqM := by
              dsimp only [gFinalE, compilePureAuxExpr]
              exact SessOK.conseq (liftReE_ite hBad (SessOK.conseq
                  (pureAux_of_noOps M (cGsSetWin .v0 (.bool true) : Expr SrcOO Γ7 (cGsTy vpT))
                    (exprOps_false_cGsSetWin trivial trivial)
                    (fun _ _ _ => exprFitsW_cGsSetWin M (s := .v0) (win := .bool true)
                      trivial trivial)
                    (fun ρ7 hp7 _ => by
                      rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _⟩⟩
                      rcases hp7.1.2.2.2 with ⟨hn, _⟩ | ⟨s', hs', _, _, hGsAcc⟩
                      · exact nomatch hp7.2.symm.trans hn
                      · cases Option.some.inj (hp7.2.symm.trans hs')
                        exact gsOK_cGsSetWin M (.v0 : Expr SrcOO Γ7 (cGsTy vpT)) (.bool true) _
                          hGsAcc))
                  (fun _ h => h) (fun _ _ _ h => h) le_rfl)
                (SessOK.conseq (pureAux_of_noOps M (.v0 : Expr SrcOO Γ7 (cGsTy vpT)) trivial (fun _ _ _ => trivial)
                  (fun ρ7 hp7 _ => by
                    rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _⟩⟩
                    rcases hp7.1.2.2.2 with ⟨hn, _⟩ | ⟨s', hs', _, _, hGsAcc⟩
                    · exact nomatch hp7.2.symm.trans hn
                    · cases Option.some.inj (hp7.2.symm.trans hs')
                      exact hGsAcc))
                  (fun _ h => h) (fun _ _ _ h => h) le_rfl))
                (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero B_eqM).le
            have hesSetG := esSetG_sessOK M (Γ := Γ7) (P := P7)
              (es := .snd .v1) (esVal := fun ρ7 => (envHd (envTl ρ7)).2)
              (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
                (fun ρ7 _ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
              hgFinal
            have hPairF : SessOK w enc A Wd P7 (lRE I hw0
                  (compilePureAuxExpr M (.pair lhsE (esSetG (.snd .v1) gFinalE))))
                (fun ρ res =>
                  (∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
                    t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') ∧
                  GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1 ∧
                  res.2.2 = (envHd (envTl ρ)).2.2)
                (0 + (0 + B_eqM)) :=
              liftReE_pair hlhs hesSetG
            exact SessOK.conseq (pureAux_ret M (Γ := Γ7) hPairF) (fun _ h => h)
              (fun ρ7 res hp7 hres => by
                rcases hres with ⟨hOut, hGsF, hEs2⟩
                rcases ρ7 with _ | ⟨s_acc, _ | ⟨cmOut, _ | ⟨vtup, _ |
                  ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩⟩⟩
                dsimp only [P7, P5, P2, P1] at hp7
                simp only [envHd_cons, envTl_cons] at hp7 hEs2 ⊢
                obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, habwEq⟩, _⟩, _⟩, _⟩, _⟩, _, hcmHs, _⟩ := hp7.1
                have habw := Bool.or_eq_false_iff.mp habwEq.symm
                exact recvOutPost_of_active_step M habw.1 habw.2 hGsF
                  (congrArg Prod.fst hEs2 ▸ hcmHs) hOut)
              (by omega)

private theorem postTrivCommitOrInj_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L qep : ℕ) (cfg : ConfigEC SrcOO)
    (hLFit : Fits w L) (hL1Fit : Fits w (L + 1)) {epCap idxCap maxAccCap used : ℕ}
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK} {B_sr B_fr B_cm B_inj : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {ΓRest : List (Ty SrcS)} (es0E : Expr SrcOO (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest)
      (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (p0E : Expr SrcOO (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest) .bool)
    (h'E : Expr SrcOO (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest) hsT)
    (trivE : Expr SrcOO (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
      γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest) .bool)
    {Pcur : Env (mapCtx M.fSort auxT (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest)) → Prop}
    {esBase : Env (mapCtx M.fSort auxT (.prod (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) (.prod .nat (.prod .nat (.base .msg))) :: ΓRest)) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (haux : ∀ ρ, Pcur ρ → AuxOK (ρ.get (auxVar M.fSort auxT _))) (hesNo : ExprOps (fun _ => False) es0E)
    (hpNo : ExprOps (fun _ => False) p0E) (hhNo : ExprOps (fun _ => False) h'E)
    (htrivNo : ExprOps (fun _ => False) trivE)
    (hesFit : ∀ ρ, Pcur ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es0E) ρ)
    (hpFit : ∀ ρ, Pcur ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M p0E) ρ)
    (hhFit : ∀ ρ, Pcur ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M h'E) ρ)
    (htrivFit : ∀ ρ, Pcur ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M trivE) ρ)
    (hInv : ∀ ρ, Pcur ρ → (compilePureAuxExpr M es0E).eval ρ = esBase ρ ∧
      (esBase ρ).2.2 = false ∧ (esBase ρ).1.2.2.1 = false ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esBase ρ).1 ∧
      HsPost ((compilePureAuxExpr M h'E).eval ρ) ∧
      VpPost (envHd ρ).1 ∧
      (envHd ρ).2.1 ≤ qep + 1 ∧
      (envHd ρ).2.1 ≤ epCap ∧
      (envHd ρ).2.2.1 ≤ maxAccCap ∧
      OutMsgOK (envHd ρ).2.1 (envHd ρ).2.2.1 (envHd ρ).2.2.2) :
    let s0E := esG es0E
    let es'E := esSetH es0E h'E
    let posE := Expr.pair (otherE p0E) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
    SessOK w enc A Wd Pcur
      (lRC I hw0 (compilePureAuxComp M (.ite trivE
            (.bind (commitEC hk L es'E s0E p0E (pGet (cGsSt s0E) p0E) (.fst .v0) posE) (.caseOpt (.fst .v0)
                (.ret (.pair .none (.snd .v0)))
                (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2))
                    (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                  (esSetG (.snd .v1) .v0)))))
            (.ret (.pair (.some (.inl .unit)) (esSetG es'E (.ite (cfg.injectFullE (.fst (.snd .v0)))
                  (cGsSetWin s0E (.bool true)) s0E)))))))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esBase ρ) res)
      (max B_cm B_inj) := by
  intro s0E es'E posE
  have hVpPrePost : ∀ v, VpPre v → VpPost v :=
    fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let vrInnerT : Ty SrcS := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γcur : List (Ty SrcS) := vrInnerT :: ΓRest
  refine (pureAux_iteC M (Γ := Γcur) (Bb := 0) (Bbody := max B_cm B_inj)
    (pureAux_of_noOps M trivE (Q := fun _ _ => True) htrivNo htrivFit (fun _ _ _ => trivial))
    ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  · let Pt' : Env (mapCtx M.fSort auxT Γcur) → Prop := fun ρ => Pcur ρ ∧ True
    have hCm := commitEC_step_sessOK M hk L hLFit hL1Fit hHk (Γ := Γcur) (P := Pt') (fun ρ hp => haux ρ hp.1)
      es'E s0E p0E (pGet (cGsSt s0E) p0E) (.fst .v0) posE
      (esVal := fun ρ => ((esBase ρ).1, (compilePureAuxExpr M h'E).eval ρ, (esBase ρ).2.2))
      (sVal := fun ρ => (esBase ρ).1)
      ⟨⟨hesNo, hhNo⟩, trivial, trivial, trivial⟩
      hesNo hpNo ⟨⟨hesNo, hpNo⟩, trivial, trivial, trivial⟩ trivial ⟨hpNo, trivial, trivial⟩
      (fun ρ hp hρ => ⟨⟨hesFit ρ hp.1 hρ, hhFit ρ hp.1 hρ⟩, trivial, trivial, trivial⟩)
      (fun ρ hp hρ => hesFit ρ hp.1 hρ)
      (fun ρ hp hρ => hpFit ρ hp.1 hρ)
      (fun ρ hp hρ => exprFitsW_pGet (hesFit ρ hp.1 hρ) (hpFit ρ hp.1 hρ))
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => ⟨exprFitsW_otherE (hpFit ρ hp.1 hρ), trivial, trivial⟩)
      (fun ρ hp _ => by
        obtain ⟨hesE, _, _, hGs, hHs, hVp, _, htEp, hiMa, _⟩ := hInv ρ hp.1
        rcases ρ with _ | ⟨vtup, ρr⟩
        simp only [envHd_cons] at hVp htEp hiMa
        have hes' : (compilePureAuxExpr M es'E).eval (.cons vtup ρr) = ((esBase (.cons vtup ρr)).1,
              (compilePureAuxExpr M h'E).eval (.cons vtup ρr),
              (esBase (.cons vtup ρr)).2.2) := by
          simp only [es'E, esSetH, esMk, esG, esAbort, compilePureAuxExpr,
            Expr.v0, mapVarAux_zero, Expr.eval, Env.get_cons_zero, hesE]
        have hs0 : (compilePureAuxExpr M s0E).eval (.cons vtup ρr) = (esBase (.cons vtup ρr)).1 := by
          dsimp only [s0E, esG, compilePureAuxExpr, Expr.eval]
          exact congrArg Prod.fst hesE
        have hold : VpPre ((compilePureAuxExpr M (pGet (cGsSt s0E) p0E)).eval (.cons vtup ρr)) := by
          dsimp only [s0E, pGet, cGsSt, esG, compilePureAuxExpr, Expr.eval]
          rw [hesE]
          exact hGs.vpP _
        exact ⟨hes', hs0, hHs, hGs, hGs, hold, hVp, htEp, hiMa⟩)
    refine (pureAux_bind M (Bc := B_cm) (Bk := 0) hCm ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    let cmOutT : Ty SrcS := .prod (.opt (cGsTy vpT)) esT
    let Γc1 : List (Ty SrcS) := cmOutT :: Γcur
    refine (pureAux_caseOptC M (Γ := Γc1) (a := cGsTy vpT) (Be := 0) (Bbody := 0)
      (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO Γc1 (.opt (cGsTy vpT)))
        (Q := fun ρ1 y => y = (envHd ρ1).1)
        trivial (fun _ _ _ => trivial) (fun ρ1 _ _ => by cases ρ1; rfl))
      (Qa := fun ρ1 s_acc => (envHd ρ1).1 = some s_acc)
      (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
    · exact pureAux_ret_noOps M (Γ := Γc1)
        (by dsimp [ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨cmOut, ρ⟩
          simp only [envHd_cons, envTl_cons] at hp1 ⊢
          obtain ⟨_, hab, hwin, hGs, _⟩ := hInv ρ hp1.1.1.1
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
          refine recvOutPost_of_active_step M hab hwin ?_ hp1.1.2.2.1 (fun _ _ _ h => nomatch h)
          rw [hp1.1.2.1]
          exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
    · exact pureAux_ret_noOps M (Γ := cGsTy vpT :: Γc1)
        (by dsimp [esSetG, esMk, esH, esAbort, ExprOps]; repeat constructor)
        (fun _ _ _ => by
          dsimp [compilePureAuxExpr, esSetG, esMk, esH, esAbort, exprFitsW]
          repeat constructor)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨s_acc, _ | ⟨cmOut, _ | ⟨⟨st0, t0, i0, m0⟩, ρr⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at hp2 ⊢
          obtain ⟨_, hab, hwin, _, _, _, _, htEp, hiMa, hMsg⟩ := hInv (.cons (st0, t0, i0, m0) ρr) hp2.1.1.1
          simp only [envHd_cons] at htEp hiMa hMsg
          rcases hp2.1.2.2.2 with ⟨hn, _⟩ | ⟨s', hs', _, _, hGsAcc⟩
          · exact nomatch hp2.2.symm.trans hn
          · cases Option.some.inj (hp2.2.symm.trans hs')
            simp only [compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux_zero,
              mapVarAux_succ, esSetG, esMk, esH, esAbort, Expr.eval, Env.get_cons_zero,
              Env.get_cons_succ]
            refine recvOutPost_of_active_step M hab hwin hGsAcc hp2.1.2.2.1 ?_
            intro t' i' mOut hy
            have hinr := Sum.inr.inj (Option.some.inj hy)
            rcases Prod.mk.inj hinr with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
            exact ⟨htEp, hiMa, fun m' hm' => Option.some.inj hm' ▸ hMsg⟩)
  · let Pf : Env (mapCtx M.fSort auxT Γcur) → Prop := fun ρ => Pcur ρ ∧ True
    have hInj := hInjFull (.fst (.snd .v0) : Expr SrcOO Γcur .nat) (P' := Pf) (fun ρ hp => haux ρ hp.1)
      trivial
      (fun ρ hp _ => by
        obtain ⟨_, _, _, _, _, _, htQep, htEp, _⟩ := hInv ρ hp.1
        rcases ρ with _ | ⟨vtup, ρr⟩
        simp only [envHd_cons] at htQep htEp
        exact ⟨trivial, htQep, htEp⟩)
    have hg' : SessOK w enc A Wd Pf (lRE I hw0 (compilePureAuxExpr M
            (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin s0E (.bool true)) s0E)))
        (fun _ g => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK g) B_inj := by
      dsimp only [compilePureAuxExpr]
      exact (liftReE_ite hInj ((pureAux_of_noOps M (cGsSetWin s0E (.bool true))
          (exprOps_false_cGsSetWin hesNo trivial)
          (fun ρ hp hρ => exprFitsW_cGsSetWin M (hesFit ρ hp.1 hρ) trivial)
          (fun ρ hp _ => by
            obtain ⟨hesE, _, _, hGs, _⟩ := hInv ρ hp.1
            have hs0Gs : GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK
                ((compilePureAuxExpr M s0E).eval ρ) := by
              dsimp only [s0E, esG, compilePureAuxExpr, Expr.eval]
              rw [hesE]
              exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
            exact gsOK_cGsSetWin M s0E (.bool true) ρ hs0Gs)) <~ (Nat.zero_le _))
        ((pureAux_of_noOps M s0E hesNo (fun ρ hp hρ => hesFit ρ hp.1 hρ)
          (fun ρ hp _ => by
            obtain ⟨hesE, _, _, hGs, _⟩ := hInv ρ hp.1
            dsimp [s0E, esG, compilePureAuxExpr, Expr.eval]
            rw [hesE]
            exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)) <~ (Nat.zero_le _))) <~ (Nat.add_zero _).le
    have hes' : SessOK w enc A Wd Pf (lRE I hw0 (compilePureAuxExpr M es'E))
        (fun ρ y => y = ((esBase ρ).1, (compilePureAuxExpr M h'E).eval ρ, (esBase ρ).2.2)) 0 :=
      pureAux_of_noOps M es'E ⟨⟨hesNo, hhNo⟩, trivial, trivial, trivial⟩
        (fun ρ hp hρ => ⟨⟨hesFit ρ hp.1 hρ, hhFit ρ hp.1 hρ⟩, trivial, trivial, trivial⟩)
        (fun ρ hp _ => by
          obtain ⟨hesE, _⟩ := hInv ρ hp.1
          simp only [es'E, esSetH, esMk, esG, esAbort, compilePureAuxExpr, Expr.v0,
            mapVarAux_zero, Expr.eval, Env.get_cons_zero, hesE])
    have hesSet := esSetG_sessOK M (Γ := Γcur) hes' hg'
    have hlhs : SessOK w enc A Wd Pf (lRE I hw0 (compilePureAuxExpr M (.some (.inl .unit) :
            Expr SrcOO Γcur (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))))
        (fun _ y => y = some (.inl ())) 0 :=
      pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    have hPairF : SessOK w enc A Wd Pf (lRE I hw0 (compilePureAuxExpr M (.pair (.some (.inl .unit) :
                Expr SrcOO Γcur (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
              (esSetG es'E (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin s0E (.bool true)) s0E)))))
        (fun ρ res => res.1 = some (.inl ()) ∧ GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1 ∧
          res.2.2 = ((esBase ρ).1, (compilePureAuxExpr M h'E).eval ρ, (esBase ρ).2.2).2)
        (0 + (0 + B_inj)) :=
      liftReE_pair hlhs hesSet
    exact SessOK.conseq (pureAux_ret M (Γ := Γcur) hPairF) (fun _ h => h)
      (fun ρ res hp hres => by
        rcases hres with ⟨hy1, hGsF, hy2⟩
        obtain ⟨_, hab, hwin, _, hHs, _⟩ := hInv ρ hp.1
        exact recvOutPost_of_active_step M hab hwin hGsF (congrArg Prod.fst hy2 ▸ hHs)
          (fun _ _ _ h => by rw [hy1] at h; exact nomatch h))
      (by omega)

/-- **`deliverEC_sessOK`**: proves `RecvOutPost` on `deliverEC hk L maxSkip cfg es arg` with dynamic
work **`used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM`**. -/
theorem deliverEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L maxSkip : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1)) {AuxOK : auxT.denote → Prop}
    {VpPre VpMid VpPost : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsOK (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverEC hk L maxSkip cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) :=
  deliverEC_step_sessOK M hk L maxSkip cfg h2Fit hL1Fit hEpFit hSkipFit
    hHk.toStep hOps haux es arg hesNo hargNo hesFit hargFit hPre

/-- Shared parametric core for `injectEC` (`Δsafe := Δ`, `trivFn := cTrivialE L Δ`) and
`injectECB1` (`Δsafe := 2`, `trivFn := cTrivialB1E L tStar`). -/
private def injectCoreC
    {I₁ : Iface SrcS (unifSpec + W)} {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L Δsafe qep : ℕ) (trivFn : ∀ {Γ'},
      Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)) →
      Expr SrcOO Γ' posTy → Expr SrcOO Γ' .bool)
    (cfg : ConfigEC SrcOO) {Γ'} (es : Expr SrcOO Γ'
      (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ' (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))) :
    Comp SrcOO I₁ Γ'
      (.prod (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
        (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT)) :=
  let s01 := esG (.fst .v0)
  let refuse :=
    orE (esAbort (.fst .v0))
      (orE (cGsWin s01) (orE (isSomeE (cInTransitE L s01 (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
          (.not (cSafeInjE Δsafe s01))))
  .bind (.ret (.pair es arg))
    (.ite refuse (.ret (.pair .none (.fst .v0))) (.bind (vRecvC hk (esH (.fst .v0)) s01 (.fst (.snd .v0))
          (pGet (cGsSt s01) (.fst (.snd .v0))) (.snd (.snd .v0)) .none)
        (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v1)) (.snd .v0) (.bool true)))) (.caseOpt .v0
            (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v2) (.snd .v1))))
            (let es' := esSetH (.fst .v3) (.snd .v2)
             let s04 := esG (.fst .v3)
             let p04 := Expr.fst (.snd .v3)
             let pos := Expr.pair (otherE p04) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
             .ite (.lt (.nat (qep + 1)) (.fst (.snd .v0))) (.ret (.pair (.some (.inl .unit)) es'))
               (.ite (trivFn s04 pos) (.bind (commitEC hk L es' s04 p04 (pGet (cGsSt s04) p04) (.fst .v0) pos)
                   (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                       (.some (.inr (.pair (.fst (.snd .v2))
                         (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                       (esSetG (.snd .v1) .v0)))))
                 (.ret (.pair (.some (.inl .unit)) (esSetG es' (.ite (cfg.injectFullE (.fst (.snd .v0)))
                       (cGsSetWin s04 (.bool true)) s04))))))))))

private theorem injectCore_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δsafe qep : ℕ) (trivFn : ∀ {Γ'},
      Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)) →
      Expr SrcOO Γ' posTy → Expr SrcOO Γ' .bool)
    (cfg : ConfigEC SrcOO) {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDSafe : Fits w (epCap + Δsafe)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hTrivNo : ∀ {Γ'} (sE : Expr SrcOO Γ' _) (posE : Expr SrcOO Γ' posTy),
      ExprOps (fun _ => False) sE → ExprOps (fun _ => False) posE →
      ExprOps (fun _ => False) (trivFn sE posE))
    (hTrivFit : ∀ {Γ'} (sE : Expr SrcOO Γ' _) (posE : Expr SrcOO Γ' posTy) (ρ : Env (mapCtx M.fSort auxT Γ')),
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M sE).eval ρ) →
      exprFitsW w enc (compilePureAuxExpr M sE) ρ →
      exprFitsW w enc (compilePureAuxExpr M posE) ρ →
      exprFitsW w enc (compilePureAuxExpr M (trivFn sE posE)) ρ)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (injectCoreC hk L Δsafe qep trivFn cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v :=
    fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let tupT : Ty SrcS := .prod esT (.prod .bool hct)
  let Γ1 : List (Ty SrcS) := tupT :: Γ
  let Btot := used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj
  dsimp only [injectCoreC]
  refine (pureAux_bind M (Bc := 0) (Bk := Btot)
    (Qa := fun ρ (tup : (mapTy M.fSort tupT).denote) =>
      tup.1 = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK tup.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es arg) ⟨hesNo, hargNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, hargFit ρ hp hρ⟩)
      (fun ρ hp hρ => hPre ρ hp hρ)))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add Btot).le
  let P1 : Env (mapCtx M.fSort auxT Γ1) → Prop := fun ρ1 =>
    P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ1)).1 ∧
      HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2
  have hInTr := cInTransitE_sessOK M (Γ := Γ1) (P := P1) L hLFit
    (s := esG (.fst .v0)) (qp := otherE (.fst (.snd .v0))) (c := .snd (.snd .v0))
    (Qc := fun _ cv => HdrCtOK cv)
    (pureAux_of_noOps M _ (by
        dsimp [esG, ExprOps]; trivial) (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esG, Expr.eval, Env.get]
        exact hp1.2.1 ▸ hp1.2.2.1))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2.2.2))
    (fun ρ1 r cval x y hp1 hr hc hrx hcy => by
      rcases ρ1 with _ | ⟨_, ρ⟩
      exact hOps.eqT_rec r cval x y _ (haux ρ hp1.1) hr hc hrx hcy)
    (fun ρ1 r cval hp1 hr hc => by
      rcases ρ1 with _ | ⟨_, ρ⟩
      exact hOps.eqE_rec r cval _ (haux ρ hp1.1) hr hc)
    hOps.heqT hOps.heqE
  have hSafeNot : SessOK w enc A Wd P1 (lRE I hw0
        (compilePureAuxExpr M (.not (cSafeInjE Δsafe (esG (.fst .v0))) : Expr SrcOO Γ1 .bool)))
      (fun _ _ => True) 0 :=
    pureAux_of_noOps M _ (exprOps_false_cSafeInjE Δsafe trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        have hsGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
            ((compilePureAuxExpr M (esG (.fst .v0) : Expr SrcOO Γ1 (cGsTy vpT))).eval
              (.cons tup ρ)) := by
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esG, Expr.eval, Env.get]
          exact hp1.2.1 ▸ hp1.2.2.1
        dsimp only [compilePureAuxExpr, exprFitsW]
        exact exprFitsW_cSafeInjE M Δsafe hEpDSafe (esG (.fst .v0)) (.cons tup ρ) hsGs trivial)
      (fun _ _ _ => trivial)
  have hRefInner := liftReE_orE_ok M (liftReE_isSomeE_ok M hInTr) hSafeNot
  have hRefuse := liftReE_orE_det M (P := P1)
    (pureAux_of_noOps M (esAbort (.fst .v0) : Expr SrcOO Γ1 .bool) (Q := fun ρ1 b => b = (esVal (envTl ρ1)).2.2)
      trivial (fun _ _ _ => trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esAbort, Expr.eval, Env.get]
        exact congrArg (fun x => x.2.2) hp1.2.1))
    (liftReE_orE_det M (P := P1) (pureAux_of_noOps M (cGsWin (esG (.fst .v0)) : Expr SrcOO Γ1 .bool)
        (Q := fun ρ1 b => b = (esVal (envTl ρ1)).1.2.2.1)
        trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, cGsWin, esG, Expr.eval, Env.get]
          exact congrArg (fun x => x.1.2.2.1) hp1.2.1))
      hRefInner)
  refine (pureAux_iteC M (Γ := Γ1) (Bb := 0 + (0 + (((0 + (0 + 0)) + used * (B_eqT + B_eqE)) + 0)))
    (Bbody := (B_sr + B_fr) + max B_cm B_inj)
    hRefuse ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [Btot]; omega)
  · -- `refuse = true`
    exact pureAux_ret_noOps M (Γ := Γ1) (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        dsimp only [P1] at hp1
        simp only [envHd_cons, envTl_cons] at hp1
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        rw [hp1.1.2.1]
        exact recvOutPost_idle_step M hVpPrePost hp1.1.2.2.1 (hHk.hs_mono _ hp1.1.2.2.2.1))
  · -- `refuse = false` ⇒ `esAbort = false ∧ cGsWin = false`
    let P1f : Env (mapCtx M.fSort auxT Γ1) → Prop := fun ρ1 =>
      P1 ρ1 ∧ True ∧
      ((esVal (envTl ρ1)).2.2 = false ∧ (esVal (envTl ρ1)).1.2.2.1 = false)
    have hImpP1f : ∀ ρ1 : Env (mapCtx M.fSort auxT Γ1), (P1 ρ1 ∧ (false = false → (esVal (envTl ρ1)).2.2 = false ∧
              (false = false → (esVal (envTl ρ1)).1.2.2.1 = false ∧ True))) →
        P1f ρ1 := by
      intro ρ1 ⟨hp1, hf⟩
      obtain ⟨hab, hf2⟩ := hf rfl
      exact ⟨hp1, trivial, hab, (hf2 rfl).1⟩
    let vrInnerT : Ty SrcS := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
    let vrResT : Ty SrcS := .prod (.opt (.opt vrInnerT)) hsT
    have hVR := vRecvC_step_sessOK M hk hHk h2Fit hEpFit (Γ := Γ1) (P := P1f)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, ρ⟩; exact haux ρ hp1.1.1)
      (esH (.fst .v0)) (esG (.fst .v0)) (.fst (.snd .v0))
      (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0)))
      (.snd (.snd .v0)) .none
      (sVal := fun ρ1 =>
        if (envHd ρ1).2.1 then (esVal (envTl ρ1)).1.1.2 else (esVal (envTl ρ1)).1.1.1)
      (cVal := fun ρ1 => (envHd ρ1).2.2)
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esH, Expr.eval, Env.get]
          exact hp1.1.2.1 ▸ hp1.1.2.2.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esG, Expr.eval, Env.get]
          exact hp1.1.2.1 ▸ hp1.1.2.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (pureAux_of_noOps M _ (by dsimp [pGet, cGsSt, esG, ExprOps]; repeat constructor)
        (fun _ _ _ => exprFitsW_pGet trivial trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp only [P1f, P1] at hp1
          simp only [envHd_cons, envTl_cons] at hp1 ⊢
          simp only [compilePureAuxExpr, Expr.v0, mapVarAux_zero, pGet, cGsSt, esG,
            Expr.eval, Env.get_cons_zero, hp1.1.2.1]
          exact ⟨rfl, hp1.1.2.2.1.vpP tup.2.1⟩))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨rfl, hp1.1.2.2.2.2⟩))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ _ hr => nomatch hr))
    refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + (0 + 0))))) + (B_sr + B_fr))
      (Bk := max B_cm B_inj) hVR ?_).conseq
      hImpP1f (fun _ _ _ h => h) (by omega)
    let Γ2 : List (Ty SrcS) := vrResT :: Γ1
    refine (pureAux_caseOptC M (Γ := Γ2) (a := .opt vrInnerT) (Be := 0) (Bbody := max B_cm B_inj)
      (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO Γ2 (.opt (.opt vrInnerT)))
        (Q := fun ρ2 y => y = (envHd ρ2).1)
        trivial (fun _ _ _ => trivial) (fun ρ2 _ _ => by cases ρ2; rfl))
      (Qa := fun ρ2 ri => (envHd ρ2).1 = some ri)
      (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
    · exact pureAux_ret_noOps M (Γ := Γ2)
        (by dsimp [esMk, esG, ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, esMk, esG, exprFitsW]; repeat constructor)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨vrRes, _ | ⟨tup, ρ⟩⟩
          dsimp only [P1f, P1] at hp2
          simp only [envHd_cons, envTl_cons] at hp2 ⊢
          simp only [compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux_zero, mapVarAux_succ,
            esMk, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp2.1.1.1.2.1]
          exact recvOutPost_of_active M hp2.1.1.2.2.1 hp2.1.1.2.2.2
            (hp2.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
            hp2.1.2.1 (fun _ _ _ h => nomatch h))
    · let Γ3 : List (Ty SrcS) := .opt vrInnerT :: Γ2
      refine (pureAux_caseOptC M (Γ := Γ3) (a := vrInnerT) (Be := 0) (Bbody := max B_cm B_inj)
        (pureAux_of_noOps M (.var .zero : Expr SrcOO Γ3 (.opt vrInnerT)) (Q := fun ρ3 y => y = envHd ρ3)
          trivial (fun _ _ _ => trivial) (fun ρ3 _ _ => by cases ρ3; rfl))
        (Qa := fun ρ3 vtup => envHd ρ3 = some vtup)
        (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
      · exact pureAux_ret_noOps M (Γ := Γ3)
          (by dsimp [esSetH, esMk, esG, esAbort, ExprOps]; repeat constructor)
          (fun _ _ _ => by dsimp [compilePureAuxExpr, esSetH, esMk, esG, esAbort, exprFitsW]; repeat constructor)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨vrRes, _ | ⟨tup, ρ⟩⟩⟩
            dsimp only [P1f, P1] at hp3
            simp only [envHd_cons, envTl_cons] at hp3 ⊢
            simp only [compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux_zero, mapVarAux_succ,
              esSetH, esMk, esG, esAbort, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
              hp3.1.1.1.1.2.1]
            exact recvOutPost_of_active M hp3.1.1.1.2.2.1 hp3.1.1.1.2.2.2
              (hp3.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
              hp3.1.1.2.1 (fun _ _ _ h => nomatch h))
      · -- `some (st', t', i', m')`: guard `nat (qep + 1) < t'` then `postTrivCommitOrInj_sessOK`
        let Γ4 : List (Ty SrcS) := vrInnerT :: Γ3
        refine (pureAux_iteC M (Γ := Γ4) (Bb := 0) (Bbody := max B_cm B_inj)
          (pureAux_of_noOps M (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr SrcOO Γ4 .bool)
            (Q := fun ρ4 b => b = decide (qep + 1 < (envHd ρ4).2.1))
            (by dsimp [ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨hQep1Fit, trivial⟩)
            (fun ρ4 _ _ => by rcases ρ4 with _ | ⟨_, _⟩; rfl))
          ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
        · exact pureAux_ret_noOps M (Γ := Γ4)
            (by dsimp [esSetH, esMk, esG, esAbort, ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp [compilePureAuxExpr, esSetH, esMk, esG, esAbort, exprFitsW]; repeat constructor)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨vrRes, _ | ⟨tup, ρ⟩⟩⟩⟩
              dsimp only [P1f, P1] at hp4
              simp only [envHd_cons, envTl_cons] at hp4 ⊢
              obtain ⟨⟨⟨⟨⟨_, hesEq, hGs0, _⟩, _, hab, hwin⟩, hHs, _⟩, _⟩, _⟩ := hp4.1
              simp only [compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v3, mapVarAux_zero, mapVarAux_succ,
                esSetH, esMk, esG, esAbort, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
                hesEq]
              exact recvOutPost_of_active M hab hwin (hGs0.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
                hHs (fun _ _ _ h => nomatch h))
        · exact postTrivCommitOrInj_step_sessOK M hk L qep cfg hLFit hL1Fit hHk hInjFull
            (.fst .v3) (.fst (.snd .v3)) (.snd .v2)
            (trivFn (esG (.fst .v3))
              (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
            (esBase := fun ρ4 => esVal (envTl (envTl (envTl (envTl ρ4)))))
            (fun ρ4 hp4 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
              exact haux ρ hp4.1.1.1.1.1.1)
            trivial trivial trivial
            (hTrivNo _ _ trivial ⟨trivial, trivial, trivial⟩)
            (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨vtup, _ | ⟨ri, _ | ⟨vrRes, _ | ⟨tup, ρ⟩⟩⟩⟩
              dsimp only [P1f, P1] at hp4
              simp only [envHd_cons, envTl_cons] at hp4
              have hsGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
                  ((compilePureAuxExpr M (esG (.fst .v3) : Expr SrcOO Γ4 (cGsTy vpT))).eval
                    (.cons vtup (.cons ri (.cons vrRes (.cons tup ρ))))) := by
                simp only [compilePureAuxExpr, Expr.v3, mapVarAux_zero, mapVarAux_succ, esG,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp4.1.1.1.1.1.2.1]
                exact hp4.1.1.1.1.1.2.2.1
              exact hTrivFit _ _ _ hsGs trivial ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
            (fun ρ4 hp4 => by
              rcases ρ4 with _ | ⟨⟨st0, t0, i0, m0⟩, _ | ⟨ri, _ | ⟨vrRes, _ | ⟨tup, ρ⟩⟩⟩⟩
              dsimp only [P1f, P1] at hp4
              simp only [envHd_cons, envTl_cons] at hp4 ⊢
              have hvrEq : vrRes.1 = some (some (st0, t0, i0, m0)) := hp4.1.1.2.trans (congrArg some hp4.1.2)
              have hvrOk := hp4.1.1.1.2.2 st0 t0 i0 m0 hvrEq
              have htQep : t0 ≤ qep + 1 := Nat.not_lt.mp (of_decide_eq_false hp4.2.symm)
              simp only [compilePureAuxExpr, Expr.v2, Expr.v3, mapVarAux_zero, mapVarAux_succ,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
              exact ⟨hp4.1.1.1.1.1.2.1, hp4.1.1.1.1.2.2.1, hp4.1.1.1.1.2.2.2,
                hp4.1.1.1.1.1.2.2.1, hp4.1.1.1.2.1, hvrOk.2.2.2.1, htQep,
                hvrOk.2.1, hvrOk.2.2.1, hvrOk.2.2.2.2⟩)


/-- **`injectEC_step_sessOK`**: proves `RecvOutPost` on `injectEC hk L Δ qep cfg es arg` with dynamic
work **`used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem injectEC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (injectEC hk L Δ qep cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectCore_step_sessOK M hk L Δ qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hHk hOps
    (fun _ _ hs hp => exprOps_false_cTrivialE L Δ hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialE M L Δ (fits_mono (Nat.le_succ L) hL1Fit) hEpDFit sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`injectEC_sessOK`**: proves `RecvOutPost` on `injectEC hk L Δ qep cfg es arg` with dynamic
work **`used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem injectEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsOK (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (injectEC hk L Δ qep cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectCore_step_sessOK M hk L Δ qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hHk.toStep hOps
    (fun _ _ hs hp => exprOps_false_cTrivialE L Δ hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialE M L Δ (fits_mono (Nat.le_succ L) hL1Fit) hEpDFit sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`injectECB1_sessOK`**: proves `RecvOutPost` on `injectECB1 hk L qep tStar cfg es arg` with
dynamic work **`used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem injectECB1_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L qep tStar : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp2Fit : Fits w (epCap + 2)) (hQep1Fit : Fits w (qep + 1)) (htStarFit : Fits w tStar)
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsOK (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (injectECB1 hk L qep tStar cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectCore_step_sessOK M hk L 2 qep (fun sE posE => cTrivialB1E L tStar sE posE) cfg
    h2Fit hL1Fit hEpFit hEp2Fit hQep1Fit hHk.toStep hOps
    (fun _ _ hs hp => exprOps_false_cTrivialB1E L tStar hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialB1E M L tStar (fits_mono (Nat.le_succ L) hL1Fit) hEp2Fit htStarFit
        sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- Shared parametric core for `deliverForgeEC` (`trivFn := cTrivialE L Δ`) and
`deliverForgeECB1` (`trivFn := cTrivialB1E L tStar`). -/
private def deliverForgeCoreC
    {I₁ : Iface SrcS (unifSpec + W)} {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L qep : ℕ) (trivFn : ∀ {Γ'}, Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT)) →
      Expr SrcOO Γ' posTy → Expr SrcOO Γ' .bool)
    (cfg : ConfigEC SrcOO) {Γ'} (es : Expr SrcOO Γ'
      (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ' (.prod .bool (.prod (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
          (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))) :
    Comp SrcOO I₁ Γ'
      (.prod (.opt (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
        (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT)) :=
  let s01 := esG (.fst .v0)
  .bind (.ret (.pair es arg))
    (.ite (orE (esAbort (.fst .v0)) (cGsWin s01)) (.ret (.pair .none (.fst .v0)))
      (.caseOpt (cInTransitE L s01 (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))
        (.ret (.pair .none (.fst .v0)))
        (let s02 := esG (.fst .v1)
         let p02 := Expr.fst (.snd .v1)
         let c02 := Expr.fst (.snd (.snd .v1))
         let c'02 := Expr.snd (.snd (.snd .v1))
         let bad1 :=
           orE (isSomeE (cInTransitE L s02 (otherE p02) c'02))
             (orE (cCompContainsE L s02 (cRecPos .v0)) (.not (hdrEqE c02 c'02)))
         .ite bad1 (.ret (.pair .none (.fst .v1)))
           (.bind (vRecvC hk (esH (.fst .v1)) s02 p02 (pGet (cGsSt s02) p02) c'02 .none) (.caseOpt (.fst .v0)
               (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
               (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v1))))
                 (let es4' : Expr SrcOO _ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
                       γvT svT ssvT rsvT) hsT) :=
                   esSetH (.fst .v4) (.snd .v2)
                  let s05 := esG (.fst .v4)
                  let p05 := Expr.fst (.snd .v4)
                  let pos := Expr.pair (otherE p05) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
                  .ite (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                      (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
                    (.ret (.pair (.some (.inl .unit)) es4'))
                    (.ite (trivFn s05 pos)
                      (.bind (commitEC hk L es4' s05 p05 (pGet (cGsSt s05) p05) (.fst .v0) pos)
                        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                            (.some (.inr (.pair (.fst (.snd .v2))
                              (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                            (esSetG (.snd .v1) .v0)))))
                      (.ret (.pair (.some (.inl .unit)) (esSetG es4' (.ite (cfg.injectFullE (.fst (.snd .v0)))
                            (cGsSetWin s05 (.bool true)) s05))))))))))))

private theorem deliverForgeCore_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L qep : ℕ) (trivFn : ∀ {Γ'},
      Expr SrcOO Γ' (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)) →
      Expr SrcOO Γ' posTy → Expr SrcOO Γ' .bool)
    (cfg : ConfigEC SrcOO) {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hQep1Fit : Fits w (qep + 1)) {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hTrivNo : ∀ {Γ'} (sE : Expr SrcOO Γ' _) (posE : Expr SrcOO Γ' posTy),
      ExprOps (fun _ => False) sE → ExprOps (fun _ => False) posE →
      ExprOps (fun _ => False) (trivFn sE posE))
    (hTrivFit : ∀ {Γ'} (sE : Expr SrcOO Γ' _) (posE : Expr SrcOO Γ' posTy) (ρ : Env (mapCtx M.fSort auxT Γ')),
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M sE).eval ρ) →
      exprFitsW w enc (compilePureAuxExpr M sE) ρ →
      exprFitsW w enc (compilePureAuxExpr M posE) ρ →
      exprFitsW w enc (compilePureAuxExpr M (trivFn sE posE)) ρ)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (.prod (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverForgeCoreC hk L qep trivFn cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v :=
    fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let vpT := @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT
  let esT := esTy vpT hsT
  let hct := ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
  let tupT : Ty SrcS := .prod esT (.prod .bool (.prod hct hct))
  let Γ1 : List (Ty SrcS) := tupT :: Γ
  let Btot := 2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj
  dsimp only [deliverForgeCoreC]
  refine (pureAux_bind M (Bc := 0) (Bk := Btot)
    (Qa := fun ρ (tup : (mapTy M.fSort tupT).denote) =>
      tup.1 = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK tup.2.2.1 ∧ HdrCtOK tup.2.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es arg) ⟨hesNo, hargNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, hargFit ρ hp hρ⟩)
      (fun ρ hp hρ => hPre ρ hp hρ)))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add Btot).le
  have hAbWin : SessOK w enc A Wd
      (fun ρ1 : Env (mapCtx M.fSort auxT Γ1) =>
        P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
          GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ1)).1 ∧
          HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2.1 ∧ HdrCtOK (envHd ρ1).2.2.2)
      (lRE I hw0 (compilePureAuxExpr M (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0))) : Expr SrcOO Γ1 .bool)))
      (fun ρ1 b => b = ((esVal (envTl ρ1)).2.2 || (esVal (envTl ρ1)).1.2.2.1)) 0 :=
    pureAux_of_noOps M _ (by dsimp [orE, esAbort, cGsWin, esG, ExprOps]; repeat constructor)
      (fun _ _ _ => exprFitsW_orE trivial trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1 ⊢
        change (orE (compilePureAuxExpr M (esAbort (.fst .v0)))
          (compilePureAuxExpr M (cGsWin (esG (.fst .v0))))).eval (.cons tup ρ) = _
        rw [eval_orE]
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esAbort, cGsWin, esG, Expr.eval, Env.get]
        rw [hp1.2.1])
  refine (pureAux_iteC M (Γ := Γ1) (Bb := 0) (Bbody := Btot) hAbWin ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add Btot).le
  · exact pureAux_ret_noOps M (Γ := Γ1)
      (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨tup, ρ⟩
        simp only [envHd_cons, envTl_cons] at hp1
        dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
        rw [hp1.1.2.1]
        exact recvOutPost_idle_step M hVpPrePost hp1.1.2.2.1 (hHk.hs_mono _ hp1.1.2.2.2.1))
  · -- Active: `cInTransitE` on `c0`
    let P1 : Env (mapCtx M.fSort auxT Γ1) → Prop := fun ρ1 =>
      (P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal (envTl ρ1)).1 ∧
        HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2.1 ∧ HdrCtOK (envHd ρ1).2.2.2) ∧
      false = ((esVal (envTl ρ1)).2.2 || (esVal (envTl ρ1)).1.2.2.1)
    have hInTr1 := cInTransitE_sessOK M (Γ := Γ1) (P := P1) L hLFit
      (s := esG (.fst .v0)) (qp := otherE (.fst (.snd .v0))) (c := .fst (.snd (.snd .v0)))
      (Qc := fun _ cv => HdrCtOK cv)
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, esG, Expr.eval, Env.get]
          exact hp1.1.2.1 ▸ hp1.1.2.2.1))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.1.2.2.2.2.1))
      (fun ρ1 r cval x y hp1 hr hc hrx hcy => by
        rcases ρ1 with _ | ⟨_, ρ⟩
        exact hOps.eqT_rec r cval x y _ (haux ρ hp1.1.1) hr hc hrx hcy)
      (fun ρ1 r cval hp1 hr hc => by
        rcases ρ1 with _ | ⟨_, ρ⟩
        exact hOps.eqE_rec r cval _ (haux ρ hp1.1.1) hr hc)
      hOps.heqT hOps.heqE
    let Bafter1 := used * (B_eqT + B_eqE) + B_eqT + (B_sr + B_fr) + max B_cm B_inj
    refine (pureAux_caseOptC M (Γ := Γ1) (a := cRecTy)
      (Be := (0 + (0 + 0)) + used * (B_eqT + B_eqE)) (Bbody := Bafter1)
      hInTr1
      (Qa := fun _ r1 => r1.1.2.1 ≤ epCap ∧ r1.1.2.2 ≤ maxAccCap ∧ RecOK r1)
      (fun _ r1 _ hr => hr r1 rfl) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [Btot, Bafter1]; omega)
    · exact pureAux_ret_noOps M (Γ := Γ1)
        (by dsimp [ExprOps]; repeat constructor)
        (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨tup, ρ⟩
          dsimp only [P1] at hp1
          simp only [envHd_cons, envTl_cons] at hp1
          dsimp [compilePureAuxExpr, Expr.v0, mapVarAux, Expr.eval, Env.get]
          rw [hp1.1.1.2.1]
          exact recvOutPost_idle_step M hVpPrePost hp1.1.1.2.2.1 (hHk.hs_mono _ hp1.1.1.2.2.2.1))
    · -- `some r1`: `bad1` check (`cInTransitE` on `c'0`, `cCompContainsE`, `hdrEqE`)
      let Γ2 : List (Ty SrcS) := cRecTy :: Γ1
      let P2 : Env (mapCtx M.fSort auxT Γ2) → Prop := fun ρ2 =>
        P1 (envTl ρ2) ∧ ((envHd ρ2).1.2.1 ≤ epCap ∧ (envHd ρ2).1.2.2 ≤ maxAccCap ∧ RecOK (envHd ρ2))
      have hInTr2 := cInTransitE_sessOK M (Γ := Γ2) (P := P2) L hLFit
        (s := esG (.fst .v1)) (qp := otherE (.fst (.snd .v1))) (c := .snd (.snd (.snd .v1)))
        (Qc := fun _ cv => HdrCtOK cv)
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
            dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, esG, Expr.eval, Env.get]
            exact hp2.1.1.2.1 ▸ hp2.1.1.2.2.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.1.1.2.2.2.2.2))
        (fun ρ2 r cval x y hp2 hr hc hrx hcy => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
          exact hOps.eqT_rec r cval x y _ (haux ρ hp2.1.1.1) hr hc hrx hcy)
        (fun ρ2 r cval hp2 hr hc => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
          exact hOps.eqE_rec r cval _ (haux ρ hp2.1.1.1) hr hc)
        hOps.heqT hOps.heqE
      have hCompC : SessOK w enc A Wd P2 (lRE I hw0 (compilePureAuxExpr M
              (cCompContainsE L (esG (.fst .v1)) (cRecPos .v0) : Expr SrcOO Γ2 .bool)))
          (fun _ _ => True) 0 :=
        pureAux_of_noOps M _ (exprOps_false_cCompContainsE L trivial trivial)
          (fun ρ2 _ _ => exprFitsW_cCompContainsE M L (esG (.fst .v1)) (cRecPos .v0) ρ2 trivial trivial)
          (fun _ _ _ => trivial)
      have hHdr := hdrEqE_sessOK M (Γ := Γ2) (P := P2)
        (c₁ := .fst (.snd (.snd .v1))) (c₂ := .snd (.snd (.snd .v1)))
        (Q₁ := fun _ cv => HdrCtOK cv) (Q₂ := fun _ cv => HdrCtOK cv)
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.1.1.2.2.2.2.1))
        (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.1.1.2.2.2.2.2))
        (fun ρ2 a b x y hp2 ha hb hax hby => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
          exact hOps.eqT_hdr a b x y _ (haux ρ hp2.1.1.1) ha hb hax hby)
        hOps.heqT
      have hNotHdr : SessOK w enc A Wd P2 (lRE I hw0 (compilePureAuxExpr M
              (.not (hdrEqE (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))) : Expr SrcOO Γ2 .bool)))
          (fun _ _ => True) ((0 + 0) + B_eqT) := by
        dsimp only [compilePureAuxExpr]
        exact SessOK.conseq (liftReE_not hHdr) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      have hBad1 := liftReE_orE_ok M (liftReE_isSomeE_ok M hInTr2) (liftReE_orE_ok M hCompC hNotHdr)
      refine (pureAux_iteC M (Γ := Γ2) (Bb := ((0 + (0 + 0)) + used * (B_eqT + B_eqE)) + (0 + ((0 + 0) + B_eqT)))
        (Bbody := (B_sr + B_fr) + max B_cm B_inj)
        hBad1 ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [Bafter1]; omega)
      · exact pureAux_ret_noOps M (Γ := Γ2)
          (by dsimp [ExprOps]; repeat constructor)
          (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with _ | ⟨r1, _ | ⟨tup, ρ⟩⟩
            dsimp only [P2, P1] at hp2
            simp only [envHd_cons, envTl_cons] at hp2
            dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, Expr.eval, Env.get]
            rw [hp2.1.1.1.2.1]
            exact recvOutPost_idle_step M hVpPrePost hp2.1.1.1.2.2.1 (hHk.hs_mono _ hp2.1.1.1.2.2.2.1))
      · -- `bad1 = false`: run `vRecvC` on `c'0`
        let P2f : Env (mapCtx M.fSort auxT Γ2) → Prop := fun ρ2 => P2 ρ2 ∧ True
        let vrInnerT : Ty SrcS := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
        let vrResT : Ty SrcS := .prod (.opt (.opt vrInnerT)) hsT
        have hVR := vRecvC_step_sessOK M hk hHk h2Fit hEpFit (Γ := Γ2) (P := P2f)
          (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact haux ρ hp2.1.1.1.1)
          (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
          (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1)))
          (.snd (.snd (.snd .v1))) .none
          (sVal := fun ρ2 =>
            if (envHd (envTl ρ2)).2.1 then (esVal (envTl (envTl ρ2))).1.1.2
            else (esVal (envTl (envTl ρ2))).1.1.1)
          (cVal := fun ρ2 => (envHd (envTl ρ2)).2.2.2)
          (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
              dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, esH, Expr.eval, Env.get]
              exact hp2.1.1.1.2.1 ▸ hp2.1.1.1.2.2.2.1))
          (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
              dsimp [compilePureAuxExpr, Expr.v1, mapVarAux, esG, Expr.eval, Env.get]
              exact hp2.1.1.1.2.1 ▸ hp2.1.1.1.2.2.1))
          (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (pureAux_of_noOps M _ (by dsimp [pGet, cGsSt, esG, ExprOps]; repeat constructor)
            (fun _ _ _ => exprFitsW_pGet trivial trivial)
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨_, _ | ⟨tup, ρ⟩⟩
              dsimp only [P2f, P2, P1] at hp2
              simp only [envHd_cons, envTl_cons] at hp2 ⊢
              simp only [compilePureAuxExpr, Expr.v1, mapVarAux_zero, mapVarAux_succ,
                pGet, cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
                hp2.1.1.1.2.1]
              exact ⟨rfl, hp2.1.1.1.2.2.1.vpP tup.2.1⟩))
          (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial)
            (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, hp2.1.1.1.2.2.2.2.2⟩))
          (pureAux_of_noOps M _ trivial (fun _ _ _ => trivial) (fun _ _ _ _ hr => nomatch hr))
        refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + (0 + 0))))) + (B_sr + B_fr))
          (Bk := max B_cm B_inj) hVR ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
        let Γ3 : List (Ty SrcS) := vrResT :: Γ2
        refine (pureAux_caseOptC M (Γ := Γ3) (a := .opt vrInnerT) (Be := 0) (Bbody := max B_cm B_inj)
          (pureAux_of_noOps M (.fst (.var .zero) : Expr SrcOO Γ3 (.opt (.opt vrInnerT)))
            (Q := fun ρ3 y => y = (envHd ρ3).1)
            trivial (fun _ _ _ => trivial) (fun ρ3 _ _ => by cases ρ3; rfl))
          (Qa := fun ρ3 ri => (envHd ρ3).1 = some ri)
          (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
        · exact pureAux_ret_noOps M (Γ := Γ3)
            (by dsimp [esMk, esG, ExprOps]; repeat constructor)
            (fun _ _ _ => by dsimp [compilePureAuxExpr, esMk, esG, exprFitsW]; repeat constructor)
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩
              dsimp only [P2f, P2, P1] at hp3
              simp only [envHd_cons, envTl_cons] at hp3 ⊢
              have habw := Bool.or_eq_false_iff.mp hp3.1.1.1.1.2.symm
              simp only [compilePureAuxExpr, Expr.v0, Expr.v2, mapVarAux_zero, mapVarAux_succ,
                esMk, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp3.1.1.1.1.1.2.1]
              exact recvOutPost_of_active M habw.1 habw.2
                (hp3.1.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
                hp3.1.2.1 (fun _ _ _ h => nomatch h))
        · let Γ4 : List (Ty SrcS) := .opt vrInnerT :: Γ3
          refine (pureAux_caseOptC M (Γ := Γ4) (a := vrInnerT) (Be := 0) (Bbody := max B_cm B_inj)
            (pureAux_of_noOps M (.var .zero : Expr SrcOO Γ4 (.opt vrInnerT)) (Q := fun ρ4 y => y = envHd ρ4)
              trivial (fun _ _ _ => trivial) (fun ρ4 _ _ => by cases ρ4; rfl))
            (Qa := fun ρ4 vtup => envHd ρ4 = some vtup)
            (fun _ _ _ h => h.symm) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
          · exact pureAux_ret_noOps M (Γ := Γ4)
              (by dsimp [esSetH, esMk, esG, esAbort, ExprOps]; repeat constructor)
              (fun _ _ _ => by dsimp [compilePureAuxExpr, esSetH, esMk, esG, esAbort, exprFitsW]; repeat constructor)
              (fun ρ4 hp4 _ => by
                rcases ρ4 with _ | ⟨_, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩
                dsimp only [P2f, P2, P1] at hp4
                simp only [envHd_cons, envTl_cons] at hp4 ⊢
                have habw := Bool.or_eq_false_iff.mp hp4.1.1.1.1.1.2.symm
                simp only [compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v3, mapVarAux_zero, mapVarAux_succ,
                  esSetH, esMk, esG, esAbort, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
                  hp4.1.1.1.1.1.1.2.1]
                exact recvOutPost_of_active M habw.1 habw.2
                  (hp4.1.1.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
                  hp4.1.1.2.1 (fun _ _ _ h => nomatch h))
          · -- `some (st', t', i', m')`: guard `orE (qep + 1 < t') (!(t' == posEpoch (cRecPos r1)))`
            let Γ5 : List (Ty SrcS) := vrInnerT :: Γ4
            refine (pureAux_iteC M (Γ := Γ5) (Bb := 0) (Bbody := max B_cm B_inj) (pureAux_of_noOps M
                (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                  (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))) : Expr SrcOO Γ5 .bool)
                (Q := fun ρ5 b => b = false → (envHd ρ5).2.1 ≤ qep + 1)
                (by dsimp [orE, posEpoch, cRecPos, ExprOps]; repeat constructor)
                (fun _ _ _ =>
                  exprFitsW_orE (w := w) (enc := enc)
                    (a := compilePureAuxExpr M (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr SrcOO Γ5 .bool))
                    (b := compilePureAuxExpr M (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3))) :
                        Expr SrcOO Γ5 .bool))
                    ⟨hQep1Fit, trivial⟩ ⟨trivial, trivial⟩)
                (fun ρ5 _ _ hb => by
                  rcases ρ5 with _ | ⟨vtup, ρr⟩
                  simp only [envHd_cons]
                  change (orE (compilePureAuxExpr M (.lt (.nat (qep + 1)) (.fst (.snd .v0))))
                    (compilePureAuxExpr M (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))).eval
                    (.cons vtup ρr) = false at hb
                  rw [eval_orE, Bool.or_eq_false_iff] at hb
                  exact Nat.not_lt.mp (of_decide_eq_false hb.1)))
              ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
            · exact pureAux_ret_noOps M (Γ := Γ5)
                (by dsimp [esSetH, esMk, esG, esAbort, ExprOps]; repeat constructor)
                (fun _ _ _ => by dsimp [compilePureAuxExpr, esSetH, esMk, esG, esAbort, exprFitsW]; repeat constructor)
                (fun ρ5 hp5 _ => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                  dsimp only [P2f, P2, P1] at hp5
                  simp only [envHd_cons, envTl_cons] at hp5 ⊢
                  obtain ⟨⟨⟨⟨⟨⟨⟨_, hesEq, hGs0, _⟩, habwEq⟩, _⟩, _⟩, hHs, _⟩, _⟩, _⟩ := hp5.1
                  have habw := Bool.or_eq_false_iff.mp habwEq.symm
                  simp only [compilePureAuxExpr, Expr.v0, Expr.v2, Expr.v4, mapVarAux_zero, mapVarAux_succ,
                    esSetH, esMk, esG, esAbort, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
                    hesEq]
                  exact recvOutPost_of_active M habw.1 habw.2 (hGs0.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost)
                    hHs (fun _ _ _ h => nomatch h))
            · exact postTrivCommitOrInj_step_sessOK M hk L qep cfg hLFit hL1Fit hHk hInjFull
                (.fst .v4) (.fst (.snd .v4)) (.snd .v2)
                (trivFn (esG (.fst .v4))
                  (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                (esBase := fun ρ5 => esVal (envTl (envTl (envTl (envTl (envTl ρ5))))))
                (fun ρ5 hp5 => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
                  exact haux ρ hp5.1.1.1.1.1.1.1.1)
                trivial trivial trivial
                (hTrivNo _ _ trivial ⟨trivial, trivial, trivial⟩)
                (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun ρ5 hp5 _ => by
                  rcases ρ5 with _ | ⟨vtup, _ | ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                  dsimp only [P2f, P2, P1] at hp5
                  simp only [envHd_cons, envTl_cons] at hp5
                  have hsGs : GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
                      ((compilePureAuxExpr M (esG (.fst .v4) : Expr SrcOO Γ5 (cGsTy vpT))).eval
                        (.cons vtup (.cons ri (.cons vrRes (.cons r1 (.cons tup ρ)))))) := by
                    simp only [compilePureAuxExpr, Expr.v4, mapVarAux_zero, mapVarAux_succ, esG,
                      Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hp5.1.1.1.1.1.1.1.2.1]
                    exact hp5.1.1.1.1.1.1.1.2.2.1
                  exact hTrivFit _ _ _ hsGs trivial ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
                (fun ρ5 hp5 => by
                  rcases ρ5 with _ | ⟨⟨st0, t0, i0, m0⟩, _ | ⟨ri, _ | ⟨vrRes, _ | ⟨r1, _ | ⟨tup, ρ⟩⟩⟩⟩⟩
                  dsimp only [P2f, P2, P1] at hp5
                  simp only [envHd_cons, envTl_cons] at hp5 ⊢
                  have habw := Bool.or_eq_false_iff.mp hp5.1.1.1.1.1.1.2.symm
                  have hvrEq : vrRes.1 = some (some (st0, t0, i0, m0)) := hp5.1.1.2.trans (congrArg some hp5.1.2)
                  have hvrOk := hp5.1.1.1.2.2 st0 t0 i0 m0 hvrEq
                  simp only [compilePureAuxExpr, Expr.v2, Expr.v4, mapVarAux_zero, mapVarAux_succ,
                    Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                  exact ⟨hp5.1.1.1.1.1.1.1.2.1, habw.1, habw.2,
                    hp5.1.1.1.1.1.1.1.2.2.1, hp5.1.1.1.2.1, hvrOk.2.2.2.1,
                    hp5.2 trivial, hvrOk.2.1, hvrOk.2.2.1, hvrOk.2.2.2.2⟩)


/-- **`deliverForgeEC_step_sessOK`**: proves `RecvOutPost` on `deliverForgeEC hk L Δ qep cfg es arg`
with dynamic work **`2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem deliverForgeEC_step_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (.prod (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverForgeEC hk L Δ qep cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeCore_step_sessOK M hk L qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hQep1Fit hHk hOps
    (fun _ _ hs hp => exprOps_false_cTrivialE L Δ hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialE M L Δ (fits_mono (Nat.le_succ L) hL1Fit) hEpDFit sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`deliverForgeEC_sessOK`**: proves `RecvOutPost` on `deliverForgeEC hk L Δ qep cfg es arg`
with dynamic work **`2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem deliverForgeEC_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (.prod (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsOK (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverForgeEC hk L Δ qep cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeCore_step_sessOK M hk L qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hQep1Fit hHk.toStep hOps
    (fun _ _ hs hp => exprOps_false_cTrivialE L Δ hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialE M L Δ (fits_mono (Nat.le_succ L) hL1Fit) hEpDFit sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`deliverForgeECB1_sessOK`**: proves `RecvOutPost` on
`deliverForgeECB1 hk L qep tStar cfg es arg` with dynamic work
**`2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj`**. -/
theorem deliverForgeECB1_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (sSig)}
    (M : PureAuxBundle SrcS (sSig) SrcOO (aFig8Ops) I₁ (withAtomicSmp I) auxT) {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L qep tStar : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp2Fit : Fits w (epCap + 2)) (hQep1Fit : Fits w (qep + 1)) (htStarFit : Fits w tStar)
    {AuxOK : auxT.denote → Prop} {VpPre VpMid VpPost :
      (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
    {HsOK : (mapTy M.fSort hsT).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (lRE I hw0 (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) B_inj)
    {Γ : List (Ty SrcS)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT) hsT))
    (arg : Expr SrcOO Γ (.prod .bool (.prod (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)
        (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))))
    {esVal : Env (mapCtx M.fSort auxT Γ) →
      (mapTy M.fSort (esTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
        γvT svT ssvT rsvT) hsT)).denote}
    (hesNo : ExprOps (fun _ => False) es) (hargNo : ExprOps (fun _ => False) arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M es) ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M arg) ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (compilePureAuxExpr M es).eval ρ = esVal ρ ∧
      GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (esVal ρ).1 ∧
      HsOK (esVal ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.1 ∧
      HdrCtOK ((compilePureAuxExpr M arg).eval ρ).2.2) :
    SessOK w enc A Wd P (lRC I hw0 (compilePureAuxComp M (deliverForgeECB1 hk L qep tStar cfg es arg)))
      (fun ρ res => RecvOutPost M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeCore_step_sessOK M hk L qep (fun sE posE => cTrivialB1E L tStar sE posE) cfg
    h2Fit hL1Fit hEpFit hQep1Fit hHk.toStep hOps
    (fun _ _ hs hp => exprOps_false_cTrivialB1E L tStar hs hp) (fun sE posE ρ hs hsF hpF =>
      exprFitsW_cTrivialB1E M L tStar (fits_mono (Nat.le_succ L) hL1Fit) hEp2Fit htStarFit
        sE posE ρ hs hsF hpF)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

end OuterHandlers

end Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
