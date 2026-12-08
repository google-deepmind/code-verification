/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Certs  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes

/-!
# `AutoAbsIntV2` Caps, 12-Arm Algebraic `a1g → a1s` Transfer, & `AuSigReach2` (`AuthSigV2Reach`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ramWireMax)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authQT)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (a1gParams2Ty bindV caseOptV extractHC fgSimTy findHonestHC findMV honestPeerHC letV)
open SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp mapExpr tlAuthSigDdh)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels aNoneAtomicE authQueryAtomicTy authRespAtomicTy
   authSendQAtomicTy dispatchAuthQ liftExpr1 liftExpr2 wk1 wk2)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv a1gArm_registerKey
   a1gArm_revealDh a1gArm_roQuery a1gHaltGuard2E a1gWrapCoreArm a1s2KindInit a1s2ShadowStTy
   a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh
   a1sArm_roQuery a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE a1sPutSimSigBE
   a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm auxFgCtrE auxFgRoAvlE auxFgRootCtrE
   auxFgRootRoAvlE auxFgRootSessE auxFgSessE auxPutSessSliceE auxRawAvlE auxSessSliceE
   fgAuthShadowAuxTy fgAuxMkE fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin fgCoreArm_recv
   fgCoreArm_registerKey fgCoreArm_revealDh fgCoreArm_roQuery fgCoreOutTy liftCs1 liftGdh1)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH a1s2KindHandleH
   a1s2KindProgH a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH a1sSendCheckLegCH
   fgCoreArm_genSPKH fgCoreArm_roRootQueryH fgCoreArm_sendH)
open Compile.Auto.AstMetric (AstCostSpec astCompM astExprM)
open Compile.CompCompileOn (QueriesIn)
open Compile.CompileSim (compQFit)
open Compile.Interface (AnsPred gsupp wireEval)
open Compile.MacroWord.Ser (sEnc)
open Compile.ReSamp (reSampC)
open Compile.Spec (compFitsW)
open AuthGdhDynXArms (AuthGdhSideNoWireMax auGdhStShp auGdh_capSend auTGdhSetupSum)
open AuthGdhDynXShort (auGdhLowCapG)
open AuthGdhFitsSide (auTGdh_fits_core auTGdh_fits_of_side)
open AuthGdhRespEnc (auGdhRespShpK authRdec_encode_le_of_valLev)
open AuthGdhRespStep (auGdhTightStShp)
open AuthSigV2Certs (AuComp AuExpr IAu RawAns auTSigAns
  fgCoreArm_roQuery_eq_ren fgCoreArm_roRootQueryH_eq_ren)
open AuthSigValLev (AuSigQArgInv AuSigShortDom BLen CheckPostGen EnvLN EnvLev EnvLevShp NatLN
  TyLev ValLev auAuthSigDdhCapG_canon_eq auSigFinShp auSigPaShp auSigQShp auSigRespShp
  checkCompPost checkCompPostAux checkPostGen_liftCs1 compDelta compLNOk envLevCapOk
  evalCompLev evalCompLev_rename evalExprLev evalExprLev_rename exprDelta exprLNOk sampIdxCap
  sumCapsComp sumCapsExpr tyLevCapOk tyLevConst tyLevLeB tyLevNormL4 valLev_of_leB)
open CanonAuFuelsT (canonAuTSigR canonAuTruncC)
open CanonComp (AuthSigDdhTagInRange ansBridgeReSamp tightWidths)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open PqCanonFuels (authNIO_ge_n)
open PqCanonKeyIndArmLeaves (kiSdJ)
open PqCanonKiInitFin (noQB)
open PqCanonSimHoles (authAnsCap)
open PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open UnboundedAssembly (authNIO)

abbrev AuSt := a1s2ShadowStTy
abbrev A1G := a1g2ShadowStTy
abbrev AuQ := authQueryAtomicTy
abbrev AuR := authRespAtomicTy
abbrev SumRS := embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sRS .unit)
abbrev S2 := AuthGdhSideNoWireMax
abbrev Arm (σ out α : Ty pqAtomicSig) := AuComp [α, σ, AuQ] out
abbrev ALow (w : ℕ) (hw0 : 0 < w) :=
  nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auGdhLowCapG
abbrev QDom17 := KernelSimCompile.AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
abbrev FOf := AuthKindFuels.ofBudget
abbrev FitsS (w : ℕ) (hw : 0 < w) {Γ t} (c : Comp pqAtomicOps (kiSdJ w hw) Γ t) (ρ : Env Γ) :=
  compFitsW (I := kiSdJ w hw) w sEnc (auTSigAns w hw) c ρ
abbrev QDomS (w : ℕ) (hw : 0 < w) {Γ t} (c : Comp pqAtomicOps (kiSdJ w hw) Γ t) (ρ : Env Γ) :=
  compQFit (I := kiSdJ w hw) (auTSigAns w hw) QDom17 c ρ
abbrev QLowS (w : ℕ) (hw : 0 < w) {Γ t} (c : Comp pqAtomicOps (kiSdJ w hw) Γ t) (ρ : Env Γ) :=
  compQFit (I := kiSdJ w hw) (ALow w hw) AuSigShortDom c ρ
abbrev q5O (q : TyLev AuQ) := q.2.2.2.2
abbrev q9O (q : TyLev AuQ) := (q5O q).2.2.2.2
abbrev qTl (stS : TyLev AuSt) (qS : TyLev AuQ) := EnvLevShp.cons stS (.cons qS .nil)
private abbrev cT {Γ t} (c : AuComp Γ t) := canonAuTruncC tightWidths c
private abbrev qA := auSigQShp
private abbrev andIff := @Bool.and_eq_true_iff

@[expose] def mkSigStShp (stG : TyLev A1G) : TyLev AuSt :=
  let c0 := BLen.const 0; let c32 := BLen.const 32; let g30k : BLen := ⟨30000, 0, 0, 0, 1⟩
  ((((tyLevConst c32 _, stG.1.1.2), tyLevConst c0 _),
    (tyLevConst c0 _, (c32, (g30k, g30k)))), stG.2)

private abbrev stT : TyLev AuSt := mkSigStShp auGdhTightStShp
private abbrev stShort := mkSigStShp auGdhStShp
private abbrev rCap : TyLev AuR := auGdhRespShpK 30000 932068
private abbrev rRo : TyLev AuR := auGdhRespShpK 0 0
local macro "kLe" : tactic => `(tactic| exact Nat.le_of_ble_eq_true (by kernel_rfl))

/-! ## §1. `AuthGdhSideNoWireMax` Width Headroom via `auTGdh_fits_core` -/

theorem hw0_of {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : S2 S b w n) : 0 < w := by
  have := hs.1.1; omega

theorem authNIO_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : S2 S b w n) :
    n + 2 ^ 18 ≤ authNIO n ∧ authNIO n < 2 ^ w ∧ authNIO n < 2 ^ 192 := by
  have hf := (auTGdh_fits_core hs le_rfl (k := 0) (Nat.zero_le _) (D := 0) (Nat.zero_le _)
    (N0 := authNIO n) (A := 0) (B := 0) (C := 0) (by omega) (by decide) (by decide) (by decide)).2.2.2
  have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hs.1.2
  unfold Fits at hf; exact ⟨Nat.le_max_left _ _, by omega, by omega⟩

/-! ## §2. `AutoAbsIntV2` (`AstCostSpec` + `auto_static_v2`) & Unified `HandleMetric` -/

private def sumCapsSpec : AstCostSpec pqAtomicSig pqAtomicOps IAu where
  cNat := id; cMulK := id; cDivK := id; cModK := id; cAppendL := id; cFindB := id
  cAnyB := id; cMapB := id; cFoldrB := id; cSample := sampIdxCap; cIter := id
  cFindM := id; cAnyM := id; cMapM := id; cConsumeFirstM := id; cFoldM := id

private theorem scExprEq : ∀ {Γ t} (e : AuExpr Γ t), sumCapsExpr e = astExprM sumCapsSpec e := by
  intro _ _ e; induction e <;> simp [sumCapsExpr, astExprM, sumCapsSpec, *]
private theorem scCompEq : ∀ {Γ t} (c : AuComp Γ t), sumCapsComp c = astCompM sumCapsSpec c := by
  intro _ _ c; induction c <;> simp [sumCapsComp, astCompM, sumCapsSpec, scExprEq, *]
private theorem scExprRen {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : AuExpr Γ t) :
    sumCapsExpr (exprRename ξ e) = sumCapsExpr e := by induction e generalizing Δ <;> simp [exprRename, sumCapsExpr, *]
private theorem scCompRen {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : AuComp Γ t) :
    sumCapsComp (compRename ξ c) = sumCapsComp c := by induction c generalizing Δ <;> simp [compRename, sumCapsComp, scExprRen, *]
private theorem edRen {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : AuExpr Γ t) :
    exprDelta (exprRename ξ e) = exprDelta e := by induction e generalizing Δ <;> simp [exprRename, exprDelta, AuthSigValLev.isNatLit?_rename, *]

/-- **`AutoAbsIntV2` (`auto_static_v2`)**: `sumCapsComp` on `init` & `finish`. -/
private theorem scIF (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1s2KindProgH S b)).init ≤ 4 * auTGdhSetupSum S + 100000 ∧
    sumCapsComp (clampIn1 (a1s2KindProgH S b)).finish ≤ 100000 := by
  have hMin : min b.q_total (min S.N_spk_tot S.N_recv) ≤ auTGdhSetupSum S := by
    have := (Nat.min_le_right b.q_total _).trans (Nat.min_le_right S.N_spk_tot S.N_recv); unfold auTGdhSetupSum; omega
  have hNid : S.N_id ≤ auTGdhSetupSum S := by unfold auTGdhSetupSum; omega
  rw [scCompEq, scCompEq]; refine ⟨?_, by auto_static_v2⟩
  dsimp only [clampIn1, a1s2KindProgH, PqCanonClampIn.clampPhase1, PqCanonClampIn.needsClamp, ite_true,
    a1s2KindInit, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sInit2Dsl, mapComp, mapExpr, SignalPqxdh.AtomicLift.mapOpExpr]
  generalize auTGdhSetupSum S = sSum at hMin hNid ⊢
  generalize S.N_id = nId at hNid ⊢; generalize min b.q_total (min S.N_spk_tot S.N_recv) = mCap at hMin ⊢
  auto_static_v2

private abbrev opB (m : Bool) (a b : ℕ) : ℕ := if m then max a b else a + b
private theorem opB_0l (m : Bool) (a : ℕ) : opB m 0 a = a := by cases m <;> simp [opB]
private theorem opB_0r (m : Bool) (a : ℕ) : opB m a 0 = a := by cases m <;> simp [opB]
private theorem opB_le_add (m : Bool) (a b : ℕ) : opB m a b ≤ a + b := by cases m <;> dsimp [opB] <;> omega
private theorem le_opB_l (m : Bool) (a b : ℕ) : a ≤ opB m a b := by cases m <;> dsimp [opB] <;> omega
private theorem le_opB_r (m : Bool) (a b : ℕ) : b ≤ opB m a b := by cases m <;> dsimp [opB] <;> omega
private theorem opB_step (m : Bool) {a₁ a₂ g₁ g₂ d₁ d₂ : ℕ} (h1 : a₁ ≤ g₁ + d₁) (h2 : a₂ ≤ g₂ + d₂) :
    opB m a₁ a₂ ≤ opB m g₁ g₂ + (d₁ + d₂) := by cases m <;> dsimp [opB] <;> omega
private theorem opB_add3 (m : Bool) {a b c d : ℕ} (h : c ≤ d) : opB m b (opB m a c) ≤ a + b + d := by
  cases m <;> dsimp [opB] <;> omega

private structure HM where
  me : ∀ {Γ t}, AuExpr Γ t → ℕ
  mc : ∀ {Γ t}, AuComp Γ t → ℕ
  isMax : Bool
  me_var : ∀ {Γ t} (v : Var Γ t), me (.var v) = 0 := by intros; rfl
  me_unit : ∀ {Γ}, me (Γ := Γ) .unit = 0 := by intros; rfl
  me_fst : ∀ {Γ a b} (e : AuExpr Γ (.prod a b)), me (.fst e) = me e := by intros; rfl
  me_snd : ∀ {Γ a b} (e : AuExpr Γ (.prod a b)), me (.snd e) = me e := by intros; rfl
  me_pair : ∀ {Γ a b} (x : AuExpr Γ a) (y : AuExpr Γ b), me (.pair x y) = opB isMax (me x) (me y) := by intros; rfl
  me_inl : ∀ {Γ a b} (e : AuExpr Γ a), me (.inl e : AuExpr Γ (.sum a b)) = me e := by intros; rfl
  me_op : ∀ {Γ} (o) (e : AuExpr Γ _), me (.op o e) = me e := by intros; rfl
  me_letE : ∀ {Γ a b} (x : AuExpr Γ a) (y : AuExpr (a :: Γ) b), me (.letE x y) = opB isMax (me x) (me y) := by intros; rfl
  me_ren : ∀ {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : AuExpr Γ t), me (exprRename ξ e) = me e
  mc_ret : ∀ {Γ t} (e : AuExpr Γ t), mc (.ret e) = me e := by intros; rfl
  mc_bind : ∀ {Γ a b} (c : AuComp Γ a) (k : AuComp (a :: Γ) b), mc (.bind c k) = opB isMax (mc c) (mc k) := by intros; rfl
  mc_ite : ∀ {Γ t} (g) (c d : AuComp Γ t), mc (.ite g c d) = opB isMax (opB isMax (me g) (mc c)) (mc d) := by intros; rfl
  mc_caseSum : ∀ {Γ a b t} (e : AuExpr Γ (.sum a b)) (c : AuComp (a :: Γ) t) (d : AuComp (b :: Γ) t),
    mc (.caseSum e c d) = opB isMax (opB isMax (me e) (mc c)) (mc d) := by intros; rfl
  mc_ren : ∀ {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : AuComp Γ t), mc (compRename ξ c) = mc c

namespace HM
private theorem me_v0 (M : HM) {a Γ} : M.me (Expr.v0 : AuExpr (a :: Γ) a) = 0 := M.me_var _
private theorem me_v1 (M : HM) {a b Γ} : M.me (Expr.v1 : AuExpr (a :: b :: Γ) b) = 0 := M.me_var _
private theorem me_v2 (M : HM) {a b c Γ} : M.me (Expr.v2 : AuExpr (a :: b :: c :: Γ) c) = 0 := M.me_var _
private theorem me_v3 (M : HM) {a b c d Γ} : M.me (_root_.ReductionDsl.Expr.v3 : AuExpr (a :: b :: c :: d :: Γ) d) = 0 := M.me_var _
private theorem me_lift1 (M : HM) {a b Γ} (f : Expr _ [a] b) (e : AuExpr Γ (embedTy a)) :
    M.me (liftExpr1 f e) = opB M.isMax (M.me e) (M.me (liftExpr1 f (Γ := [embedTy a]) .v0)) := by
  dsimp only [liftExpr1]; simp only [M.me_letE, M.me_ren, M.me_v0, opB_0l]
private theorem me_lift2 (M : HM) {a b c Γ} (f : Expr _ [a, b] c) (e1 : AuExpr Γ (embedTy a)) (e2 : AuExpr Γ (embedTy b)) :
    M.me (liftExpr2 f e1 e2) = opB M.isMax (M.me e2) (opB M.isMax (M.me e1) (M.me (liftExpr2 f (Γ := [embedTy a, embedTy b]) .v0 .v1))) := by
  dsimp only [liftExpr2]; simp only [M.me_letE, M.me_ren, M.me_v0, M.me_v1, opB_0l]
private theorem me_none (M : HM) {Γ} : M.me (aNoneAtomicE (Γ := Γ)) = 0 := by dsimp only [aNoneAtomicE]; rw [M.me_inl, M.me_unit]
private theorem me_sim (M : HM) {Γ} (e : AuExpr Γ _) : M.me (a1sSimAtomicE e) = M.me e := by dsimp only [a1sSimAtomicE]; rw [M.me_snd, M.me_fst, M.me_fst]
private theorem me_sigB (M : HM) {Γ} (e : AuExpr Γ _) : M.me (a1sSigBAtomicE e) = M.me e := by dsimp only [a1sSigBAtomicE]; rw [M.me_snd, M.me_fst]
private theorem me_auxS (M : HM) {Γ} (e : AuExpr Γ _) : M.me (auxSessSliceE e) = M.me e := by
  dsimp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE]
  simp only [M.me_letE, M.me_pair, M.me_fst, M.me_snd, M.me_v0, opB_0r]
private theorem me_auxP (M : HM) {Γ} (a b : AuExpr Γ _) : M.me (auxPutSessSliceE a b) = opB M.isMax (M.me a) (M.me b) := by
  dsimp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE]
  simp only [M.me_letE, M.me_pair, M.me_fst, M.me_snd, M.me_v0, opB_0r]
private theorem mc_liftCs1 (M : HM) {a out} (c : Comp _ _ [a] out) {Δ} (e : AuExpr Δ _) :
    M.mc (liftCs1 c e) = opB M.isMax (M.me e) (M.mc (mapComp tlAuthSigDdh c)) := by
  dsimp only [liftCs1]; rw [M.mc_bind, M.mc_ret]; exact congrArg (opB M.isMax (M.me e)) (M.mc_ren wk1 _)
private theorem dispatch_eq (M : HM) {σ out} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :
    let o := opB M.isMax
    M.mc (dispatchAuthQ (Γ := [σ, AuQ]) (out := out) .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
    o (M.mc a1) (o (M.mc a2) (o (M.mc a3) (o (M.mc a4) (o (M.mc a5) (o (M.mc a6)
      (o (M.mc a7) (o (M.mc a8) (o (M.mc a9) (o (M.mc a10) (o (M.mc a11) (M.mc a12))))))))))) := by
  dsimp only [dispatchAuthQ]; simp only [M.mc_caseSum, M.mc_ren, M.me_v0, M.me_v1, opB_0l]

private theorem ro_le (M : HM) (S : Setup) (b : QueryBudget) :
    M.mc (a1sArm_roQuery (FOf S b)) ≤ M.mc (a1s2KindHandleH S b) ∧
    M.mc (a1sArm_roRootQueryH (FOf S b)) ≤ M.mc (a1s2KindHandleH S b) := by
  dsimp only [a1s2KindHandleH]; rw [M.dispatch_eq]; refine ⟨?_, ?_⟩
  · iterate 8 refine le_trans ?_ (le_opB_r _ _ _)
    exact le_opB_l _ _ _
  · iterate 9 refine le_trans ?_ (le_opB_r _ _ _)
    exact le_opB_l _ _ _

local macro "hm0" : tactic =>
  `(tactic| simp only [mc_bind, mc_ret, mc_ren, me_pair, me_fst, me_snd, me_ren, me_op, me_letE, me_var,
    me_v0, me_v1, me_v2, me_v3, me_unit, me_inl, me_none, me_sim, me_sigB, me_auxS, me_auxP, opB_0l, opB_0r])
local macro "c0 " f:ident : term => `($f 0 (by hm0) (by hm0; exact le_rfl) (by hm0))
local macro "cP " f:ident p:ident q:ident : term => `($f $p (by hm0) (by hm0; exact $q) (by hm0))

private theorem handle_le (M : HM) (S : Setup) (b : QueryBudget)
    (bPa bGu bPut bChk : ℕ) (hFz0 : M.me (a1sIsFrozenE (Γ := [_]) .v0) = 0)
    (hPa0 : M.me (a1sCaseAPa2AtomicE (Γ := [_]) .v0) ≤ bPa)
    (hGu0 : M.me (a1gHaltGuard2E (FOf S b).K_on (Γ := [_, _]) .v0 .v1) ≤ bGu)
    (hPut0 : M.me (a1sPutSimSigBE (Γ := [_, _]) .v0 .v1) ≤ bPut)
    (hChk : M.mc (mapComp tlAuthSigDdh (a1sSendCheckLegCH S (FOf S b))) ≤ bChk) :
    M.mc (a1s2KindHandleH S b) ≤ M.mc (a1g2KindHandleH S b) + 2 * bChk + 16 * bPa + 12 * bGu + 12 * bPut := by
  set F := FOf S b; let st := @opB_step M.isMax
  have hFz {Γ} (e : AuExpr Γ _) : M.me (a1sIsFrozenE e) = M.me e := by rw [a1sIsFrozenE, M.me_lift1, ← a1sIsFrozenE, hFz0, opB_0r]
  have hPa {Γ} (e : AuExpr Γ _) : M.me (a1sCaseAPa2AtomicE e) ≤ M.me e + bPa := by
    rw [a1sCaseAPa2AtomicE, M.me_lift1, ← a1sCaseAPa2AtomicE]; exact (opB_le_add _ _ _).trans (Nat.add_le_add_left hPa0 _)
  have hGu {Γ} (p s : AuExpr Γ _) : M.me (a1gHaltGuard2E F.K_on p s) ≤ M.me p + M.me s + bGu := by
    rw [a1gHaltGuard2E, M.me_lift2, ← a1gHaltGuard2E]; exact opB_add3 M.isMax hGu0
  have hPut {Γ} (s p : AuExpr Γ _) : M.me (a1sPutSimSigBE s p) ≤ M.me s + M.me p + bPut := by
    rw [a1sPutSimSigBE, M.me_lift2, ← a1sPutSimSigBE]; exact opB_add3 M.isMax hPut0
  have hGLe {p} (cG : Arm A1G fgCoreOutTy p) : M.mc cG ≤ M.mc (a1gWrapCoreArm F .v1 cG) := by
    dsimp only [a1gWrapCoreArm]; simp only [M.mc_ite, M.mc_bind, M.mc_ren]
    exact (le_opB_l _ _ _).trans ((le_opB_r _ _ _).trans (le_opB_r _ _ _))
  have hDel {Δ} (stE : AuExpr Δ AuSt) (core : AuComp Δ fgCoreOutTy) (hst : M.me stE = 0) :
      M.mc (a1sDelegateCoreArm F stE core) ≤ M.mc core + (bPa + bGu + bPut) := by
    have h1 := hPa (.fst stE); rw [M.me_fst, hst, Nat.zero_add] at h1
    have h2 := hGu (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE)); rw [M.me_sim, M.me_fst, hst, Nat.add_zero] at h2
    have h3 := hPut (.fst (.fst (.v1 : AuExpr (fgCoreOutTy :: .prod AuSt .unit :: Δ) _))) (.fst (.snd .v0))
    simp only [M.me_fst, M.me_snd, M.me_v0, M.me_v1, Nat.zero_add] at h3
    dsimp only [a1sDelegateCoreArm]; rw [M.mc_ite]; hm0; rw [hst, opB_0r, opB_0l]
    exact (opB_le_add _ _ _).trans ((Nat.add_le_add_left (opB_le_add _ _ _) _).trans (by omega))
  have hArmW {p} (d : ℕ) (cS : Arm AuSt fgCoreOutTy p) (cG : Arm A1G fgCoreOutTy p) (hc : M.mc cS ≤ M.mc cG + d) :
      M.mc (a1sWrapNonSendArm F .v1 cS) ≤ M.mc (a1gWrapCoreArm F .v1 cG) + (d + bPa + bGu + bPut) := by
    have hd := hDel .v1 cS M.me_v1; have hg := hGLe cG
    dsimp only [a1sWrapNonSendArm]; rw [M.mc_ite, hFz]; hm0; omega
  have hC3 {p a u v} (d : ℕ) {e0₁ : AuExpr [p, AuSt, AuQ] a} {e0₂ : AuExpr [p, A1G, AuQ] a}
      {c : Comp _ _ [u] v} {e1₁ e1₂ e2₁ e2₂} (h0 : M.me e0₁ = 0) (h1 : M.me e1₁ ≤ d) (h2 : M.me e2₁ = 0) :
      M.mc (a1sWrapNonSendArm F .v1 (.bind (.ret e0₁) (.bind (liftCs1 c e1₁) (.ret e2₁)))) ≤
      M.mc (a1gWrapCoreArm F .v1 (.bind (.ret e0₂) (.bind (liftCs1 c e1₂) (.ret e2₂)))) + (d + bPa + bGu + bPut) :=
    hArmW d _ _ (by
      simp only [M.mc_bind, M.mc_ret, M.mc_liftCs1, h0, h2, opB_0l, opB_0r]
      exact (opB_le_add _ _ _).trans ((Nat.add_le_add h1 ((le_opB_r _ _ _).trans ((le_opB_l _ _ _).trans (le_opB_r _ _ _)))).trans (Nat.add_comm _ _).le))
  have hPa1 {p} : M.me (a1sCaseAPa2AtomicE (Γ := [p, AuSt, AuQ]) (.fst .v1)) ≤ bPa := by
    simpa only [M.me_fst, M.me_v1, Nat.zero_add] using hPa (.fst (.v1 : AuExpr [p, AuSt, AuQ] _))
  let d0 := 0 + bPa + bGu + bPut; let d1 := bPa + bPa + bGu + bPut; let d5 := bChk + 2 * bPa + bGu + bPut
  have h5 (opk : Bool) : M.mc (a1sArm_sendH S F opk) ≤ M.mc (a1gArm_sendH S F opk) + d5 := by
    let Δs := [.unit, SumRS, authSendQAtomicTy, AuSt, AuQ]; dsimp only [a1sArm_sendH, a1gArm_sendH]
    have hd := hDel (Δ := Δs) .v3 (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2) M.me_v3
    have hg := hGLe (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0)
    have hp := hPa (Γ := Δs) (.fst .v3); simp only [M.me_fst, M.me_v3, Nat.zero_add] at hp
    dsimp only [fgCoreArm_sendH, liftGdh1] at hd hg ⊢
    simp only [M.mc_ite, M.mc_bind, M.mc_caseSum, M.mc_liftCs1, hFz, M.mc_ret, M.me_pair, M.me_fst, M.me_snd,
      M.me_ren, M.me_v0, M.me_v1, M.me_v2, M.me_v3, M.me_sim, M.me_sigB, M.me_auxS, M.me_auxP, M.me_none, opB_0l, opB_0r] at hd hg ⊢
    have := (opB_le_add M.isMax _ _).trans (Nat.add_le_add hp hg); exact (opB_le_add M.isMax _ _).trans (by dsimp only [d5]; omega)
  have h9 : M.mc (a1sArm_roQuery F) ≤ M.mc (a1gArm_roQuery F) + d0 :=
    hArmW 0 _ _ (by obtain ⟨_, hro⟩ := fgCoreArm_roQuery_eq_ren F; rw [hro, hro]; hm0; exact le_rfl)
  have h10 : M.mc (a1sArm_roRootQueryH F) ≤ M.mc (a1gArm_roRootQueryH F) + d0 :=
    hArmW 0 _ _ (by obtain ⟨_, hro⟩ := fgCoreArm_roRootQueryH_eq_ren F; rw [hro, hro]; hm0; exact le_rfl)
  have h11 : M.mc (a1sArm_revealDh F) ≤ M.mc (a1gArm_revealDh F) + d0 :=
    hArmW 0 _ _ (by dsimp only [fgCoreArm_revealDh]; hm0; exact le_rfl)
  have hAll : M.mc (a1s2KindHandleH S b) ≤ M.mc (a1g2KindHandleH S b) +
      (d1 + (d0 + (d1 + (d0 + (d5 + (d5 + (d0 + (d0 + (d0 + (d0 + (d0 + d0))))))))))) := by
    dsimp only [a1s2KindHandleH, a1g2KindHandleH]; rw [M.dispatch_eq, M.dispatch_eq]
    exact st (cP hC3 bPa hPa1) (st (c0 hC3) (st (cP hC3 bPa hPa1) (st (c0 hC3)
      (st (h5 true) (st (h5 false) (st (c0 hC3) (st (c0 hC3) (st h9 (st h10 (st h11 (c0 hC3)))))))))))
  exact hAll.trans (by dsimp only [d0, d1, d5]; omega)
end HM

private def scM : HM where
  me := sumCapsExpr; mc := sumCapsComp; isMax := false; me_ren := scExprRen; mc_ren := scCompRen
private def cdM : HM where
  me := exprDelta; mc := compDelta; isMax := false; me_ren := edRen; mc_ren := AuthGdhN0Bound.compDelta_compRename
private def badLN (b : Bool) : ℕ := if b then 0 else 1
private theorem badLN_and (a b : Bool) : badLN (a && b) = max (badLN a) (badLN b) := by cases a <;> cases b <;> rfl
private def lnM : HM where
  me e := badLN (exprLNOk e); mc c := badLN (compLNOk c); isMax := true
  me_pair _ _ := badLN_and _ _; me_letE _ _ := badLN_and _ _; me_ren _ _ := by simp only [AuthSigValLev.exprLNOk_rename]
  mc_bind _ _ := badLN_and _ _; mc_ite _ _ _ := by simp only [compLNOk, opB, ↓reduceIte, badLN_and]
  mc_caseSum _ _ _ := by simp only [compLNOk, opB, ↓reduceIte, badLN_and]
  mc_ren _ _ := by simp only [AuthSigValLev.compLNOk_rename]

private theorem lnH (S : Setup) (b : QueryBudget) : compLNOk (a1s2KindHandleH S b) = true := by
  have hM := lnM.handle_le S b 0 0 0 0 (by kernel_rfl) (le_of_eq (by kernel_rfl))
    (le_of_eq (by kernel_rfl)) (le_of_eq (by kernel_rfl))
    (by dsimp only [lnM]; rw [show compLNOk (mapComp tlAuthSigDdh (a1sSendCheckLegCH S (FOf S b))) = true by kernel_rfl]; rfl)
  have hGdh : compLNOk (a1g2KindHandleH S b) = true := AuthGdhDynXArms.auGdh_compLNOk_handle S b
  dsimp only [lnM] at hM; rw [hGdh] at hM
  cases h : compLNOk (a1s2KindHandleH S b) <;> simp [badLN, h] at hM ⊢

/-- **`AutoAbsIntV2` (`auto_static_v2`) + `HM`**: bounds `sumCapsComp (a1s2KindHandleH S b)`. -/
private theorem scH (S : Setup) (b : QueryBudget) :
    sumCapsComp (a1s2KindHandleH S b) ≤ 130000 * (b.q_total + 1) + 26000000 := by
  have hKon : (FOf S b).K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hMinDh : min (FOf S b).K_on S.N_dh ≤ b.q_total := (Nat.min_le_left _ _).trans hKon
  have hChk : sumCapsComp (mapComp tlAuthSigDdh (a1sSendCheckLegCH S (FOf S b))) ≤ 50 * b.q_total + 100000 :=
    (scCompEq _).trans_le (by
      dsimp only [a1sSendCheckLegCH, extractHC, honestPeerHC, findHonestHC, letV, bindV, caseOptV, findMV,
        Comp.letC, Comp.iteC, Comp.caseOptC, Comp.findBoundedM, Comp.queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, mapComp, mapExpr, SignalPqxdh.AtomicLift.mapOpExpr]
      generalize (FOf S b).K_on = kOn at hKon hMinDh ⊢; generalize min kOn S.N_dh = mDh at hMinDh ⊢; auto_static_v2)
  have hGdh : sumCapsComp (a1g2KindHandleH S b) ≤ _ := AuthGdhN0Bound.n0_handle_le S b
  have hM := scM.handle_le S b 50 (5 * (FOf S b).K_on + 50) 50 (50 * b.q_total + 100000)
    (by kernel_rfl) (by kLe)
    (by generalize (FOf S b).K_on = kOn; dsimp only [scM, a1gHaltGuard2E, liftExpr2, sumCapsExpr]
        rw [scExprRen, scExprRen]; simp only [scExprEq]
        dsimp only [astExprM, sumCapsSpec, Expr.v0, Expr.v1]
        exact (Nat.add_le_add_left (Nat.add_le_add_left (by auto_static_v2 : _ ≤ 5 * kOn + 50) _) _).trans (by omega))
    (by kLe) hChk
  dsimp only [scM] at hM; generalize sumCapsComp (a1g2KindHandleH S b) = g at hGdh hM
  exact hM.trans (by omega)

private theorem cdH (S : Setup) (b : QueryBudget) (hq : b.q_total ≤ 2 ^ 192) :
    compDelta (a1s2KindHandleH S b) ≤ 200000 := by
  have hGdh : compDelta (a1g2KindHandleH S b) ≤ 40000 := by
    let kc := _root_.SignalPqxdh.Security.authKindCounts b
    have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    have hlog := Nat.log_lt_of_lt_pow (Nat.add_pos_right _ Nat.one_pos).ne' (by change kc 1 + 2 * kc 0 + 1 < 2 ^ 194; dsimp only [kc, _root_.SignalPqxdh.Security.authKindCounts]; omega)
    dsimp only [kc] at hlog; change AuthGdhDynXArms.auTGdhD S b ≤ 40000; rw [AuthGdhFitsSide.auTGdhD_eq S b]; omega
  have hM := cdM.handle_le S b 5 5 5 100 rfl (by kLe) (by kLe) (by kLe) (by kLe)
  dsimp only [cdM] at hM; exact hM.trans (by omega)

/-! ## §3. Unified Polymorphic 12-Arm `a1g → a1s` Transfer (`CpgOps`) & `cap`/`short`/`ro` Certs -/

private theorem ev_lift1 {a b Γ} (f : Expr _ [a] b) (sh : EnvLevShp Γ) (e) {eS}
    (he : evalExprLev sh e = some eS) : evalExprLev sh (liftExpr1 f e) = evalExprLev (.cons eS .nil) (mapExpr f) := by
  dsimp only [liftExpr1, evalExprLev]; rw [he]; dsimp only
  exact evalExprLev_rename _ wk1 (.cons eS .nil) (.cons eS sh) (fun | .zero => rfl | .succ v => nomatch v)

private theorem ev_lift2 {a b c Γ} (f : Expr _ [a, b] c) (sh : EnvLevShp Γ) (e1 e2) {s1 s2}
    (h1 : evalExprLev sh e1 = some s1) (h2 : evalExprLev sh e2 = some s2) :
    evalExprLev sh (liftExpr2 f e1 e2) = evalExprLev (.cons s1 (.cons s2 .nil)) (mapExpr f) := by
  dsimp only [liftExpr2, evalExprLev]; rw [h2]; dsimp only
  rw [evalExprLev_rename e1 Var.succ sh (.cons s2 sh) (fun _ => rfl), h1]; dsimp only
  exact evalExprLev_rename _ wk2 (.cons s1 (.cons s2 .nil)) (.cons s1 (.cons s2 sh))
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v)

private theorem ev_a1sPutSimSigBE {Γ} (sh : EnvLevShp Γ) (sE pE) {sS pS}
    (hs : evalExprLev sh sE = some sS) (hp : evalExprLev sh pE = some pS) :
    evalExprLev sh (a1sPutSimSigBE sE pE) = some (((sS.1.1.1, pS.1), pS.2), sS.2) :=
  ev_lift2 (b := .prod fgSimTy .nat) _ sh sE pE hs hp
private theorem ev_a1sCaseAPa2 {Γ} (sh : EnvLevShp Γ) (sE) {stG : TyLev A1G}
    (hs : evalExprLev sh sE = some (mkSigStShp stG).1) :
    evalExprLev sh (a1sCaseAPa2AtomicE sE) = some auSigPaShp := ev_lift1 _ sh sE hs
private theorem ev_a1sIsFrozen {Γ} (sh : EnvLevShp Γ) (sE) {sS} (hs : evalExprLev sh sE = some sS) :
    evalExprLev sh (a1sIsFrozenE sE) = some () := ev_lift1 _ sh sE hs
theorem ev_a1gHaltGuard (K : ℕ) {Γ} (sh : EnvLevShp Γ) (paE simE) {paS simS}
    (hpa : evalExprLev sh paE = some paS) (hsim : evalExprLev sh simE = some simS) :
    evalExprLev sh (a1gHaltGuard2E K paE simE) = some () := ev_lift2 _ sh paE simE hpa hsim

structure EvLevOps where
  ev : ∀ {Γ t}, EnvLevShp Γ → AuComp Γ t → Option (TyLev t)
  hRet : ∀ {Γ t} (sh : EnvLevShp Γ) (e : AuExpr Γ t), ev sh (.ret e) = evalExprLev sh e
  hBind : ∀ {Γ a b} (sh : EnvLevShp Γ) (c : AuComp Γ a) (k : AuComp (a :: Γ) b),
    ev sh (.bind c k) = (ev sh c).bind (fun sc => ev (.cons sc sh) k)
  hRen : ∀ {Γ Δ t} (c : AuComp Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ),
    (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) → ev shΔ (compRename ξ c) = ev shΓ c

abbrev CoreOK (E : EvLevOps) (le : ∀ t, TyLev t → TyLev t → Bool) {p} (pS : TyLev p) (stG : TyLev A1G)
    (qS : TyLev AuQ) (rS : TyLev AuR) (core : Arm A1G fgCoreOutTy p) : Prop :=
  ∃ sc, E.ev (.cons pS (.cons stG (.cons qS .nil))) core = some sc ∧
    le _ sc.1 rS = true ∧ le _ sc.2.1.1 stG.1.1.2 = true ∧ le _ sc.2.1.2 stG.1.2 = true ∧ le _ sc.2.2 stG.2 = true

structure CpgOps extends EvLevOps where
  Cpg : ∀ {Γ t}, EnvLevShp Γ → AuComp Γ t → TyLev t → Prop
  A1gOK : ∀ {p}, TyLev p → TyLev A1G → TyLev AuQ → TyLev AuR → Arm A1G (.prod AuR A1G) p → Prop
  Cap : ∀ {t}, TyLev t → Prop
  le : ∀ t, TyLev t → TyLev t → Bool
  le_prod : ∀ {t u} {a b : TyLev (.prod t u)}, le (.prod t u) a b = (le t a.1 b.1 && le u a.2 b.2)
  hWrap : ∀ {F p pS stG qS rS core}, A1gOK (p := p) pS stG qS rS (a1gWrapCoreArm F .v1 core) → CoreOK toEvLevOps le pS stG qS rS core
  hRetC : ∀ {Γ t} {sh : EnvLevShp Γ} {e s} {post : TyLev t}, evalExprLev sh e = some s → le t s post = true → Cpg sh (.ret e) post
  hBindRetC : ∀ {Γ a b} {sh : EnvLevShp Γ} {c : AuComp Γ a} {e sc sr} {post : TyLev b}, ev sh c = some sc → evalExprLev (.cons sc sh) e = some sr → le b sr post = true → Cpg sh (.bind c (.ret e)) post
  hIte : ∀ {Γ t} {sh : EnvLevShp Γ} {g c d} {post : TyLev t}, evalExprLev sh g = some () → Cpg sh c post → Cpg sh d post → Cpg sh (.ite g c d) post
  hLet : ∀ {Γ a b} {sh : EnvLevShp Γ} {e : AuExpr Γ a} {k sa} {post : TyLev b}, evalExprLev sh e = some sa → Cpg (.cons sa sh) k post → Cpg sh (.bind (.ret e) k) post
  hBindSum : ∀ {Γ a b c} {sh : EnvLevShp Γ} {m : AuComp Γ (.sum a b)} {sa sb} {post : TyLev c} {l r}, Cap (t := .sum a b) (sa, sb) → Cpg sh m (sa, sb) →
    Cpg (.cons sa (.cons (sa, sb) sh)) l post → Cpg (.cons sb (.cons (sa, sb) sh)) r post → Cpg sh (.bind m (.caseSum .v0 l r)) post
  hDisp : ∀ {out stS qS post a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12},
    let G {p} (pS : TyLev p) (a : Arm AuSt out p) := Cpg (.cons pS (qTl stS qS)) a post
    G qS.1 a1 → G qS.2.1 a2 → G qS.2.2.1 a3 → G qS.2.2.2.1 a4 →
    G (q5O qS).1 a5 → G (q5O qS).2.1 a6 → G (q5O qS).2.2.1 a7 → G (q5O qS).2.2.2.1 a8 →
    G (q9O qS).1 a9 → G (q9O qS).2.1 a10 → G (q9O qS).2.2.1 a11 → G (q9O qS).2.2.2 a12 →
    Cpg (qTl stS qS) (dispatchAuthQ (out := out) .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post

private abbrev EvArm (E : EvLevOps) {p} (pS : TyLev p) (stG : TyLev A1G) (qS : TyLev AuQ) (cS : Arm AuSt fgCoreOutTy p) (cG : Arm A1G fgCoreOutTy p) : Prop :=
  E.ev (.cons pS (.cons (mkSigStShp stG) (.cons qS .nil))) cS = E.ev (.cons pS (.cons stG (.cons qS .nil))) cG
private abbrev sPa1 {p} := a1sCaseAPa2AtomicE (Γ := [p, AuSt, AuQ]) (.fst .v1)
private abbrev sSim1 {p} := a1sSimAtomicE (Γ := [p, AuSt, AuQ]) (.fst .v1)
private abbrev sSig1 {p} := a1sSigBAtomicE (Γ := [p, AuSt, AuQ]) (.fst .v1)
private abbrev gPa1 {p} := Expr.fst (Expr.fst (Expr.fst (Expr.v1 : AuExpr [p, A1G, AuQ] A1G)))
private abbrev gSim1 {p} := Expr.snd (Expr.fst (Expr.fst (Expr.v1 : AuExpr [p, A1G, AuQ] A1G)))
private abbrev gSig1 {p} := Expr.snd (Expr.fst (Expr.v1 : AuExpr [p, A1G, AuQ] A1G))
private abbrev EvF (E : EvLevOps) {p} (pS : TyLev p) (stG : TyLev A1G) (qS : TyLev AuQ)
    (f : ∀ {Γ}, AuExpr Γ (embedTy fgSimTy) → AuExpr Γ .nat → AuExpr Γ fgAuthShadowAuxTy → AuExpr Γ p → AuComp Γ fgCoreOutTy) : Prop :=
  EvArm E pS stG qS (f sSim1 sSig1 (.snd .v1) .v0) (f gSim1 gSig1 (.snd .v1) .v0)
private abbrev EvFP (E : EvLevOps) {p} (pS : TyLev p) (stG : TyLev A1G) (qS : TyLev AuQ)
    (f : ∀ {Γ}, AuExpr Γ (embedTy a1gParams2Ty) → AuExpr Γ (embedTy fgSimTy) → AuExpr Γ .nat → AuExpr Γ fgAuthShadowAuxTy → AuExpr Γ p → AuComp Γ fgCoreOutTy) : Prop :=
  EvArm E pS stG qS (f sPa1 sSim1 sSig1 (.snd .v1) .v0) (f gPa1 gSim1 gSig1 (.snd .v1) .v0)

private theorem ev_core_arms12 (E : EvLevOps) (S : Setup) (F : AuthKindFuels) (stG : TyLev A1G) (qS : TyLev AuQ)
    (chkS : TyLev SumRS) (hPa : stG.1.1.1 = auSigPaShp) (hSb : stG.1.2 = false) :
    EvFP E qS.1 stG qS (fgCoreArm_initPrin F) ∧ EvF E qS.2.1 stG qS (fgCoreArm_corrupt F) ∧
    EvFP E qS.2.2.1 stG qS (fgCoreArm_genSPKH F) ∧ EvF E qS.2.2.2.1 stG qS (fgCoreArm_genOPK F) ∧
    (∀ opk pS, E.ev (EnvLevShp.cons (t := .unit) () (.cons chkS (.cons pS (qTl (mkSigStShp stG) qS))))
        (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2) =
      E.ev (.cons pS (.cons stG (.cons qS .nil))) (fgCoreArm_sendH S F opk gPa1 gSim1 gSig1 (.snd .v1) .v0)) ∧
    (∀ opk pS, EvF E pS stG qS (fgCoreArm_recv S F opk)) ∧ EvF E (q9O qS).1 stG qS (fgCoreArm_roQuery F) ∧
    EvF E (q9O qS).2.1 stG qS (fgCoreArm_roRootQueryH F) ∧
    EvArm E (q9O qS).2.2.1 stG qS (fgCoreArm_revealDh sSim1 sSig1 (.snd .v1)) (fgCoreArm_revealDh gSim1 gSig1 (.snd .v1)) ∧
    EvF E (q9O qS).2.2.2 stG qS fgCoreArm_registerKey := by
  have hBRen {Γ₁ Γ₂ a b} {sh₁ sh₂ e₁ e₂} (body : AuComp [a] b) (he : evalExprLev (Γ := Γ₁) sh₁ e₁ = evalExprLev (Γ := Γ₂) sh₂ e₂) :
      E.ev sh₁ (.bind (.ret e₁) (compRename wk1 body)) = E.ev sh₂ (.bind (.ret e₂) (compRename wk1 body)) := by
    rw [E.hBind, E.hBind, E.hRet, E.hRet, he]; cases evalExprLev sh₂ e₂ with
    | none => rfl | some s0 =>
        have hr {Δ} (sh : EnvLevShp Δ) := E.hRen body wk1 (.cons s0 .nil) (.cons s0 sh) (fun | .zero => rfl | .succ v => nomatch v)
        exact (hr sh₁).trans (hr sh₂).symm
  have hC3 {Γ₁ Γ₂ a u v b} {sh₁ sh₂ e0₁ e0₂} {c : Comp _ _ [u] v} {e1₁ e1₂ e2₁ e2₂}
      (h0 : evalExprLev (Γ := Γ₁) (t := a) sh₁ e0₁ = evalExprLev (Γ := Γ₂) sh₂ e0₂)
      (h1 : ∀ s0, evalExprLev (.cons s0 sh₁) e1₁ = evalExprLev (.cons s0 sh₂) e1₂)
      (h2 : ∀ s0 s1, evalExprLev (.cons s1 (.cons s0 sh₁)) e2₁ = evalExprLev (.cons s1 (.cons s0 sh₂)) e2₂) :
      E.ev sh₁ (.bind (.ret e0₁) (.bind (liftCs1 c e1₁) (.ret (t := b) e2₁))) = E.ev sh₂ (.bind (.ret e0₂) (.bind (liftCs1 c e1₂) (.ret e2₂))) := by
    rw [E.hBind, E.hBind, E.hRet, E.hRet, h0]; cases evalExprLev sh₂ e0₂ with
    | none => rfl | some s0 =>
        rw [Option.bind_some, Option.bind_some, E.hBind, E.hBind]; dsimp only [liftCs1]
        rw [hBRen (mapComp tlAuthSigDdh c) (h1 s0)]
        cases E.ev (.cons s0 sh₂) (.bind (.ret e1₂) (compRename wk1 (mapComp tlAuthSigDdh c))) with
        | none => rfl | some s1 => rw [Option.bind_some, Option.bind_some, E.hRet, E.hRet, h2 s0 s1]
  have hPaEq {Γ₁ Γ₂ a} {sh₁ sh₂} (s0 : TyLev a) (stE : AuExpr Γ₁ AuSt) (stGE : AuExpr Γ₂ A1G)
      (h1 : evalExprLev sh₁ (.fst stE) = some (mkSigStShp stG).1) (h2 : evalExprLev sh₂ (.fst (.fst (.fst stGE))) = some stG.1.1.1) :
      evalExprLev (.cons s0 sh₁) (exprRename Var.succ (a1sCaseAPa2AtomicE (.fst stE))) =
      evalExprLev (.cons s0 sh₂) (exprRename Var.succ (.fst (.fst (.fst stGE)))) := by
    rw [evalExprLev_rename _ Var.succ sh₁ _ (fun _ => rfl), evalExprLev_rename _ Var.succ sh₂ _ (fun _ => rfl), ev_a1sCaseAPa2 sh₁ (.fst stE) h1, h2, hPa]
  have hPair {Γ₁ Γ₂ a b} {sh₁ sh₂ x₁ x₂ y₁ y₂}
      (hx : evalExprLev (Γ := Γ₁) (t := a) sh₁ x₁ = evalExprLev (Γ := Γ₂) sh₂ x₂)
      (hy : evalExprLev (Γ := Γ₁) (t := b) sh₁ y₁ = evalExprLev (Γ := Γ₂) sh₂ y₂) :
      evalExprLev sh₁ (.pair x₁ y₁) = evalExprLev sh₂ (.pair x₂ y₂) := by dsimp only [evalExprLev]; rw [hx, hy]
  have hSb0 : some (false, stG.2) = some (stG.1.2, stG.2) := by rw [hSb]
  have hSb1 : some false = some stG.1.2 := by rw [hSb]
  refine ⟨hC3 hSb0 (fun s0 => hPair (hPaEq s0 .v1 .v1 rfl rfl) rfl) (fun _ _ => rfl),
    hC3 hSb0 (fun _ => rfl) (fun _ _ => rfl),
    hC3 rfl (fun s0 => hPair (hPaEq s0 .v1 .v1 rfl rfl) (hPair rfl (hPair hSb1 rfl))) (fun _ _ => rfl),
    hC3 hSb0 (fun _ => rfl) (fun _ _ => rfl),
    fun _ _ => hC3 hSb0 (fun s0 => hPair (hPaEq s0 .v3 .v1 rfl rfl) rfl) (fun _ _ => rfl),
    fun _ _ => hC3 hSb0 (fun _ => rfl) (fun _ _ => rfl), ?_, ?_, ?_, hC3 hSb0 (fun _ => rfl) (fun _ _ => rfl)⟩
  · obtain ⟨b, h⟩ := fgCoreArm_roQuery_eq_ren F; dsimp only [EvF, EvArm]; rw [h, h]; exact hBRen b (hPair rfl (hPair hSb1 (hPair rfl rfl)))
  · obtain ⟨b, h⟩ := fgCoreArm_roRootQueryH_eq_ren F; dsimp only [EvF, EvArm]; rw [h, h]; exact hBRen b (hPair rfl (hPair hSb1 (hPair rfl rfl)))
  · dsimp only [EvArm, fgCoreArm_revealDh]; rw [E.hRet, E.hRet]; change some (_, ((stG.1.1.2, false), stG.2)) = some (_, ((stG.1.1.2, stG.1.2), stG.2)); rw [hSb]

attribute [local irreducible] fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genSPKH fgCoreArm_genOPK
  fgCoreArm_sendH fgCoreArm_recv fgCoreArm_roQuery fgCoreArm_roRootQueryH fgCoreArm_revealDh fgCoreArm_registerKey

private theorem cpg_a1sDel (C : CpgOps) {F Γ} {sh : EnvLevShp Γ} (stE : AuExpr Γ AuSt) (core : AuComp Γ fgCoreOutTy)
    {rS : TyLev AuR} {stG : TyLev A1G} {sc : TyLev fgCoreOutTy} (hSb : stG.1.2 = false)
    (hst : evalExprLev sh stE = some (mkSigStShp stG)) (hNone : C.le AuR (tyLevConst (BLen.const 0) _) rS = true)
    (hRefl : C.le AuSt (mkSigStShp stG) (mkSigStShp stG) = true) (hCore : C.ev sh core = some sc)
    (hR : C.le _ sc.1 rS = true) (hSim : C.le _ sc.2.1.1 stG.1.1.2 = true) (hSigB : C.le _ sc.2.1.2 stG.1.2 = true) (hAux : C.le _ sc.2.2 stG.2 = true) :
    C.Cpg sh (a1sDelegateCoreArm F stE core) (rS, mkSigStShp stG) := by
  let sh1 : EnvLevShp (.prod AuSt .unit :: Γ) := .cons (mkSigStShp stG, ()) sh
  have sp {t u} {a b : TyLev (.prod t u)} (h : C.le (.prod t u) a b = true) := andIff.mp (C.le_prod ▸ h)
  have mk {t u} {a b : TyLev (.prod t u)} (h1 : C.le t a.1 b.1 = true) (h2 : C.le u a.2 b.2 = true) : C.le (.prod t u) a b = true := C.le_prod.trans (andIff.mpr ⟨h1, h2⟩)
  exact C.hIte (ev_a1gHaltGuard F.K_on sh _ _ (ev_a1sCaseAPa2 sh (.fst stE) (by dsimp only [evalExprLev]; rw [hst])) (by dsimp only [a1sSimAtomicE, evalExprLev]; rw [hst]))
    (C.hRetC (by dsimp only [evalExprLev, aNoneAtomicE]; rw [hst]) (mk hNone hRefl))
    (C.hLet (by dsimp only [evalExprLev]; rw [hst]) (C.hBindRetC (C.hRen core Var.succ sh sh1 (fun _ => rfl) ▸ hCore)
      (by dsimp only [evalExprLev]; rw [ev_a1sPutSimSigBE (.cons sc sh1) (.fst (.fst .v1)) (.fst (.snd .v0)) rfl rfl]; rfl)
      (mk hR (mk (mk (mk (mk (sp (sp (sp (sp hRefl).1).1).1).1 hSim) (by rwa [hSb] at hSigB)) (sp (sp hRefl).1).2) hAux))))

private theorem cpg_a1sWrap (C : CpgOps) {F p} {pS : TyLev p} {rS : TyLev AuR} {stG : TyLev A1G} {qS : TyLev AuQ}
    {cS : Arm AuSt fgCoreOutTy p} {cG : Arm A1G fgCoreOutTy p} (hSb : stG.1.2 = false)
    (hNone : C.le AuR (tyLevConst (BLen.const 0) _) rS = true) (hRefl : C.le AuSt (mkSigStShp stG) (mkSigStShp stG) = true)
    (hEq : EvArm C.toEvLevOps pS stG qS cS cG) (hG : C.A1gOK pS stG qS rS (a1gWrapCoreArm F .v1 cG)) :
    C.Cpg (.cons pS (qTl (mkSigStShp stG) qS)) (a1sWrapNonSendArm F .v1 cS) (rS, mkSigStShp stG) := by
  obtain ⟨_, hsc, hR, hSim, hSigB, hAux⟩ := C.hWrap hG
  exact C.hIte (ev_a1sIsFrozen _ (.fst .v1) rfl) (C.hRetC rfl (C.le_prod.trans (andIff.mpr ⟨hNone, hRefl⟩)))
    (cpg_a1sDel C .v1 cS hSb rfl hNone hRefl (hEq.trans hsc) hR hSim hSigB hAux)

theorem auSig_cpg_of_a1g (C : CpgOps) (S : Setup) (b : QueryBudget) {stG : TyLev A1G} {qS : TyLev AuQ} {rS : TyLev AuR} :
    let F := FOf S b; let stS := mkSigStShp stG; let A {p} (pS : TyLev p) := C.A1gOK pS stG qS rS
    stG.1.1.1 = auSigPaShp → stG.1.2 = false → (q5O qS).2.1 = (q5O qS).1 →
    C.le AuR (tyLevConst (BLen.const 0) _) rS = true → C.le AuSt stS stS = true → C.le AuR rS rS = true →
    C.Cap (t := SumRS) ((rS, stS.1), ()) →
    C.Cpg (.cons (q5O qS).1 (qTl stS qS)) (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0)) ((rS, stS.1), ()) →
    A qS.1 (a1gArm_initPrin F) → A qS.2.1 (a1gArm_corrupt F) → A qS.2.2.1 (a1gArm_genSPKH F) → A qS.2.2.2.1 (a1gArm_genOPK F) →
    A (q5O qS).1 (a1gArm_sendH S F true) → A (q5O qS).2.1 (a1gArm_sendH S F false) →
    A (q5O qS).2.2.1 (a1gArm_recv S F true) → A (q5O qS).2.2.2.1 (a1gArm_recv S F false) →
    A (q9O qS).1 (a1gArm_roQuery F) → A (q9O qS).2.1 (a1gArm_roRootQueryH F) →
    A (q9O qS).2.2.1 (a1gArm_revealDh F) → A (q9O qS).2.2.2 (a1gArm_registerKey F) →
    C.Cpg (qTl stS qS) (a1s2KindHandleH S b) (rS, stS) := by
  intro F stS A hPa hSb hSendEq hNone hRefl hRRefl hChkCap hChk g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  obtain ⟨e1, e2, e3, e4, e5, e7, e9, e10, e11, e12⟩ := ev_core_arms12 C.toEvLevOps S F stG qS ((rS, stS.1), ()) hPa hSb
  have mkW {p pS cS cG} hE hG := cpg_a1sWrap C (F := F) (p := p) (pS := pS) (qS := qS) (cS := cS) (cG := cG) hSb hNone hRefl hE hG
  have mkS (opk : Bool) {pS : TyLev authSendQAtomicTy} (hpS : pS = (q5O qS).1)
      (hG : A pS (a1gArm_sendH S F opk)) : C.Cpg (.cons pS (qTl stS qS)) (a1sArm_sendH S F opk) (rS, stS) := by
    subst hpS; obtain ⟨_, hsc, hR, hSim, hSigB, hAux⟩ := C.hWrap hG
    exact C.hIte (ev_a1sIsFrozen _ (.fst .v1) rfl) (C.hRetC rfl (C.le_prod.trans (andIff.mpr ⟨hNone, hRefl⟩)))
      (C.hBindSum hChkCap hChk (C.hRetC rfl (by simp only [C.le_prod, Bool.and_eq_true] at hRefl ⊢; exact ⟨hRRefl, hRefl⟩))
        (cpg_a1sDel C .v3 _ hSb rfl hNone hRefl ((e5 opk _).trans hsc) hR hSim hSigB hAux))
  exact C.hDisp (mkW e1 g1) (mkW e2 g2) (mkW e3 g3) (mkW e4 g4) (mkS true rfl g5) (mkS false hSendEq g6)
    (mkW (e7 true _) g7) (mkW (e7 false _) g8) (mkW e9 g9) (mkW e10 g10) (mkW e11 g11) (mkW e12 g12)

private abbrev evStd (sp : ℕ) (tg : Bool) : EvLevOps where
  ev := evalCompLev sp tg; hRet _ _ := rfl
  hBind sh c k := by dsimp only [evalCompLev]; cases evalCompLev sp tg sh c <;> rfl
  hRen c ξ shΓ shΔ h := evalCompLev_rename sp tg c ξ shΓ shΔ h

private theorem core_of_a1gWrap {sp tg F p} {pS : TyLev p} {rS : TyLev AuR} {stG : TyLev A1G}
    {qS : TyLev AuQ} {core : Arm A1G fgCoreOutTy p}
    (h : checkCompPost sp tg (.cons pS (.cons stG (.cons qS .nil))) (a1gWrapCoreArm F .v1 core) (rS, stG) = true) :
    CoreOK (evStd sp tg) (fun t a b => tyLevLeB t (tyLevNormL4 t a) b) pS stG qS rS core := by
  let shG := EnvLevShp.cons pS (.cons stG (.cons qS .nil))
  change checkCompPostAux sp tg (a1gWrapCoreArm F .v1 core) shG (rS, stG) = true at h
  dsimp only [a1gWrapCoreArm, checkCompPostAux] at h; rw [ev_a1gHaltGuard F.K_on shG gPa1 gSim1 rfl rfl] at h
  have h2 := (andIff.mp h).2; dsimp only [evalCompLev, evalExprLev, Expr.v0, Expr.v1, EnvLevShp.get] at h2
  rw [evalCompLev_rename _ _ core Var.succ shG _ (fun _ => rfl)] at h2
  cases he : evalCompLev sp tg shG core with
  | none => rw [he] at h2; cases h2
  | some sc =>
      rw [he] at h2; dsimp only [evalExprLev, Expr.v0, Expr.v1, EnvLevShp.get] at h2
      obtain ⟨hR, hSt⟩ := andIff.mp h2; obtain ⟨hSt1, hAux⟩ := andIff.mp hSt
      obtain ⟨hSt11, hSigB⟩ := andIff.mp hSt1; exact ⟨sc, he, hR, (andIff.mp hSt11).2, hSigB, hAux⟩

private abbrev cpgStd (sp : ℕ) (tg : Bool) : CpgOps where
  toEvLevOps := evStd sp tg; Cpg := CheckPostGen sp tg
  A1gOK pS stG qS rS arm := checkCompPost sp tg (.cons pS (.cons stG (.cons qS .nil))) arm (rS, stG) = true
  Cap {t} s := tyLevCapOk t s = true; le t a b := tyLevLeB t (tyLevNormL4 t a) b; le_prod := rfl
  hWrap := core_of_a1gWrap
  hRetC he hle := .leaf (by dsimp only [checkCompPost, checkCompPostAux]; rw [he]; exact hle)
  hBindRetC hc he hle := .leaf (by dsimp only [evStd] at hc; dsimp only [checkCompPost, checkCompPostAux, evalCompLev]; rw [hc]; dsimp only; rw [he]; exact hle)
  hIte := .ite; hLet := .letExpr; hBindSum hCap hm hl hr := .bind hCap hm (.caseSum rfl hl hr)
  hDisp := AuthSigValLev.checkPostGen_dispatchAuthQ

private theorem stT_refl : (cpgStd 932068 false).le AuSt stT stT = true := by kernel_rfl

private theorem hCerts (S : Setup) (b : QueryBudget) :
    CheckPostGen 932068 false (qTl stT qA) (a1s2KindHandleH S b) (rCap, stT) ∧
    CheckPostGen 29300 true (qTl stShort qA) (a1s2KindHandleH S b) (auSigRespShp, stShort) ∧
    CheckPostGen 932068 false (.cons (q9O qA).1 (qTl stT qA)) (a1sArm_roQuery (FOf S b)) (rRo, stT) ∧
    CheckPostGen 932068 false (.cons (q9O qA).2.1 (qTl stT qA)) (a1sArm_roRootQueryH (FOf S b)) (rRo, stT) := by
  let C := cpgStd 932068 false
  have hE := ev_core_arms12 C.toEvLevOps S (FOf S b) auGdhTightStShp qA ((rRo, stT.1), ()) rfl rfl
  have hN : C.le AuR (tyLevConst (BLen.const 0) _) rRo = true := by kernel_rfl
  exact ⟨auSig_cpg_of_a1g C S b rfl rfl rfl (by kernel_rfl) stT_refl (by kernel_rfl) (by dsimp only [C]; kernel_rfl) (checkPostGen_liftCs1 _ _ rfl (by kernel_rfl))
      (AuthGdhRespStep.auGdh_certR_arm1 S b) (AuthGdhRespStep.auGdh_certR_arm2 S b) (AuthGdhRespStep.auGdh_certR_arm3 S b) (AuthGdhRespStep.auGdh_certR_arm4 S b)
      (AuthGdhRespStep.auGdh_certR_arm5 S b) (AuthGdhRespStep.auGdh_certR_arm6 S b) (AuthGdhRespStep.auGdh_certR_arm7 S b) (AuthGdhRespStep.auGdh_certR_arm8 S b)
      (AuthGdhRespStep.auGdh_certR_arm9 S b) (AuthGdhRespStep.auGdh_certR_arm10 S b) (AuthGdhRespStep.auGdh_certR_arm11 S b) (AuthGdhRespStep.auGdh_certR_arm12 S b),
    auSig_cpg_of_a1g (cpgStd 29300 true) S b rfl rfl rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by dsimp only; kernel_rfl) (checkPostGen_liftCs1 _ _ rfl (by kernel_rfl))
      (AuthGdhDynXShort.auGdh_certT_arm1 S b) (AuthGdhDynXShort.auGdh_certT_arm2 S b) (AuthGdhDynXShort.auGdh_certT_arm3 S b) (AuthGdhDynXShort.auGdh_certT_arm4 S b)
      (AuthGdhDynXShort.auGdh_certT_arm5 S b) (AuthGdhDynXShort.auGdh_certT_arm6 S b) (AuthGdhDynXShort.auGdh_certT_arm7 S b) (AuthGdhDynXShort.auGdh_certT_arm8 S b)
      (AuthGdhDynXShort.auGdh_certT_arm9 S b) (AuthGdhDynXShort.auGdh_certT_arm10 S b) (AuthGdhDynXShort.auGdh_certT_arm11 S b) (AuthGdhDynXShort.auGdh_certT_arm12 S b),
    cpg_a1sWrap C (F := FOf S b) rfl hN stT_refl hE.2.2.2.2.2.2.1 (AuthGdhRespStep.auGdh_certRo_arm9 S b),
    cpg_a1sWrap C (F := FOf S b) rfl hN stT_refl hE.2.2.2.2.2.2.2.1 (AuthGdhRespStep.auGdh_certRo_arm10 S b)⟩

private theorem ifCerts (S : Setup) (b : QueryBudget) :
    let ci := (clampIn1 (a1s2KindProgH S b)).init; let cf := (a1s2KindProgH S b).finish
    (CheckPostGen 932068 false (.cons (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) .nil) ci ((), stT) ∧ compLNOk ci = true ∧ compDelta ci ≤ 100 ∧ noQB ci = true) ∧
    (CheckPostGen 932068 false (.cons stT (.cons () .nil)) cf auSigFinShp ∧ compLNOk cf = true ∧ compDelta cf ≤ 100 ∧ noQB cf = true) :=
  ⟨⟨.leaf (by kernel_rfl), by kernel_rfl, by kLe, by kernel_rfl⟩,
   ⟨.leaf (by kernel_rfl), by kernel_rfl, by kLe, by kernel_rfl⟩⟩

/-! ## §4. Unconditional `NoDhSecretsAuth`, `AuSigReach2`, `compFitsW`, & `compQFit` -/

theorem a1s2KindHandleH_eq_dispatch (S : Setup) (b : QueryBudget) :
    let F := FOf S b
    a1s2KindHandleH S b = dispatchAuthQ .v1 (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F) (a1sArm_genOPK F)
      (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true) (a1sArm_recv S F false)
      (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F) (a1sArm_registerKey F) := rfl

theorem auSig_noDh_handle (S : Setup) (b : QueryBudget) (A : AnsPred IAu) (s : AuSt.denote) (q : AuthQuery S) {v}
    (hv : v ∈ gsupp IAu A (wireEval (a1s2KindProgH S b).handle (.cons s (.cons ((authCodec S).qenc q) .nil)))) :
    Native.PqPhaseLaySer.NoDhSecretsAuth v.1 :=
  let noDh := Form1.AuthNoDhSecrets.avoidsDhSecrets_of_not_contains
  Native.PqPhaseLaySer.noDhSecretsAuth_of_avoidsDh v.1
    (Form1.AuthNoDhSecrets.compNoDhB_sound AuthGdhSimCore.containsDh_pqAuthSigDdh_smp AuthGdhSimCore.containsDh_pqAuthSigDdh_cod A
      (a1s2KindProgH S b).handle (.cons s (.cons ((authCodec S).qenc q) .nil)) ⟨noDh _ (by decide) s, noDh _ (AuthGdhSimCore.containsDh_authQT S) _, trivial⟩
      (Form1.PqTagCapLeavesClosed.a1s2H_noDh_handle S b) v hv).2.1

attribute [local irreducible] a1s2KindHandleH a1s2KindInit

private abbrev rS {w : ℕ} (hw : 0 < w) {Γ t} (c : AuComp Γ t) := reSampC (pqBaseSampFn w hw) (cT c)

private theorem gsTrunc {w : ℕ} (hw0 : 0 < w) {Γ t} (c : AuComp Γ t)
    (hInR : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ) {v}
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0) (wireEval (rS hw0 c) ρ)) :
    v ∈ gsupp IAu RawAns (wireEval c ρ) :=
  AuthGdhDynXArms.gsupp_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG authAnsCap) (pqBaseSampFn w hw0)
    (AuthGdhDynXArms.pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) c hInR ρ hv

private theorem qfitTrunc {w : ℕ} (hw0 : 0 < w) (capG : IAu.Tag → ℕ)
    (hInv : ∀ g, capG (CanonAuthLeafOK.canonAuthSigDdhTag tightWidths g) ≤ capG g) (Q : ∀ g : IAu.Tag, (IAu.dom g).denote → Prop)
    (hQLeaf : ∀ {Γ} g, AuthSigDdhTagInRange tightWidths g → ∀ (e : AuExpr Γ _) ρ, Q g (e.eval ρ) → compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q (CanonAuFuelsT.canonAuTruncQuery tightWidths g e) ρ)
    {Γ t} (c : AuComp Γ t) (hR : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ) (hq : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) Q c ρ) :
    compQFit (I := kiSdJ w hw0) (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) capG) Q (rS hw0 c) ρ := by
  rw [CanonAuthLeafOK.nativeAnsAG_reSamp_eq]
  exact (RoBothAvlReach.compQFit_reSampC_iff (pqBaseSampFn w hw0) (fun s x => support_eq_of_evalDistEq (Form1.Pqxdh.Link.pqBaseSampFn_deq w hw0 s x)) _ Q _ ρ).mpr
    (AuthCanonDomShort.compQFit_mapQueryComp_in _ _ _ _ Q Q (AuthGdhDynXArms.canonKiTruncQuery_gsupp_leafG tightWidths capG hInv) hQLeaf c hR ρ hq)

private theorem qfits0 {w : ℕ} (hw0 : 0 < w) {Γ t} (c : AuComp Γ t) (hno : noQB c = true) (ρ : Env Γ) :
    QDomS w hw0 (rS hw0 c) ρ ∧ QLowS w hw0 (rS hw0 c) ρ := by
  have h0 := AuthSigV2Certs.queries_zero_of_noQB (rS hw0 c) (by
    dsimp only [rS, cT, canonAuTruncC]
    rw [PqCanonKiInitFin.noQB_reSampC, PqCanonKiInitFin.mapQueryComp_eq_self_of_noQB _ _ hno]; exact hno)
  exact ⟨AuthMkIntRes.compQFit_of_queries_zero _ _ _ _ h0, AuthMkIntRes.compQFit_of_queries_zero _ _ _ _ h0⟩

theorem valLev_finish_tS_le (w n : ℕ) (o : Bytes × Bytes)
    (hv : ValLev 0 0 0 (n / 9) (.prod (PB 1569) (PB 64)) auSigFinShp o) :
    5 + (Native.PqPhaseLaySer.pbPairSer w 1569 64 []).time o + 5 ≤ 100 * (authNIO n + 1) + 40000000 := by
  have ⟨h1, h2⟩ : o.1.length ≤ 30000 + n / 9 ∧ o.2.length ≤ 30000 + n / 9 := by dsimp only [auSigFinShp, ValLev, BLen.eval] at hv; exact ⟨by omega, by omega⟩
  have : (BitCodec.encode o).length = (9 * o.1.length + 1) + (9 * o.2.length + 1) := by
    change (BitCodec.encode o.1 ++ BitCodec.encode o.2).length = _
    rw [List.length_append, Abstract.ShortAnsWitness.encode_bytes_len, Abstract.ShortAnsWitness.encode_bytes_len]
  have := Native.PqPhaseLaySer.pbPairSer_time_le w 1569 64 o; have := authNIO_ge_n n; omega

private abbrev natCap (S : Setup) (b : QueryBudget) (n k : ℕ) : ℕ :=
  9000000000 + 10 * (n / 9) + 6 * auTGdhSetupSum S + 130000 * (b.q_total + 1) + 30000000 + 200000 * k

def AuSigReach2 (S : Setup) (b : QueryBudget) (n k : ℕ) (s : AuSt.denote) : Prop :=
  k ≤ b.q_total ∧ ValLev 0 0 0 (n / 9) AuSt stT s ∧ NatLN (natCap S b n k) AuSt s

private theorem fitsCap {S : Setup} {b : QueryBudget} {w n N d : ℕ} (hs : S2 S b w n)
    (hNd : N + d ≤ 9000000000 + n + 10 * (n / 9) + 6 * auTGdhSetupSum S + 330000 * (b.q_total + 1) + 31000000) :
    Fits w (N + d + 1) :=
  (auTGdh_fits_core hs (authNIO_ge_n n) (k := 0) (Nat.zero_le _) (D := 0) (Nat.zero_le _)
    (N0 := N + d) (A := 6) (B := 330000) (C := 31000000) hNd (by decide) (by decide) (by decide)).2.2.2

private theorem soundCap {S : Setup} {b : QueryBudget} {w n L1 L2 L3 : ℕ}
    (hs : S2 S b w n) (hsum : L1 + L2 + L3 ≤ n / 9) {Γ t} {sh : EnvLevShp Γ} {c : AuComp Γ t} {post : TyLev t}
    (hCert : CheckPostGen 932068 false sh c post) (ρ : Env Γ) (N : ℕ) (hB : 9000000000 + 10 * (n / 9) + sumCapsComp c ≤ N)
    (hNF : Fits w (N + compDelta c + 1)) (hCap : envLevCapOk sh = true)
    (hEnv : EnvLev L1 L2 L3 (n / 9) sh ρ) (hNat : EnvLN N ρ) (hLN : compLNOk c = true) :
    (∀ v ∈ gsupp IAu RawAns (wireEval c ρ), ValLev 0 0 0 (n / 9) t post v ∧ NatLN (N + compDelta c) t v) ∧
    compQFit RawAns (AuSigQArgInv (n / 9) false) c ρ ∧
    (QueriesIn (AuthSigDdhTagInRange tightWidths) c → FitsS w (hw0_of hs) (rS (hw0_of hs) c) ρ) := by
  have hw64 := hs.1.1; have hw0 := hw0_of hs
  obtain ⟨hL192, hbFits, hioFits, _⟩ := auTGdh_fits_of_side hs (authNIO_ge_n n) (k := 0) (Nat.zero_le _)
  obtain ⟨hPost, hQ, hFits⟩ := CheckPostGen.sound (w := w) (L4 := n / 9) (L := n / 9)
    (by decide) hL192 (by omega) (by omega) (by omega) le_rfl hsum hbFits hioFits
    false auGdh_capSend (fun _ => le_rfl) hCert ρ N hB hNF hCap hEnv hNat hLN
  refine ⟨hPost, hQ, fun hInR => ?_⟩
  have hcap (g) : auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 := PqQuerySerG.auAuthSigDdhCapG_le (by unfold authAnsCap; decide) g
  have mkWR {k : ℕ} (_ : k ≤ 4000000 + 10 * (n / 9)) : CanonSigDdhLeafOK.WidenRoom w k :=
    ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hioFits, lt_of_le_of_lt (by omega) hbFits⟩
  have hcapW (g) := mkWR (k := auAuthSigDdhCapG authAnsCap g / 9) (by have := hcap g; omega)
  exact AuthGdhDynXArms.compFitsW_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (AuthGdhDynXArms.pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) (by omega) (mkWR le_rfl) (fun _ => hcapW _)
    (fun g _ => lt_of_le_of_lt (by have := hcap g; omega) hbFits) (fun g _ => hcapW g) c hInR ρ
    (AuthGdhDynXArms.checkPostGen_truncArgLen (L4 := n / 9) (L := n / 9)
      (by decide) hL192 (by omega) (by omega) (by omega) le_rfl hsum false auGdh_capSend
      (fun _ => le_rfl) hCert ρ hCap hEnv).2 hFits

local macro "omCap" : tactic => `(tactic| (dsimp only [natCap]; omega))

theorem auSigReach2_init {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : S2 S b w n) (pk : Bytes) (hpk : (BitCodec.encode pk).length ≤ authNIO n) :
    let hw0 := hw0_of hs; let R := canonAuTSigR S b w hw0; let ρ : Env (S := pqAtomicSig) [PB 32] := .cons pk .nil
    (∀ v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0) (wireEval R.init ρ), AuSigReach2 S b n 0 v.2) ∧
    FitsS w hw0 R.init ρ ∧ (n ≤ ramWireMax → QDomS w hw0 R.init ρ) ∧ QLowS w hw0 R.init ρ := by
  have hw0 := hw0_of hs
  have hpk_lev : ValLev 0 0 0 (n / 9) (PB 32) (⟨200000, 0, 0, 0, 1⟩ : TyLev (PB 32)) pk := by
    rw [Abstract.ShortAnsWitness.encode_bytes_len] at hpk; change 9 * pk.length + 1 ≤ max (n + 2 ^ 18) (2 ^ 20) at hpk
    dsimp only [ValLev, BLen.eval]; omega
  let N0 := 9000000000 + 10 * (n / 9) + 4 * auTGdhSetupSum S + 100000; let ρ : Env (S := pqAtomicSig) [PB 32] := .cons pk .nil
  have hsI := (scIF S b).1
  obtain ⟨hCert, hLN, hdI, hNoQ0⟩ := (ifCerts S b).1; dsimp only [clampIn1] at hsI hCert hLN hdI hNoQ0
  obtain ⟨hPost, _, hFits⟩ := soundCap hs (by omega) hCert ρ N0
    (by omega) (fitsCap hs (by omega)) (by kernel_rfl) ⟨hpk_lev, trivial⟩ ⟨trivial, trivial⟩ hLN
  have hInR := (redQueriesIn_clampIn1 _ _ (CanonCompInst.a1s2H_inRange S b)).init
  obtain ⟨hQ1, hQ2⟩ := qfits0 hw0 _ hNoQ0 ρ
  exact ⟨fun v hv => by
    obtain ⟨hvLev, hvLN⟩ := hPost v (gsTrunc hw0 _ hInR _ hv)
    exact ⟨Nat.zero_le _, hvLev.2, NatLN.mono (by dsimp only [N0]; omCap) _ hvLN.2⟩, hFits hInR, fun _ => hQ1, hQ2⟩

theorem auSigReach2_step {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : S2 S b w n) (hk : k < b.q_total) (s : AuSt.denote) (hR : AuSigReach2 S b n k s)
    (q : AuthQuery S) (hq : ((authGame S).encQ q).length ≤ n) :
    let hw0 := hw0_of hs; let R := canonAuTSigR S b w hw0; let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc q) .nil)
    (∀ v ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0) (wireEval R.handle ρ),
      AuSigReach2 S b n (k + 1) v.2 ∧ Native.PqPhaseLaySer.NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec q v.1)).length ≤ if (authGame S).kind q = 0 then 30000000 else 3000) ∧
    FitsS w hw0 R.handle ρ ∧ (n ≤ ramWireMax → QDomS w hw0 R.handle ρ) ∧ (n ≤ ramWireMax → QLowS w hw0 R.handle ρ) := by
  have hw0 := hw0_of hs; let cH := a1s2KindHandleH S b
  obtain ⟨hL192, hbFits, hioFits, _⟩ := auTGdh_fits_of_side hs (authNIO_ge_n n) (k := 0) (Nat.zero_le _)
  obtain ⟨L1, L2, L3, hsum, hqLev⟩ := AuthGdhQencLev.auTGdh_qencLev S q hq
  have hsLev := AuthSigValLev.valLev_mono_L123 L1 L2 L3 (n / 9) AuSt stT hR.2.1
  have hsShort : ValLev L1 L2 L3 (n / 9) AuSt stShort s := valLev_of_leB AuSt stT stShort (by kernel_rfl) hsLev
  have hqLN : NatLN (natCap S b n k) authQT ((authCodec S).qenc q) := NatLN.mono (by omCap) _ (AuthGdhQencLev.authQenc_natLN_setup q)
  have hsH := scH S b
  have hdH := cdH S b (PqCanonTouchedAt.q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2)
  let N := natCap S b n k; let ρ : Env [AuSt, authQT] := .cons s (.cons ((authCodec S).qenc q) .nil)
  have hNFk : Fits w (N + compDelta cH + 1) := fitsCap hs (by dsimp only [N, cH]; omCap)
  have hLN : compLNOk cH = true := lnH S b
  obtain ⟨hCertCap, hCertSh, hRo9, hRo10⟩ := hCerts S b
  obtain ⟨hPost, hQRaw, hFits⟩ := soundCap hs hsum hCertCap ρ N (by dsimp only [N, cH]; omCap) hNFk (by kernel_rfl)
    ⟨hsLev, hqLev, trivial⟩ ⟨hR.2.2, hqLN, trivial⟩ hLN
  obtain ⟨_, hQShortRaw, _⟩ := CheckPostGen.sound (w := w) (L4 := n / 9) (L := n / 9)
    (by decide) hL192 (by omega) (by omega) (by omega) le_rfl hsum hbFits hioFits true
    (capG := auGdhLowCapG) AuthGdhDynXShort.auGdhLowCapG_send AuthGdhDynXShort.auGdhLowCapG_le
    hCertSh ρ N (by dsimp only [N, cH]; omCap) hNFk (by kernel_rfl) ⟨hsShort, hqLev, trivial⟩ ⟨hR.2.2, hqLN, trivial⟩ hLN
  have hInR := (CanonCompInst.a1s2H_inRange S b).handle
  have h12 : n ≤ ramWireMax → n / 9 ≤ 2 ^ 17 := fun h => by unfold ramWireMax at h; omega
  refine ⟨fun v hv => ?_, hFits hInR, fun hnMax => ?_, fun hnMax => ?_⟩
  · have hv0 := gsTrunc hw0 cH hInR ρ hv; obtain ⟨hvLev, hvLN⟩ := hPost v hv0
    have hDh := auSig_noDh_handle S b RawAns s q hv0
    refine ⟨⟨by omega, hvLev.2, NatLN.mono (by dsimp only [N, cH]; omCap) _ hvLN.2⟩, hDh, ?_⟩
    split_ifs with hk0
    · exact (authRdec_encode_le_of_valLev v.1 hDh hvLev.1).trans (by omega)
    · have hsr := scM.ro_le S b; have hdr := cdM.ro_le S b; have hlr := lnM.ro_le S b
      dsimp only [lnM] at hlr; rw [hLN] at hlr
      have hRo {p pS arm x} (hc : CheckPostGen 932068 false (.cons pS (qTl stT qA)) arm (rRo, stT)) hCap
          (hhs : sumCapsComp arm ≤ sumCapsComp cH) (hhd : compDelta arm ≤ compDelta cH) (hbl : badLN (compLNOk arm) ≤ 0)
          (hx : ValLev L1 L2 L3 (n / 9) p pS x) (hxn : NatLN N p x) hv' :=
        ((soundCap hs hsum hc (.cons x ρ) N (by dsimp only [N, cH] at hhs ⊢; omCap) (Compile.Phase.fits_mono (by omega) hNFk) hCap
          ⟨hx, hsLev, hqLev, trivial⟩ ⟨hxn, hR.2.2, hqLN, trivial⟩
          (by cases h : compLNOk arm <;> simp [badLN, h] at hbl ⊢)).1 v hv').1.1
      have hvRo : ValLev 0 0 0 (n / 9) AuR rRo v.1 := by
        cases q with
        | roQuery _ => rw [show cH = _ from a1s2KindHandleH_eq_dispatch S b, AuthGdhRespSound.wireEval_dispatchAuthQ_ro (qE := .v1) rfl] at hv0; exact hRo hRo9 (by kernel_rfl) hsr.1 hdr.1 hlr.1 hqLev trivial hv0
        | roRootQuery _ _ => rw [show cH = _ from a1s2KindHandleH_eq_dispatch S b, AuthGdhRespSound.wireEval_dispatchAuthQ_roRoot (qE := .v1) rfl] at hv0; exact hRo hRo10 (by kernel_rfl) hsr.2 hdr.2 hlr.2 hqLev ⟨trivial, trivial⟩ hv0
        | _ => exact absurd rfl hk0
      exact (authRdec_encode_le_of_valLev v.1 hDh hvRo).trans (by omega)
  · exact qfitTrunc hw0 _ (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) QDom17
      (fun g hrg e ρ' hq' => AuthGdhDynXStep.compQFit_canonKiTruncQuery_domShort tightWidths _ _ _ _ g hrg e ρ' hq')
      _ hInR ρ (AuthGdhSimMidGsupp.compQFit_mono_ans_dom (I := IAu) (fun _ _ _ h => h) (fun _ _ h => h.2.2.1 (h12 hnMax)) _ ρ hQRaw)
  · exact qfitTrunc hw0 _ (AuthGdhDynXShort.auGdhLowCapG_canon tightWidths) AuSigShortDom
      (fun g hrg e ρ' hq' => AuthGdhDynXShort.compQFit_canonKiTruncQuery_shortDom tightWidths _ g hrg e ρ' hq')
      _ hInR ρ (AuthGdhSimMidGsupp.compQFit_mono_ans_dom (I := IAu) (fun _ _ _ h => h) (fun _ _ h => h.2.2.2 rfl (h12 hnMax)) _ ρ hQShortRaw)

theorem auSigReach2_finish {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : S2 S b w n) {k : ℕ} (s : AuSt.denote) (hR : AuSigReach2 S b n k s) (bv : Bool) :
    let hw0 := hw0_of hs; let R := canonAuTSigR S b w hw0; let ρ : Env [AuSt, .bool] := .cons s (.cons bv .nil)
    (∀ o ∈ gsupp (kiSdJ w hw0) (auTSigAns w hw0) (wireEval R.finish ρ),
      ValLev 0 0 0 (n / 9) (.prod (PB 1569) (PB 64)) auSigFinShp o) ∧
    FitsS w hw0 R.finish ρ ∧ QDomS w hw0 R.finish ρ ∧ QLowS w hw0 R.finish ρ := by
  have hw0 := hw0_of hs; have hq : k ≤ b.q_total := hR.1; let ρ : Env [AuSt, .bool] := .cons s (.cons bv .nil)
  have hsF : sumCapsComp (a1s2KindProgH S b).finish ≤ 100000 := (scIF S b).2
  obtain ⟨hCert, hLN, hdF, hNoQ0⟩ := (ifCerts S b).2
  obtain ⟨hPost, _, hFits⟩ := soundCap hs (by omega) hCert ρ (natCap S b n k)
    ((Nat.add_le_add_left hsF _).trans (by omCap)) (fitsCap hs ((Nat.add_le_add_left hdF _).trans (by omCap)))
    (by kernel_rfl) ⟨hR.2.1, trivial, trivial⟩ ⟨hR.2.2, trivial, trivial⟩ hLN
  have hInR := (redQueriesIn_clampIn1 _ _ (CanonCompInst.a1s2H_inRange S b)).finish
  obtain ⟨hQ1, hQ2⟩ := qfits0 hw0 _ hNoQ0 ρ
  exact ⟨fun o ho => (hPost o (gsTrunc hw0 _ hInR _ ho)).1, hFits hInR, hQ1, hQ2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
