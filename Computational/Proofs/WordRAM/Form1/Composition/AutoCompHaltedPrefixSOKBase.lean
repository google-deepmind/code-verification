/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.E2EStateRepr  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.FreshnessSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimBranches  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStep  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStepAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M2Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M3Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSm  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.TablesHonest  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesTag  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
public meta import Lean

/-!
# Shared `SOKPre` Shape/Linearity Automation & Monotonicity Lemmas (`AutoCompHaltedPrefixSOKBase`)

Consolidates the metaprogramming tactics (`dsimpUsedDecls`, `elim_large_divs`, `fast_shp_refl`,
`fast_shp_step`, `e2e_proj_tac`, `e2e_lin_tac`, `e2e_shp_tac`, `sok_ext_dsimp`, `sok_hst_of`)
and monotonicity lemmas (`projShp_*`, `shpLe_*`, `wireTightBaseShp_mono`, `wireTightShp_mono`,
`instElStepShp_mono`) shared across `HaltedPrefixReachSOKDSubA2`/`SubB`/`SubB2`/`SubC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (BV256 Comp Expr PB Ty Var atomicE2EOps atomicSig e2eSessionTargetIface
  keyIndQT liftRen prefixCtxT sidT smQT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks ofB overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre aExprPre
  aenv_liftWk1 e2ePreOpObl e2ePureHooksG e2ePureHooksG_sound e2eTblOpShp envSatG_get ghostJoinShpOk
  ghostPartsShpOf minLayBits ofCapTight satG_mono sokG_anyM_expr sokG_bind sokG_findM_expr
  sokG_mapM_expr sokG_mono sokG_renameM sokG_ret sokG_ret_qFree sokG_tabledOp sokPre_anyM_any
  sokPre_bind sokPre_caseOpt_any sokPre_caseSum_any sokPre_findM_any sokPre_ite_any sokPre_lift1Expr
  sokPre_mono sokPre_of_aExprPre sokPre_of_qFree_ret sokPre_qFree_ret sokPre_ret_anyB_qFree
  sokPre_ret_caseOpt sokPre_ret_caseSum sokPre_ret_findB_qFree sokPre_ret_ite sokPre_ret_letE
  sokPre_ret_mapB_qFree sokPre_ret_pair tightenShp valFitsW_of_satG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  aCompCoinLin aCompCoinShp aCompSessLin aCompSessShp aExprLin aExprShp ansShpSessE2ERaw capsLinear
  drvStepShp drvStepShp_mono e2eCryptoOpShp e2eCurveOpShp e2ePureIoLin e2ePureOpIo e2ePureOpIoOf
  e2ePureOpLinOk e2ePureOpShp e2ePureOpShpOf fitBLin gsStepShp gsStepShp_mono initEntryStepShp
  instElStepShp kiRespShp mirSendElShp mirStepShp natInputsLe prefixStepShp prinEntryStepShp
  respEntryStepShp sessHStepShp sessHStepShp_mono shp_zero_le smpLinOk smpShpE2ERaw sokPre_ret_and
  sokPre_ret_fst sokPre_ret_inl sokPre_ret_inr sokPre_ret_not sokPre_ret_snd sokPre_ret_some
  stStepShp stStepShp_mono wireTightBaseShp wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra outerPureHooks)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)

abbrev E2EExprS (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem sokPre_var {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ) (v : Var Γ t) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.var v)) (ε.get v) :=
  sokPre_of_qFree_ret rfl fun ρ _ hS => ⟨trivial, envSatG_get ℓ Pt ε ρ v hS⟩

theorem sokPre_proj_var {Pt : Type} {inst : BitCodec Pt} {w ℓ capS : ℕ}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {v : Var Γ t} {U : Shp t} (h : ε.get v = U) :
    @SOKPre Pt inst w ℓ capS MP hw0 Γ t ε (.ret (.var v)) U :=
  h ▸ @sokPre_var w ℓ capS Pt inst MP hw0 Γ t ε v

theorem outerPureHooks_opIo_eq (ℓ : ℕ) (Pt : Type)
    (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((_root_.ReductionDsl.atomicPureOps ℓ Pt).dom o)) :
    (outerPureHooks ℓ Pt).opIo o s =
      (genOpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap ℓ Pt)).opIo o s := by
  dsimp only [outerPureHooks, Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
    overrideHooks]
  cases isOuterPureExtra o <;>
    cases Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride o <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

theorem pnat_add_val (a b : ℕ+) : ((a + b : ℕ+) : ℕ) = (a : ℕ) + (b : ℕ) := rfl
theorem pnat1_val : ((1 : ℕ+) : ℕ) = 1 := rfl
theorem pnat2_val : ((2 : ℕ+) : ℕ) = 2 := rfl
theorem pnat3_val : ((3 : ℕ+) : ℕ) = 3 := rfl
theorem pnat4_val : ((4 : ℕ+) : ℕ) = 4 := rfl
theorem pnat8_val : ((8 : ℕ+) : ℕ) = 8 := rfl
theorem pnat10_val : ((10 : ℕ+) : ℕ) = 10 := rfl
theorem pnat12_val : ((12 : ℕ+) : ℕ) = 12 := rfl
theorem pnat16_val : ((16 : ℕ+) : ℕ) = 16 := rfl
theorem pnat24_val : ((24 : ℕ+) : ℕ) = 24 := rfl
theorem pnat28_val : ((28 : ℕ+) : ℕ) = 28 := rfl
theorem pnat32_val : ((32 : ℕ+) : ℕ) = 32 := rfl
theorem pnat33_val : ((33 : ℕ+) : ℕ) = 33 := rfl
theorem pnat35_val : ((35 : ℕ+) : ℕ) = 35 := rfl
theorem pnat36_val : ((36 : ℕ+) : ℕ) = 36 := rfl
theorem pnat48_val : ((48 : ℕ+) : ℕ) = 48 := rfl
theorem pnat64_val : ((64 : ℕ+) : ℕ) = 64 := rfl
theorem pnat65_val : ((65 : ℕ+) : ℕ) = 65 := rfl
theorem pnat66_val : ((66 : ℕ+) : ℕ) = 66 := rfl
theorem pnat80_val : ((80 : ℕ+) : ℕ) = 80 := rfl
theorem pnat96_val : ((96 : ℕ+) : ℕ) = 96 := rfl
theorem pnat97_val : ((97 : ℕ+) : ℕ) = 97 := rfl
theorem pnat128_val : ((128 : ℕ+) : ℕ) = 128 := rfl
theorem pnat160_val : ((160 : ℕ+) : ℕ) = 160 := rfl
theorem pnat192_val : ((192 : ℕ+) : ℕ) = 192 := rfl
theorem pnat256_val : ((256 : ℕ+) : ℕ) = 256 := rfl
theorem pnat512_val : ((512 : ℕ+) : ℕ) = 512 := rfl
theorem pnat960_val : ((960 : ℕ+) : ℕ) = 960 := rfl
theorem pnat1024_val : ((1024 : ℕ+) : ℕ) = 1024 := rfl
theorem pnat1088_val : ((1088 : ℕ+) : ℕ) = 1088 := rfl
theorem pnat1120_val : ((1120 : ℕ+) : ℕ) = 1120 := rfl
theorem pnat1184_val : ((1184 : ℕ+) : ℕ) = 1184 := rfl
theorem pnat1568_val : ((1568 : ℕ+) : ℕ) = 1568 := rfl
theorem pnat2048_val : ((2048 : ℕ+) : ℕ) = 2048 := rfl
theorem pnat2080_val : ((2080 : ℕ+) : ℕ) = 2080 := rfl
theorem pnat2400_val : ((2400 : ℕ+) : ℕ) = 2400 := rfl
theorem pnat3168_val : ((3168 : ℕ+) : ℕ) = 3168 := rfl

theorem liftVar_zero {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar (Pt := Pt)
      (Var.zero : Var (a :: Γ) a) = Var.zero := rfl

theorem liftVar_succ {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (v : Var Γ a) :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar (Pt := Pt)
      (Var.succ v : Var (b :: Γ) a) =
      Var.succ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar v) := rfl

@[expose] def fastOuterOpShp (ℓ : ℕ) (Pt : Type)
    (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((_root_.ReductionDsl.atomicPureOps ℓ Pt).dom o)) :
    Shp ((_root_.ReductionDsl.atomicPureOps ℓ Pt).cod o) :=
  match isOuterPureExtra o with
  | true => Computational.Proofs.WordRAM.Session.OuterDFSimHooks.outerPureExtraShp ℓ Pt o s
  | false =>
      match Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride o with
      | true => Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp ℓ Pt o s
      | false =>
          (genOpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)
            (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap ℓ Pt)).opShp o s

theorem outerPureHooks_opShp_eq_fast (ℓ : ℕ) (Pt : Type)
    (o : _root_.ReductionDsl.AtomicPureOp)
    (s : Shp ((_root_.ReductionDsl.atomicPureOps ℓ Pt).dom o)) :
    (outerPureHooks ℓ Pt).opShp o s = fastOuterOpShp ℓ Pt o s := by
  dsimp only [outerPureHooks, Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
    overrideHooks, fastOuterOpShp]
  cases isOuterPureExtra o <;>
    cases Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride o <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

@[expose] def fastOuterPureHooks (ℓ : ℕ) (Pt : Type) :
    Computational.Proofs.WordRAM.Compile.NatRange.OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt) where
  opShp o s := fastOuterOpShp ℓ Pt o s
  opIo o s :=
    (genOpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap ℓ Pt)).opIo o s

theorem outerPureHooks_eq_fast (ℓ : ℕ) (Pt : Type) :
    outerPureHooks ℓ Pt = fastOuterPureHooks ℓ Pt :=
  congrArg₂ Computational.Proofs.WordRAM.Compile.NatRange.OpHooks.mk
    (funext fun o => funext fun s => outerPureHooks_opShp_eq_fast ℓ Pt o s)
    (funext fun o => funext fun s => outerPureHooks_opIo_eq ℓ Pt o s)

@[expose] def fastE2EPureHooksG (ℓ : ℕ) (Pt : Type) :
    Computational.Proofs.WordRAM.Compile.NatRange.OpHooks (_root_.ReductionDsl.atomicPureOps ℓ Pt) where
  opShp
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then
          ghostPartsShpOf (sb.1 - 2 ^ 20)
        else
          (fastOuterPureHooks ℓ Pt).opShp .ghostStateSplit s
    | .ghostStateJoin, s =>
        if ghostJoinShpOk s then
          let epB : ℕ := s.2.2.2.2.2.2.2.1
          let ceEl : ℕ := s.2.2.2.2.2.2.2.2.1.2
          (2 ^ 20 + max epB ceEl, 2 ^ 25)
        else
          (0, 2 ^ 193)
    | .encodeSessionRecord, s => (fastOuterPureHooks ℓ Pt).opShp .encodeSessionRecord s
    | o, s => tightenShp ℓ _ ((fastOuterPureHooks ℓ Pt).opShp o s)
  opIo
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then
          2 ^ 22
        else
          2 ^ 193
    | .ghostStateJoin, s =>
        if ghostJoinShpOk s then
          2 ^ 20
        else
          2 ^ 193
    | .encodeSessionRecord, _ => 2 ^ 193
    | o, s => (fastOuterPureHooks ℓ Pt).opIo o s

theorem e2ePureHooksG_eq_fast (ℓ : ℕ) (Pt : Type) :
    e2ePureHooksG ℓ Pt = fastE2EPureHooksG ℓ Pt := by
  refine congrArg₂ Computational.Proofs.WordRAM.Compile.NatRange.OpHooks.mk
    (funext fun o => funext fun s => ?_) (funext fun o => funext fun s => ?_)
  · cases o <;> simp only [fastOuterPureHooks,
      outerPureHooks_opShp_eq_fast]
  · cases o <;> simp only [fastOuterPureHooks,
      outerPureHooks_opIo_eq]

theorem shp_max_zero_left {S₀ : _root_.ReductionDsl.Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t (Shp.zero t) s = s
  | .base _, (_, _) => Prod.ext (Nat.zero_max _) (Nat.zero_max _)
  | .unit, () | .bool, () => rfl
  | .nat, _ => Nat.zero_max _
  | .opt t, s | .tbl t, s => shp_max_zero_left t s
  | .prod t u, (s₁, s₂) | .sum t u, (s₁, s₂) =>
      Prod.ext (shp_max_zero_left t s₁) (shp_max_zero_left u s₂)
  | .list t, (_, s) => Prod.ext (Nat.zero_max _) (shp_max_zero_left t s)

theorem shp_max_zero_right {S₀ : _root_.ReductionDsl.Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.max t s (Shp.zero t) = s
  | .base _, (_, _) => Prod.ext (Nat.max_zero _) (Nat.max_zero _)
  | .unit, () | .bool, () => rfl
  | .nat, _ => Nat.max_zero _
  | .opt t, s | .tbl t, s => shp_max_zero_right t s
  | .prod t u, (s₁, s₂) | .sum t u, (s₁, s₂) =>
      Prod.ext (shp_max_zero_right t s₁) (shp_max_zero_right u s₂)
  | .list t, (_, s) => Prod.ext (Nat.max_zero _) (shp_max_zero_right t s)

theorem shp_max_opt_zero_left {S₀ : _root_.ReductionDsl.Sig}
    (t : Ty S₀) (s : Shp (.opt t)) :
    Shp.max (.opt t) (Shp.zero t) s = s :=
  shp_max_zero_left (.opt t) s

theorem shp_max_opt_zero_right {S₀ : _root_.ReductionDsl.Sig}
    (t : Ty S₀) (s : Shp (.opt t)) :
    Shp.max (.opt t) s (Shp.zero t) = s :=
  shp_max_zero_right (.opt t) s

theorem aExprShp_sumLeft? {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprShp ℓ MP ε (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft? e) =
      (aExprShp ℓ MP ε e).1 := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re
  simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_right]

theorem aExprShp_sumRight? {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprShp ℓ MP ε (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight? e) =
      (aExprShp ℓ MP ε e).2 := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re
  simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left]

theorem aExprShp_optSumLeft? {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprShp ℓ MP ε (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft? e) =
      (aExprShp ℓ MP ε e).1 := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re
  simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left, shp_max_opt_zero_right]

theorem aExprShp_optSumRight? {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprShp ℓ MP ε (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight? e) =
      (aExprShp ℓ MP ε e).2 := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?, aExprShp, Expr.v0, liftTy]
  generalize aExprShp ℓ MP ε e = re
  simp only [liftVar_zero, AEnv.get_zero, shp_max_opt_zero_left]

theorem aExprShp_optZipE {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (a : E2EExprS ℓ MP Γ (.opt α))
    (b : E2EExprS ℓ MP Γ (.opt β)) :
    aExprShp ℓ MP ε (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE a b) =
      (aExprShp ℓ MP ε a, aExprShp ℓ MP ε b) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    aExprShp, liftTy, Shp.zero]
  generalize aExprShp ℓ MP ε a = ra
  generalize aExprShp ℓ MP ε b = rb
  simp only [liftVar_zero, liftVar_succ, AEnv.get_zero, AEnv.get_succ, Shp.max, shp_max_zero_left]

theorem aExprLin_sumLeft? {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprLin w ℓ linCap ioLinCap MP ε
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft? e) ↔
      aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumLeft?, Expr.v0, aExprLin]
  simp only [and_true]

theorem aExprLin_sumRight? {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.sum α β)) :
    aExprLin w ℓ linCap ioLinCap MP ε
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight? e) ↔
      aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?, Expr.v0, aExprLin]
  simp only [and_true]

theorem aExprLin_optSumLeft? {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprLin w ℓ linCap ioLinCap MP ε
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft? e) ↔
      aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?, Expr.v0, aExprLin]
  simp only [and_true]

theorem aExprLin_optSumRight? {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (e : E2EExprS ℓ MP Γ (.opt (.sum α β))) :
    aExprLin w ℓ linCap ioLinCap MP ε
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight? e) ↔
      aExprLin w ℓ linCap ioLinCap MP ε e := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?, Expr.v0, aExprLin]
  simp only [and_true]

theorem aExprLin_optZipE {w ℓ linCap ioLinCap : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {α β : Ty (e2eSig ℓ)} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (a : E2EExprS ℓ MP Γ (.opt α))
    (b : E2EExprS ℓ MP Γ (.opt β)) :
    aExprLin w ℓ linCap ioLinCap MP ε
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE a b) ↔
      (aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b) := by
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Expr.v0, aExprLin]
  simp only [and_true]

@[expose] def isProjExpr {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .fst x | _, _, .snd x | _, _, .some x => isProjExpr x
  | _, _, .pair x y => isProjExpr x && isProjExpr y
  | _, _, _ => false

@[expose] def projShp {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      AEnv Γ → Expr O Γ t → Shp t
  | _, _, ε, .var v => ε.get v
  | _, _, ε, .fst x => (projShp ε x).1
  | _, _, ε, .snd x => (projShp ε x).2
  | _, _, ε, .pair x y => (projShp ε x, projShp ε y)
  | _, .opt t, ε, .some x => show Shp t from projShp ε x
  | _, t, _, _ => Shp.zero t

theorem projShp_var {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (v : Var Γ t) :
    projShp (O := O) ε (.var v) = ε.get v := rfl

theorem projShp_fst {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (x : Expr O Γ (.prod a b)) :
    projShp ε (.fst x) = (projShp ε x).1 := rfl

theorem projShp_snd {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (x : Expr O Γ (.prod a b)) :
    projShp ε (.snd x) = (projShp ε x).2 := rfl

theorem projShp_pair {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (x : Expr O Γ a) (y : Expr O Γ b) :
    projShp ε (.pair x y) = (projShp ε x, projShp ε y) := rfl

theorem projShp_some {ℓ : ℕ} {Pt : Type} {O : _root_.ReductionDsl.Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ)
    (x : Expr O Γ a) :
    projShp ε (.some x) = (show Shp a from projShp ε x) := rfl

theorem sokPre_projExpr_raw {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ)
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : isProjExpr e = true) :
    SOKPre w ℓ capS MP hw0 ε (.ret e) (projShp ε e) := by
  induction e with
  | var v => exact sokPre_var MP hw0 ε v
  | fst x ih => exact sokPre_ret_fst (ih ε hp)
  | snd x ih => exact sokPre_ret_snd (ih ε hp)
  | some x ih => exact sokPre_ret_some (ih ε hp)
  | pair x y ihx ihy =>
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.1 hp
      exact sokPre_ret_pair (ihx ε hx) (ihy ε hy)
  | _ => cases hp

theorem sokPre_projExpr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ}
    {e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {U : Shp t}
    (hp : isProjExpr e = true)
    (hle : Shp.Le t (projShp ε e) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret e) U :=
  sokPre_mono hle (sokPre_projExpr_raw ε e hp)

theorem cost_pbytesEq (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesEq m n) = m.val + n.val := rfl

theorem cost_pbytesCat (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesCat m n) = m.val + n.val := rfl

theorem cost_bytesEq (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesEq m n) = m.val + n.val := rfl

theorem cost_bytesCat (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesCat m n) = m.val + n.val := rfl

theorem cost_bytesLtOp (ℓ : ℕ) (m n : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesLtOp m n) = m.val + n.val := rfl

theorem cost_pbytesWiden (ℓ : ℕ) (w d : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesWiden w d) = w.val + d.val := rfl

theorem cost_bytesWiden (ℓ : ℕ) (w d : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesWiden w d) = w.val + d.val := rfl

theorem cost_pbytesTakeK (ℓ : ℕ) (w k : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.pbytesTakeK w k) = w.val + k.val := rfl

theorem cost_bytesTakeK (ℓ : ℕ) (w k : ℕ+) :
    _root_.ReductionDsl.AtomicPureOp.cost ℓ (.bytesTakeK w k) = w.val + k.val := rfl

theorem sessPureShp_finVal (ℓ m : ℕ) (Pt : Type)
    (s : Shp ((_root_.ReductionDsl.atomicPureOps ℓ Pt).dom (.finVal m))) :
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp ℓ Pt (.finVal m) s = m - 1 := rfl

theorem sokPre_ret_cons {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {x : Expr _ Γ a} {xs : Expr _ Γ (.list a)}
    {L : ℕ} {Sel Uel : Shp a} {L' : ℕ}
    (hFit : Fits w (L + 1)) (hL : L + 1 ≤ L')
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret x) Uel)
    (hxs : SOKPre w ℓ capS MP hw0 ε (.ret xs) (L, Sel))
    (hax : Shp.Le a Uel Sel) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.cons x xs)) (L', Sel) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.cons x xs) = true
  · obtain ⟨hqx, hqxs⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fx, sx⟩ := sokPre_qFree_ret hqx hx hF hS
    obtain ⟨fxs, sxs⟩ := sokPre_qFree_ret hqxs hxs hF hS
    refine ⟨⟨fx, fxs, Nat.lt_of_le_of_lt (Nat.add_le_add_right sxs.1 1) hFit⟩,
      (Nat.add_le_add_right sxs.1 1).trans hL, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hm
    · exact satG_mono a Uel Sel _ hax sx
    · exact sxs.2 y hm
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind hx
      (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hxs)
        (sokG_ret fun ρ _ hS => by
          have sx := envSatG_get ℓ Pt _ ρ (.succ .zero) hS
          have sxs := envSatG_get ℓ Pt _ ρ .zero hS
          refine ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt (Nat.add_le_add_right sxs.1 1) hFit⟩,
            (Nat.add_le_add_right sxs.1 1).trans hL, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hm
          · exact satG_mono a Uel Sel _ hax sx
          · exact sxs.2 y hm))

theorem sokPre_ret_appendL {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K L₁ L₂ L' : ℕ} {Sel : Shp a}
    {xs ys : Expr _ Γ (.list a)}
    (hK : Fits w K) (hL : min K (L₁ + L₂) ≤ L')
    (hxs : SOKPre w ℓ capS MP hw0 ε (.ret xs) (L₁, Sel))
    (hys : SOKPre w ℓ capS MP hw0 ε (.ret ys) (L₂, Sel)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.appendL K xs ys)) (L', Sel) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.appendL K xs ys) = true
  · obtain ⟨hqx, hqy⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fx, sx⟩ := sokPre_qFree_ret hqx hxs hF hS
    obtain ⟨fy, sy⟩ := sokPre_qFree_ret hqy hys hF hS
    refine ⟨⟨hK, fx, fy⟩, ?_, fun z hz => ?_⟩
    · simp only [Expr.eval, List.length_take, List.length_append]
      exact (min_le_min le_rfl (Nat.add_le_add sx.1 sy.1)).trans hL
    · rcases List.mem_append.1 (List.mem_of_mem_take hz) with h | h
      · exact sx.2 z h
      · exact sy.2 z h
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind hxs
      (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hys)
        (sokG_ret fun ρ _ hS => by
          have sx := envSatG_get ℓ Pt _ ρ (.succ .zero) hS
          have sy := envSatG_get ℓ Pt _ ρ .zero hS
          refine ⟨⟨hK, trivial, trivial⟩, ?_, fun z hz => ?_⟩
          · simp only [Expr.eval, List.length_take, List.length_append]
            exact (min_le_min le_rfl (Nat.add_le_add sx.1 sy.1)).trans hL
          · rcases List.mem_append.1 (List.mem_of_mem_take hz) with h | h
            · exact sx.2 z h
            · exact sy.2 z h))

theorem sokPre_ret_findB_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool}
    {Sl : Shp (.list a)} {U : Shp (.opt a)}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret p) ())
    (hout : Shp.Le (.opt a) Sl.2 U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.findB K l p)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.findB K l p) = true
  · exact sokPre_ret_findB_qFree hqf hK hl hp hout
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_mono hout (sokG_bind hl (sokG_findM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp)))

theorem sokPre_ret_anyB_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool}
    {Sl : Shp (.list a)}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret p) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.anyB K l p)) () := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.anyB K l p) = true
  · exact sokPre_ret_anyB_qFree hqf hK hl hp
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind hl (sokG_anyM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp))

theorem sokPre_ret_mapB_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {f : Expr _ (a :: Γ) b}
    {Sl : Shp (.list a)} {Uf : Shp b} {U : Shp (.list b)}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hf : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret f) Uf)
    (hout : Shp.Le (.list b) ((min K Sl.1 : ℕ), Uf) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.mapB K l f)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.mapB K l f) = true
  · exact sokPre_ret_mapB_qFree hqf hK hl hf hout
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_mono hout (sokG_bind hl (sokG_mapM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hf)))

theorem sokPre_op_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {ε : AEnv Γ}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    {Sa : Shp ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    {U : Shp ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o)}
    (ha : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret a) Sa)
    (hobl : e2ePreOpObl w ℓ o Sa)
    (hle : Shp.Le _ (e2eTblOpShp ℓ o Sa) U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (.op o a)) U := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512 p).trans (by decide)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  refine sokPre_mono hle ?_
  dsimp only [SOKPre, reSampC, liftC, liftE]
  by_cases ho : (tbl o).isSome = true
  · rw [dite_eq_left ho]
    have hnh : isNonHmacE2EOp o = true := by
      rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
      · simp [tbl, modelRawTbl, e2eRawTbl] at ho
      all_goals exact hobl
    exact sokG_bind ha (sokG_tabledOp MP hw64 hw192 hPt512 hcap8ℓ hcapFit ε o ho hnh Sa)
  · rw [dite_eq_right ho]
    by_cases hqf : qFree tbl (.op o a) = true
    · rw [guardQ, ite_eq_left hqf]
      obtain ⟨_, hqa⟩ := Bool.and_eq_true_iff.1 hqf
      refine sokG_ret fun ρ hF hS => ?_
      obtain ⟨fa, sa⟩ := sokPre_qFree_ret hqa ha hF hS
      rcases o with (p | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
      · obtain ⟨sout, hio⟩ := e2ePureHooksG_sound hw64 hw192 hPt768 p Sa (a.eval ρ) sa hobl.2
        exact ⟨⟨fa, valFitsW_of_satG _ _ _ hobl.1 sout,
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hobl.2⟩,
          sout⟩
      all_goals simp [tbl, modelRawTbl, e2eRawTbl] at ho
    · rw [guardQ, ite_eq_right hqf]
      exact sokG_bind ha
        (sokG_ret_qFree MP hw64 hw192 hPt768 (.cons Sa ε) (.op o (.var .zero))
          (by dsimp only [qFree]; cases h : (tbl o).isSome <;> [rfl; exact False.elim (ho h)])
          ⟨trivial, hobl⟩)

/-! ### 3.8 Step 2 Subprogram `SOKPre` Lemmas (Driver, Promotion, Freshness, & External SM) -/

theorem sokPre_e2e_letE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {body : E2EExprS ℓ MP (a :: Γ) b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sa)
    (hbody : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) body)) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.letE x body))) U :=
  sokPre_ret_letE hx hbody

theorem sokPre_e2e_ite {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : E2EExprS ℓ MP Γ .bool}
    {t f : E2EExprS ℓ MP Γ a}
    {U : Shp (liftTy (Pt := Pt) a)}
    (hc : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) c)) ())
    (ht : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) t)) U)
    (hf : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) f)) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.ite c t f))) U :=
  sokPre_ret_ite hc ht hf

theorem sokPre_e2e_caseOpt {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.opt a)}
    {n : E2EExprS ℓ MP Γ b}
    {s : E2EExprS ℓ MP (a :: Γ) b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x))
      (show Shp (.opt (liftTy (Pt := Pt) a)) from Sa))
    (hn : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) n)) U)
    (hs : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) s)) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.caseOpt x n s))) U :=
  sokPre_ret_caseOpt hx hn hs

theorem sokPre_e2e_caseSum {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b d : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.sum a b)}
    {l : E2EExprS ℓ MP (a :: Γ) d}
    {r : E2EExprS ℓ MP (b :: Γ) d}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    {U : Shp (liftTy (Pt := Pt) d)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) (Sa, Sb))
    (hl : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (.ret (liftE2EExpr (Pt := Pt) l)) U)
    (hr : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (b :: Γ)) (.cons Sb ε)
      (.ret (liftE2EExpr (Pt := Pt) r)) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.caseSum x l r))) U :=
  sokPre_ret_caseSum hx hl hr

theorem sokPre_e2e_pair {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {y : E2EExprS ℓ MP Γ b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sa)
    (hy : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) y)) Sb) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.pair x y))) (Sa, Sb) :=
  sokPre_ret_pair hx hy

theorem sokPre_e2e_inl {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sa) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.inl (u := b) x))) (Sa, Sb) :=
  sokPre_ret_inl hx

theorem sokPre_e2e_inr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {y : E2EExprS ℓ MP Γ b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    (hy : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) y)) Sb) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.inr (t := a) y))) (Sa, Sb) :=
  sokPre_ret_inr hy

theorem sokPre_e2e_not {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ .bool}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.not x))) () :=
  sokPre_ret_not hx

theorem sokPre_e2e_and {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) ())
    (hy : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) y)) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.and x y))) () :=
  sokPre_ret_and hx hy

theorem sokPre_e2e_or {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) ())
    (hy : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) y)) ()) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE x y))) () :=
  sokPre_e2e_not (sokPre_e2e_and (sokPre_e2e_not hx) (sokPre_e2e_not hy))

theorem sokPre_e2e_boolXorE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x y : E2EExprS ℓ MP Γ .bool}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) ())
    (hy : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) y)) ()) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.FreshnessSim.boolXorE x y))) () :=
  sokPre_e2e_ite hx (sokPre_e2e_not hy) hy

theorem sokPre_e2e_var_eq {w ℓ capS : ℕ} {Pt : Type} {inst : BitCodec Pt}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {v : Var Γ a}
    {U : Shp (liftTy (Pt := Pt) a)}
    (h : ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar v) = U) :
    @SOKPre Pt inst w ℓ capS MP hw0 _ _ ε (.ret (liftE2EExpr (Pt := Pt) (.var v))) U :=
  sokPre_proj_var h

theorem sokPre_e2e_fst {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.prod a b)}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) (Sa, Sb)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.fst x))) Sa :=
  sokPre_ret_fst hx

theorem sokPre_e2e_snd {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.prod a b)}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) (Sa, Sb)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.snd x))) Sb :=
  sokPre_ret_snd hx

theorem sokPre_e2e_anyB {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)}
    {p : E2EExprS ℓ MP (a :: Γ) .bool}
    {Sl : Shp (.list (liftTy (Pt := Pt) a))}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) l)) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) p)) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.anyB K l p))) () :=
  sokPre_ret_anyB_any hK hl hp

theorem sokPre_sess_bind {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ a}
    {k : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (hc : SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) c) Sa)
    (hk : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) k) U) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.bind c k)) U :=
  sokPre_bind hc hk

theorem sokPre_sess_ite {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : E2EExprS ℓ MP Γ .bool}
    {t f : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ a}
    {U : Shp (liftTy (Pt := Pt) a)}
    (hc : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) c)) ())
    (ht : SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) t) U)
    (hf : SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) f) U) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.ite c t f)) U :=
  sokPre_ite_any hc ht hf

theorem sokPre_sess_caseOpt {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.opt a)}
    {n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ b}
    {s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x))
      (show Shp (.opt (liftTy (Pt := Pt) a)) from Sa))
    (hn : SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) n) U)
    (hs : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) s) U) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.caseOpt x n s)) U :=
  sokPre_caseOpt_any hx hn hs

theorem sokPre_sess_caseSum {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b d : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ (.sum a b)}
    {l : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) d}
    {r : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (b :: Γ) d}
    {Sa : Shp (liftTy (Pt := Pt) a)} {Sb : Shp (liftTy (Pt := Pt) b)}
    {U : Shp (liftTy (Pt := Pt) d)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) (Sa, Sb))
    (hl : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sa ε)
      (liftSessionComp (Pt := Pt) l) U)
    (hr : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (b :: Γ)) (.cons Sb ε)
      (liftSessionComp (Pt := Pt) r) U) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.caseSum x l r)) U :=
  sokPre_caseSum_any hx hl hr

theorem sokPre_e2e_some {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {Sa : Shp (liftTy (Pt := Pt) a)}
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sa) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.some x)))
      (show Shp (.opt (liftTy (Pt := Pt) a)) from Sa) :=
  sokPre_ret_some hx

theorem sokPre_e2e_cons {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {x : E2EExprS ℓ MP Γ a}
    {xs : E2EExprS ℓ MP Γ (.list a)}
    {L L' : ℕ} {Uel Sel : Shp (liftTy (Pt := Pt) a)}
    (hFit : Fits w (L + 1)) (hL : L + 1 ≤ L')
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Uel)
    (hxs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) xs)) (L, Sel))
    (hax : Shp.Le (liftTy (Pt := Pt) a) Uel Sel) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.cons x xs))) (L', Sel) :=
  sokPre_ret_cons hFit hL hx hxs hax

theorem sokPre_e2e_findB {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)}
    {p : E2EExprS ℓ MP (a :: Γ) .bool}
    {Sl : Shp (.list (liftTy (Pt := Pt) a))}
    {U : Shp (.opt (liftTy (Pt := Pt) a))}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) l)) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) p)) ())
    (hout : Shp.Le (.opt (liftTy (Pt := Pt) a)) Sl.2 U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.findB K l p))) U :=
  sokPre_ret_findB_any hK hl hp hout

theorem sokPre_e2e_mapB {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)}
    {f : E2EExprS ℓ MP (a :: Γ) b}
    {Sl : Shp (.list (liftTy (Pt := Pt) a))} {Uf : Shp (liftTy (Pt := Pt) b)}
    {U : Shp (.list (liftTy (Pt := Pt) b))}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) l)) Sl)
    (hf : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (.ret (liftE2EExpr (Pt := Pt) f)) Uf)
    (hout : Shp.Le (.list (liftTy (Pt := Pt) b)) ((min K Sl.1 : ℕ), Uf) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) (.mapB K l f))) U :=
  sokPre_ret_mapB_any hK hl hf hout

theorem sokPre_sess_findM {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)}
    {p : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) .bool}
    {Sl : Shp (.list (liftTy (Pt := Pt) a))}
    {U : Shp (.opt (liftTy (Pt := Pt) a))}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) l)) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (liftSessionComp (Pt := Pt) p) ())
    (hout : Shp.Le (.opt (liftTy (Pt := Pt) a)) Sl.2 U) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.findM K l p)) U :=
  sokPre_findM_any hK hl hp hout

theorem sokPre_sess_anyM {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K : ℕ}
    {l : E2EExprS ℓ MP Γ (.list a)}
    {p : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) .bool}
    {Sl : Shp (.list (liftTy (Pt := Pt) a))}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) l)) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) (a :: Γ)) (.cons Sl.2 ε)
      (liftSessionComp (Pt := Pt) p) ()) :
    SOKPre w ℓ capS MP hw0 ε (liftSessionComp (Pt := Pt) (.anyM K l p)) () :=
  sokPre_anyM_any hK hl hp

theorem sokPre_listSnocE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} {K L L' : ℕ} {Sel : Shp (liftTy (Pt := Pt) a)}
    {xs : E2EExprS ℓ MP Γ (.list a)}
    {x : E2EExprS ℓ MP Γ a}
    (hK1 : Fits w (K + 1)) (h1 : Fits w 1) (hKL : min (K + 1) (L + 1) ≤ L')
    (hxs : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) xs)) (L, Sel))
    (hx : SOKPre w ℓ capS MP hw0 ε (.ret (liftE2EExpr (Pt := Pt) x)) Sel) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE K xs x)))
      (L', Sel) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE
  refine sokPre_ret_appendL (L₂ := 1) hK1 hKL hxs ?_
  refine sokPre_e2e_cons h1 le_rfl hx ?_ (le_refl _ Sel)
  exact sokPre_of_qFree_ret (e := liftE2EExpr (Pt := Pt) (.nil (t := a))) rfl fun _ _ _ =>
    ⟨trivial, le_rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩

@[expose] def extSmRShp (w ℓ capS : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (CryptoVerification.E2E.Costed.smRT (ℓ := ℓ)
        (CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ)))) :=
  (((capS / 9) / 32 + 1, capS),
   (((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ)))),
    (0, capS)))

abbrev pqxdhHk {Pt : Type} (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) :=
  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks ℓ (Pt := Pt)
    MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)

theorem aenv_get_zero {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Γ : List (Ty S₀)}
    (s : Shp a) (ε : AEnv Γ) :
    (AEnv.cons s ε).get (Var.zero : Var (a :: Γ) a) = s := rfl

theorem aenv_get_succ {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (s : Shp b) (ε : AEnv Γ) (v : Var Γ a) :
    (AEnv.cons s ε).get (Var.succ v : Var (b :: Γ) a) = ε.get v := rfl

meta def dsimpUsedDecls (decls : Array Lean.Name) (thms : Array Lean.Name := #[]) (rounds : Nat := 4) :
    Lean.Elab.Tactic.TacticM Unit := do
  for _ in [:rounds] do
    let mvar ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← mvar.getType)
    let used := tgt.getUsedConstantsAsSet
    let present := decls.filter (fun c => used.contains c)
    if present.isEmpty then break
    let mut st : Lean.Meta.SimpTheorems := {}
    for c in present do
      st ← st.addDeclToUnfold c
    for t in thms do
      st ← st.addConst t
    let ctx ← Lean.Meta.Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[st])
      (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
    let (some mvar', _) ← Lean.Meta.dsimpGoal mvar ctx | break
    if mvar' == mvar then break
    Lean.Elab.Tactic.replaceMainGoal [mvar']

meta def w1Decls : Array Lean.Name := #[``pqxdhHk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sBytes32C, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.E2EPqxdhHooks.pureOp, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.E2EPqxdhHooks.callPrim, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.E2EPqxdhHooks.sampBv256, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.E2EPqxdhHooks.sampBool, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface, ``Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface, ``Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, ``Computational.Proofs.E2E.Dsl.TablesHonest.e2eCurveOp, ``Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp, ``CryptoVerification.E2E.Costed.e2eCurveCheckOps, ``CryptoVerification.E2E.Costed.e2eSamplers, ``CryptoVerification.E2E.Costed.e2eSessionTargetIface, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCurveCheckOps, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSamplers, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EUnifBase.sort, ``_root_.ReductionDsl.unifSamplers, ``_root_.ReductionDsl.Samplers.sTy, ``_root_.ReductionDsl.Samplers.sDom, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.dom, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.cod, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.dom, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.cod, ``CryptoVerification.E2E.Costed.E2EPureOp.dom, ``CryptoVerification.E2E.Costed.E2EPureOp.cod, ``CryptoVerification.E2E.Costed.E2ECryptoOp.dom, ``CryptoVerification.E2E.Costed.E2ECryptoOp.cod, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet2, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eMap, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.letV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV2, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseOptV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.findMV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.anyMV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mapMV, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isNoneE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optEqByE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optPu32EqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optPb32EqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimBranches.natEqE, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, ``Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, ``Expr.v0, ``Expr.v1, ``Expr.v2, ``Expr.v3, ``Expr.v4, ``Expr.v5, ``Expr.v6]
meta def w1Thms : Array Lean.Name := #[``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, ``liftVar_zero, ``liftVar_succ, ``aenv_get_zero, ``aenv_get_succ]
meta def accDecls : Array Lean.Name := #[``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvRevSpks, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvSt, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvB, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.drvPaused, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miIdA, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miIdB, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miSpkCoins, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.miGs, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.imBobAccepted, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.imIkACorr, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR1, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR2, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR3, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR4, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR5, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR6, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR7, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR8, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR9, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR10, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR11, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.kqR12, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR6, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR7, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR8, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.krR9, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvBase, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvCorrPrins, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevSpks, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInsts, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvInstMeta, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvSt, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvB, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdA, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miIdB, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSpkCoins, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imIkACorr, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbBundles, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbOpks, ``Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbSends, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSecb, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stPrin, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stOpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSess, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stResp, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stUsedOpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stUsedNoOpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSeen, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stRo, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stAdv, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.peSec0, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.peIkPk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.peSecSign, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.peSignPk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.peCorr, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.beSpkSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.beSpkPk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.beSpkSig, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bePqSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bePqPk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bePqSig, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.beRev, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.oeSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.oePk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.oeCons, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndIkB, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkId, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkSig, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqId, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqSig, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrIkA, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrOpkId, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrKemCt, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieSid, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieHonPeer, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.iePeerIk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.iePeerSpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.iePeerOpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.iePeerPq, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieSpkHon, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieOpkHon, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.iePqHon, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieEkSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieFresh, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieReal, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieRand, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieHdr, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieTested, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ieRev, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reSid, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reIk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reSpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reOpk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.rePq, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reHdr, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reSendHon, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reReal, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reRand, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reTested, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.reRev, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accIkSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accSpkSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accOpkSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accPqSk, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accTp, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accRp, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.accHdr, ``Computational.Proofs.E2E.Dsl.FreshnessSim.gsB, ``Computational.Proofs.E2E.Dsl.FreshnessSim.gsWin]
meta def accThms : Array Lean.Name := #[``liftVar_zero, ``liftVar_succ, ``aenv_get_zero, ``aenv_get_succ]

elab "e2e_dsimp_walk1" : tactic => dsimpUsedDecls w1Decls w1Thms 6
elab "e2e_dsimp_acc" : tactic => dsimpUsedDecls accDecls accThms 14

theorem e2eOps_cod_pure (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (p : CryptoVerification.E2E.Costed.E2EPureOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inl p) = p.cod ℓ := rfl

theorem e2eOps_cod_curve (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inr (Sum.inl cc)) = .bool := by
  cases cc <;> rfl

theorem e2eOps_cod_crypto (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (c : CryptoVerification.E2E.Costed.E2ECryptoOp) :
    (e2eOps ℓ P C K decT encT).cod (Sum.inr (Sum.inr c)) = c.cod ℓ := rfl

theorem pnat_subtype_val (x : ℕ+) : Subtype.val x = (x : ℕ) := rfl
theorem pnat1536_val : ((1536 : ℕ+) : ℕ) = 1536 := rfl
theorem bits_32 : _root_.ReductionDsl.bits 32 = 6 := by decide
theorem bits_64 : _root_.ReductionDsl.bits 64 = 7 := by decide
theorem bits_96 : _root_.ReductionDsl.bits 96 = 7 := by decide
theorem bits_128 : _root_.ReductionDsl.bits 128 = 8 := by decide
theorem bits_160 : _root_.ReductionDsl.bits 160 = 8 := by decide
theorem bits_192 : _root_.ReductionDsl.bits 192 = 8 := by decide
theorem bits_256 : _root_.ReductionDsl.bits 256 = 9 := by decide
theorem bits_1536 : _root_.ReductionDsl.bits 1536 = 11 := by decide
theorem bits_1568 : _root_.ReductionDsl.bits 1568 = 11 := by decide
theorem bits_3168 : _root_.ReductionDsl.bits 3168 = 12 := by decide
theorem decide_ghostJoin17 : decide (2 ^ 17 / 288 ≤ 10999 ∧ 2 ^ 17 ≤ 3168001) = true := by decide

theorem shpLe_unit {S₀ : _root_.ReductionDsl.Sig} {x y : Shp (.unit : Ty S₀)} :
    Shp.Le .unit x y := trivial

theorem shpLe_bool {S₀ : _root_.ReductionDsl.Sig} {x y : Shp (.bool : Ty S₀)} :
    Shp.Le .bool x y := trivial

theorem shpLe_prod_mk {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀}
    {sa₁ sa₂ : Shp a} {sb₁ sb₂ : Shp b}
    (ha : Shp.Le a sa₁ sa₂) (hb : Shp.Le b sb₁ sb₂) :
    Shp.Le (.prod a b) (sa₁, sb₁) (sa₂, sb₂) := ⟨ha, hb⟩

theorem shpLe_sum_mk {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀}
    {sa₁ sa₂ : Shp a} {sb₁ sb₂ : Shp b}
    (ha : Shp.Le a sa₁ sa₂) (hb : Shp.Le b sb₁ sb₂) :
    Shp.Le (.sum a b) (sa₁, sb₁) (sa₂, sb₂) := ⟨ha, hb⟩

theorem shpLe_opt {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {sa₁ sa₂ : Shp a}
    (ha : Shp.Le a sa₁ sa₂) : Shp.Le (.opt a) sa₁ sa₂ := ha

theorem shpLe_list_mk {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀}
    {l₁ l₂ : ℕ} {sa₁ sa₂ : Shp a}
    (hl : l₁ ≤ l₂) (ha : Shp.Le a sa₁ sa₂) :
    Shp.Le (.list a) (l₁, sa₁) (l₂, sa₂) := ⟨hl, ha⟩

theorem shpLe_tbl {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {sa₁ sa₂ : Shp a}
    (ha : Shp.Le a sa₁ sa₂) : Shp.Le (.tbl a) sa₁ sa₂ := ha

theorem shpLe_nat {S₀ : _root_.ReductionDsl.Sig} {a b : ℕ} (h : a ≤ b) :
    Shp.Le (S := S₀) .nat a b := h

theorem shpLe_max_mk {S₀ : _root_.ReductionDsl.Sig} :
    ∀ {t : Ty S₀} {a b c : Shp t},
      Shp.Le t a c → Shp.Le t b c → Shp.Le t (Shp.max t a b) c := by
  intro t
  induction t with
  | unit => intro _ _ _ _ _; exact trivial
  | bool => intro _ _ _ _ _; exact trivial
  | nat => intro _ _ _ ha hb; exact max_le ha hb
  | base _ =>
      intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact ⟨max_le ha1 hb1, max_le ha2 hb2⟩
  | opt _ ih => intro _ _ _ ha hb; exact ih ha hb
  | tbl _ ih => intro _ _ _ ha hb; exact ih ha hb
  | prod _ _ ih1 ih2 =>
      intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact ⟨ih1 ha1 hb1, ih2 ha2 hb2⟩
  | sum _ _ ih1 ih2 =>
      intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact ⟨ih1 ha1 hb1, ih2 ha2 hb2⟩
  | list _ ih =>
      intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact ⟨max_le ha1 hb1, ih ha2 hb2⟩

theorem wireTightBaseShp_mono {ℓ b₁ b₂ : ℕ} {Pt : Type}
    (s : _root_.ReductionDsl.AtomicSort) (h : b₁ ≤ b₂) :
    Shp.Le (S := atomicSig ℓ Pt) (.base s) (wireTightBaseShp ℓ b₁ s) (wireTightBaseShp ℓ b₂ s) := by
  cases s <;> dsimp only [wireTightBaseShp, Shp.Le]
  all_goals first
    | exact ⟨le_rfl, le_rfl⟩
    | exact ⟨h, h⟩
    | exact ⟨Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right h)) 1, h⟩

theorem wireTightShp_mono {ℓ n₁ n₂ l₁ l₂ b₁ b₂ : ℕ} {Pt : Type}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hb : b₁ ≤ b₂) :
    ∀ (t : Ty (atomicSig ℓ Pt)),
      Shp.Le t (wireTightShp ℓ n₁ l₁ b₁ t) (wireTightShp ℓ n₂ l₂ b₂ t)
  | .unit | .bool => trivial
  | .nat => hn
  | .base s => wireTightBaseShp_mono s hb
  | .prod a c => ⟨wireTightShp_mono hn hl hb a, wireTightShp_mono hn hl hb c⟩
  | .sum a c => ⟨wireTightShp_mono hn hl hb a, wireTightShp_mono hn hl hb c⟩
  | .opt a => wireTightShp_mono hn hl hb a
  | .list a => ⟨hl, wireTightShp_mono hn hl hb a⟩
  | .tbl a => wireTightShp_mono hn hl hb a

elab "e2e_pnat_simp" : tactic => do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let used := tgt.getUsedConstantsAsSet
  if !(used.contains ``PNat || used.contains ``Subtype.val || used.contains ``PNat.val) then return
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    try simp only [pnat_subtype_val, pnat1536_val,
    pnat_add_val,
    pnat1_val,
    pnat2_val,
    pnat3_val,
    pnat4_val,
    pnat8_val,
    pnat10_val,
    pnat12_val,
    pnat16_val,
    pnat24_val,
    pnat28_val,
    pnat32_val,
    pnat33_val,
    pnat35_val,
    pnat36_val,
    pnat48_val,
    pnat64_val,
    pnat65_val,
    pnat66_val,
    pnat80_val,
    pnat96_val,
    pnat97_val,
    pnat128_val,
    pnat160_val,
    pnat192_val,
    pnat256_val,
    pnat512_val,
    pnat960_val,
    pnat1024_val,
    pnat1088_val,
    pnat1120_val,
    pnat1184_val,
    pnat1568_val,
    pnat2048_val,
    pnat2080_val,
    pnat2400_val,
    pnat3168_val]))

macro "e2e_dsimp_walk" : tactic => `(tactic| (
  try dsimp only [liftSessionComp, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6];
  e2e_dsimp_acc;
  e2e_dsimp_walk1;
  try simp only [
    e2eOps_cod_pure, e2eOps_cod_curve, e2eOps_cod_crypto,
    aExprLin_sumLeft?, aExprLin_sumRight?, aExprLin_optSumLeft?, aExprLin_optSumRight?,
    aExprLin_optZipE,
    aExprShp_sumLeft?, aExprShp_sumRight?, aExprShp_optSumLeft?, aExprShp_optSumRight?,
    aExprShp_optZipE,
    liftVar_zero, liftVar_succ];
  try dsimp only [
    aCompSessLin, aCompSessShp, aCompCoinLin, aCompCoinShp,
    aExprLin, aExprShp, smpShpE2ERaw, ansShpSessE2ERaw, smpLinOk,
    e2eCurveOpShp, e2eCryptoOpShp,
    e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo, e2ePureOpIoOf,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
  try exact trivial;
  try (
    try simp only [
      aExprLin_sumLeft?, aExprLin_sumRight?, aExprLin_optSumLeft?, aExprLin_optSumRight?,
      aExprLin_optZipE,
      aExprShp_sumLeft?, aExprShp_sumRight?, aExprShp_optSumLeft?, aExprShp_optSumRight?,
      aExprShp_optZipE,
      e2ePureHooksG_eq_fast, outerPureHooks_eq_fast,
      shp_max_zero_left, shp_max_zero_right, shp_max_opt_zero_left, shp_max_opt_zero_right];
    try dsimp only [aExprShp, aExprLin, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo, e2ePureOpIoOf,
      fastE2EPureHooksG, fastOuterPureHooks, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ])))

meta def tdefDecls : Array Lean.Name := #[``CryptoGames.SM.posTy, ``Computational.Proofs.E2E.Dsl.M2Interfaces.e2eRecTy, ``Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy, ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBundleEntryTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorOpkEntryTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy, ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy, ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy, ``Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy, ``Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemCoinsT, ``Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemSentEntryT, ``Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemTrackT, ``Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy, ``CryptoVerification.E2E.Costed.drKeyT, ``CryptoVerification.E2E.Costed.bundleT, ``CryptoVerification.E2E.Costed.hdrT, ``CryptoVerification.E2E.Costed.sidT, ``CryptoVerification.E2E.Costed.keyIndQT, ``CryptoVerification.E2E.Costed.keyIndRT, ``CryptoVerification.E2E.Costed.smQT, ``CryptoVerification.E2E.Costed.smRT, ``CryptoVerification.E2E.Costed.recvResultT, ``CryptoVerification.E2E.Costed.prefixCtxT, ``CryptoVerification.E2E.Costed.signalHdrT, ``CryptoVerification.E2E.Costed.signalParsedT, ``CryptoVerification.E2E.Costed.ghostPartsT, ``CryptoVerification.E2E.Costed.drSenderChainT, ``CryptoVerification.E2E.Costed.drRecvChainT, ``CryptoVerification.E2E.Costed.spqrParamsT, ``CryptoVerification.E2E.Costed.spqrVnT, ``CryptoVerification.E2E.Costed.spqrPrevEntryT, ``CryptoVerification.E2E.Costed.spqrDirT, ``CryptoVerification.E2E.Costed.spqrEpochLinkT, ``CryptoVerification.E2E.Costed.spqrChainT, ``CryptoVerification.E2E.Costed.spqrStatePartsT, ``_root_.ReductionDsl.drKeyT, ``_root_.ReductionDsl.bundleT, ``_root_.ReductionDsl.hdrT, ``_root_.ReductionDsl.sidT, ``_root_.ReductionDsl.keyIndQT, ``_root_.ReductionDsl.keyIndRT, ``_root_.ReductionDsl.smQT, ``_root_.ReductionDsl.smRT, ``_root_.ReductionDsl.recvResultT, ``_root_.ReductionDsl.prefixCtxT, ``_root_.ReductionDsl.signalHdrT, ``_root_.ReductionDsl.signalParsedT, ``_root_.ReductionDsl.ghostPartsT, ``_root_.ReductionDsl.drSenderChainT, ``_root_.ReductionDsl.drRecvChainT, ``_root_.ReductionDsl.spqrParamsT, ``_root_.ReductionDsl.spqrVnT, ``_root_.ReductionDsl.spqrPrevEntryT, ``_root_.ReductionDsl.spqrDirT, ``_root_.ReductionDsl.spqrEpochLinkT, ``_root_.ReductionDsl.spqrChainT, ``_root_.ReductionDsl.spqrStatePartsT, ``Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.dom, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.cod, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.dom, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.cod, ``CryptoVerification.E2E.Costed.E2EPureOp.dom, ``CryptoVerification.E2E.Costed.E2EPureOp.cod, ``CryptoVerification.E2E.Costed.E2ECryptoOp.dom, ``CryptoVerification.E2E.Costed.E2ECryptoOp.cod, ``CryptoVerification.E2E.Costed.B, ``CryptoVerification.E2E.Costed.PB, ``CryptoVerification.E2E.Costed.PU32, ``CryptoVerification.E2E.Costed.U8, ``CryptoVerification.E2E.Costed.U32, ``CryptoVerification.E2E.Costed.U64, ``CryptoVerification.E2E.Costed.BV128, ``CryptoVerification.E2E.Costed.BV256, ``CryptoVerification.E2E.Costed.BV512, ``CryptoVerification.E2E.Costed.FinT, ``CryptoVerification.E2E.Costed.IdKey, ``CryptoVerification.E2E.Costed.PK, ``CryptoVerification.E2E.Costed.PlainT, ``CryptoVerification.E2E.Costed.BinStT, ``CryptoVerification.E2E.Costed.GhostStT, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PB, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PU32, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U8, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U32, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U64, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV128, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV256, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.IdKey, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PK, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PlainT, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BinStT, ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT, ``_root_.ReductionDsl.B, ``_root_.ReductionDsl.PB, ``_root_.ReductionDsl.PU32, ``_root_.ReductionDsl.U8, ``_root_.ReductionDsl.U32, ``_root_.ReductionDsl.U64, ``_root_.ReductionDsl.BV128, ``_root_.ReductionDsl.BV256, ``_root_.ReductionDsl.BV512, ``_root_.ReductionDsl.IdKey, ``_root_.ReductionDsl.PK, ``_root_.ReductionDsl.FinT, ``_root_.ReductionDsl.PlainT, ``_root_.ReductionDsl.BinStT, ``_root_.ReductionDsl.GhostStT, ``_root_.ReductionDsl.PtT, ``liftTy, ``liftCtx, ``Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, ``Shp]
elab "e2e_dsimp_type_defs" : tactic => dsimpUsedDecls tdefDecls #[] 6

meta def contDecls : Array Lean.Name := #[
  ``prefixStepShp, ``drvStepShp, ``mirStepShp, ``sessHStepShp,
  ``stStepShp, ``instElStepShp, ``gsStepShp, ``kiRespShp, ``extSmRShp, ``prefixPauseShp,
  ``mirSendElShp, ``prinEntryStepShp, ``initEntryStepShp, ``respEntryStepShp]
elab "e2e_dsimp_containers" : tactic => dsimpUsedDecls contDecls accThms 4

macro "e2e_dsimp_shapes1" : tactic => `(tactic| (
  try dsimp only [
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpIo, e2ePureOpIoOf, e2ePureIoLin,
    e2eCurveOpShp, e2eCryptoOpShp];
  try simp only [cost_pbytesEq, cost_pbytesCat, cost_bytesEq, cost_bytesCat,
    cost_bytesLtOp, cost_pbytesWiden, cost_bytesWiden, cost_pbytesTakeK, cost_bytesTakeK,
    e2ePureHooksG_eq_fast, outerPureHooks_eq_fast, sessPureShp_finVal];
  e2e_dsimp_containers;
  e2e_dsimp_type_defs;
  try dsimp only [
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    wireTightShp, wireTightBaseShp,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
  e2e_pnat_simp))

theorem div_lt_mul_add_pos (a k : ℕ) (hk : 0 < k) : a < k * (a / k) + k := by
  have := Nat.div_add_mod a k
  have := Nat.mod_lt a hk
  omega

theorem instElStepShp_mono {S : Setup} {ℓ u u' : ℕ} {Pt : Type} (hu : u ≤ u') :
    Shp.Le (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ))
      (instElStepShp S ℓ u Pt) (instElStepShp S ℓ u' Pt) := by
  dsimp only [instElStepShp]
  exact ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨le_rfl, le_rfl⟩,
    ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, gsStepShp_mono hu⟩⟩⟩⟩⟩

elab "elim_large_divs" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic1 fun mvarId => do
    let rec findInnerDiv (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
      let child := match e with
        | .app f x => (findInnerDiv f).orElse fun _ => findInnerDiv x
        | .letE _ t v b _ =>
            (findInnerDiv t).orElse fun _ => (findInnerDiv v).orElse fun _ => findInnerDiv b
        | _ => none
      match child with
      | some res => some res
      | none =>
        match e.getAppFnArgs with
        | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``Nat.div, #[a, b]) =>
          match b.nat? with
          | some k => if k ≥ 8 then some (a, k) else none
          | none => none
        | _ => none
    let mut g := mvarId
    for _ in [:64] do
      let tgt ← Lean.instantiateMVars (← g.getType)
      match findInnerDiv tgt with
      | none => return g
      | some (a, k) =>
        let kExpr ← Lean.Meta.mkNumeral (Lean.mkConst ``Nat) k
        let km1Expr ← Lean.Meta.mkNumeral (Lean.mkConst ``Nat) (k - 1)
        let hkPrf ← Lean.Meta.mkAppM ``Nat.zero_lt_succ #[km1Expr]
        let prf ← Lean.Meta.mkAppM ``Nat.mul_div_le #[a, kExpr]
        let prop ← Lean.Meta.inferType prf
        g ← g.assert `h_mul_div prop prf
        let prf2 ← Lean.Meta.mkAppM ``div_lt_mul_add_pos #[a, kExpr, hkPrf]
        let prop2 ← Lean.Meta.inferType prf2
        g ← g.assert `h_div_upper prop2 prf2
        let divExpr ← Lean.Meta.mkAppM ``HDiv.hDiv #[a, kExpr]
        let (_, g1) ← g.generalize #[{ expr := divExpr, xName? := some `q_div }]
        let (_, g2) ← g1.intro1P
        g := g2
    return g

elab "fast_shp_refl" : tactic => do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  match tgt.getAppFnArgs with
  | (``Shp.Le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else if s1.isAppOf ``Shp.zero then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact shp_zero_le _ _))
    else if (s2.hasExprMVar || s1.hasExprMVar) &&
        (← Lean.Meta.withReducible (Lean.Meta.isDefEq s1 s2)) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else if s1.isAppOf ``wireTightShp && s2.isAppOf ``wireTightShp &&
        s1.getAppArgs.size == 6 && s2.getAppArgs.size == 6 &&
        s1.getAppArgs[5]! == s2.getAppArgs[5]! then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine wireTightShp_mono ?_ ?_ ?_ _ <;> omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``wireTightBaseShp && s2.isAppOf ``wireTightBaseShp &&
        s1.getAppArgs.size == 3 && s2.getAppArgs.size == 3 &&
        s1.getAppArgs[2]! == s2.getAppArgs[2]! then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine wireTightBaseShp_mono _ ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``drvStepShp && s2.isAppOf ``drvStepShp then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine drvStepShp_mono _ _ _ _ _ ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``gsStepShp && s2.isAppOf ``gsStepShp then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine gsStepShp_mono ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``instElStepShp && s2.isAppOf ``instElStepShp then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine instElStepShp_mono ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``stStepShp && s2.isAppOf ``stStepShp then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine stStepShp_mono _ _ _ _ ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if s1.isAppOf ``sessHStepShp && s2.isAppOf ``sessHStepShp then
      let saved ← Lean.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| (refine sessHStepShp_mono ?_; omega)))
      catch e =>
        saved.restore
        throw e
    else if (s2.hasExprMVar || s1.hasExprMVar) &&
        (s1.getAppFn == s2.getAppFn || s2.isAppOf ``Prod.mk || s1.isAppOf ``Prod.mk) &&
        (← Lean.Meta.isDefEq s1 s2) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact le_refl _ _))
    else
      Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"
  | (``LE.le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else if s1.nat? == some 0 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.zero_le _))
    else if (s2.hasExprMVar || s1.hasExprMVar) &&
        (← Lean.Meta.withReducible (Lean.Meta.isDefEq s1 s2)) then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else
      Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"
  | _ =>
    Lean.Meta.throwTacticEx `fast_shp_refl (← Lean.Elab.Tactic.getMainGoal) "no match"

elab "fast_shp_step" : tactic => do
  let tgt ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  if tgt.isAppOf ``True then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact trivial))
    return
  if tgt.isAppOf ``And then
    Lean.Elab.Tactic.evalTactic (← `(tactic| refine And.intro ?_ ?_))
    return
  match tgt.getAppFnArgs with
  | (``Shp.Le, #[_, t, s1, s2]) =>
    let saved ← Lean.saveState
    try
      Lean.Elab.Tactic.evalTactic (← `(tactic| fast_shp_refl))
      return
    catch _ =>
      saved.restore
    if s1.isAppOf ``Shp.max && s1.getAppArgs.size == 4 then
      let args := s1.getAppArgs
      let S0 := args[0]!
      let tm := args[1]!
      let a := args[2]!
      let b := args[3]!
      let mvarId ← Lean.Elab.Tactic.getMainGoal
      let g1 ← Lean.Meta.mkFreshExprMVar (Lean.mkApp4 (Lean.mkConst ``Shp.Le) S0 tm a s2)
      let g2 ← Lean.Meta.mkFreshExprMVar (Lean.mkApp4 (Lean.mkConst ``Shp.Le) S0 tm b s2)
      mvarId.assign (Lean.mkAppN (Lean.mkConst ``shpLe_max_mk) #[S0, tm, a, b, s2, g1, g2])
      Lean.Elab.Tactic.replaceMainGoal [g1.mvarId!, g2.mvarId!]
    else if t.isAppOf ``Ty.unit then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact shpLe_unit))
    else if t.isAppOf ``Ty.bool then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact shpLe_bool))
    else if t.isAppOf ``Ty.nat then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_nat ?_))
    else if t.isAppOf ``Ty.prod && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_prod_mk ?_ ?_))
    else if t.isAppOf ``Ty.sum && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_sum_mk ?_ ?_))
    else if t.isAppOf ``Ty.opt then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_opt ?_))
    else if t.isAppOf ``Ty.tbl then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_tbl ?_))
    else if t.isAppOf ``Ty.list && s1.isAppOf ``Prod.mk && s2.isAppOf ``Prod.mk then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine shpLe_list_mk ?_ ?_))
    else
      Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"
  | (``LE.le, #[_, _, s1, s2]) =>
    if s1 == s2 || s2.isMVar || s1.isMVar then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.le_refl _))
    else if s1.nat? == some 0 then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact Nat.zero_le _))
    else if s1.isAppOf ``Max.max then
      Lean.Elab.Tactic.evalTactic (← `(tactic| refine max_le ?_ ?_))
    else
      Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"
  | _ =>
    Lean.Meta.throwTacticEx `fast_shp_step (← Lean.Elab.Tactic.getMainGoal) "no step"

macro "e2e_proj_tac" : tactic => `(tactic| (
  try dsimp only [liftSessionComp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6];
  e2e_dsimp_acc;
  try dsimp only [liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr,
    liftVar_zero, liftVar_succ];
  refine sokPre_projExpr rfl
    (by dsimp only [projShp, projShp_var, projShp_fst, projShp_snd, projShp_pair, projShp_some,
          liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
        try fast_shp_refl;
        try (
          try dsimp only [prefixStepShp, drvStepShp, mirStepShp, sessHStepShp,
            Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
            Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
            Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
            liftTy, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort,
            Shp.Le, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ];
          (repeat' (first | fast_shp_step | exact Nat.min_le_min_left _ (Nat.le_succ _)));
          all_goals (
            e2e_dsimp_containers;
            try fast_shp_refl;
            try (
              e2e_dsimp_type_defs;
              try dsimp only [wireTightShp, wireTightBaseShp, liftTy,
                Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort, Shp, Shp.Le];
              (repeat' fast_shp_step);
              all_goals (e2e_pnat_simp; (first | (elim_large_divs; (try simp only [max_self, min_self, Nat.mul_add, Nat.add_mul, Nat.reduceMul, Nat.reduceAdd]); omega) | omega))))))))

meta def sh2Decls : Array Lean.Name := #[
  ``Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
  ``fastE2EPureHooksG, ``fastOuterPureHooks, ``fastOuterOpShp, ``isOuterPureExtra,
  ``Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
  ``Computational.Proofs.WordRAM.Session.OuterDFSimHooks.hdrConstShp,
  ``Computational.Proofs.WordRAM.Session.OuterDFSimHooks.spqrStatePartsConstShp,
  ``Computational.Proofs.WordRAM.Session.OuterDFSimHooks.outerPureExtraShp,
  ``Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
  ``Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
  ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
  ``Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE,
  ``genOpHooks, ``ofB, ``minLayBits, ``ofCapAndNat, ``ghostPartsShpOf,
  ``ofCapTight, ``e2eOpGuardCap, ``ghostJoinShpOk,
  ``natInputsLe, ``capsLinear, ``fitBLin, ``fitB,
  ``_root_.ReductionDsl.atomicPureOps,
  ``_root_.ReductionDsl.AtomicPureOp.dom,
  ``_root_.ReductionDsl.AtomicPureOp.cod,
  ``_root_.ReductionDsl.AtomicSpqrKemOp.cod,
  ``_root_.ReductionDsl.Ty.ioCap,
  ``atomicSig,
  ``PrefixHeadroom.linCap, ``PrefixHeadroom.ioLinCap,
  ``wireTightShp, ``wireTightBaseShp, ``tightenShp,
  ``Shp.Le, ``Shp.max, ``Shp.zero,
  ``_root_.ReductionDsl.B, ``_root_.ReductionDsl.PB, ``_root_.ReductionDsl.PU32,
  ``_root_.ReductionDsl.U8, ``_root_.ReductionDsl.U32, ``_root_.ReductionDsl.U64,
  ``_root_.ReductionDsl.BV128, ``_root_.ReductionDsl.BV256, ``_root_.ReductionDsl.BV512,
  ``_root_.ReductionDsl.IdKey, ``_root_.ReductionDsl.PK,
  ``_root_.ReductionDsl.FinT, ``_root_.ReductionDsl.PlainT, ``_root_.ReductionDsl.GhostStT,
  ``_root_.ReductionDsl.PtT, ``_root_.ReductionDsl.hdrT, ``_root_.ReductionDsl.spqrStatePartsT]
elab "e2e_dsimp_sh2_core" : tactic => dsimpUsedDecls sh2Decls accThms 6
macro "e2e_dsimp_shapes2" : tactic => `(tactic| (
  e2e_dsimp_sh2_core;
  try simp only [_root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef];
  e2e_pnat_simp;
  e2e_dsimp_sh2_core))

meta def outerContDecls : Array Lean.Name := #[
  ``kiRespShp, ``stStepShp, ``drvStepShp, ``mirStepShp, ``prefixStepShp,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy,
  ``CryptoVerification.E2E.Costed.keyIndRT, ``_root_.ReductionDsl.keyIndRT,
  ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy,
  ``Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
  ``liftTy, ``Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort]
elab "e2e_dsimp_outer_shp" : tactic => dsimpUsedDecls outerContDecls accThms 4

meta def recordDecls : Array Lean.Name := #[
  ``prinEntryStepShp, ``initEntryStepShp, ``respEntryStepShp, ``instElStepShp,
  ``mirSendElShp, ``kiRespShp, ``extSmRShp, ``stStepShp, ``drvStepShp, ``mirStepShp,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy,
  ``Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy,
  ``Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
  ``Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
  ``Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
  ``CryptoVerification.E2E.Costed.keyIndRT, ``_root_.ReductionDsl.keyIndRT,
  ``CryptoVerification.E2E.Costed.B, ``CryptoVerification.E2E.Costed.PB,
  ``CryptoVerification.E2E.Costed.PU32, ``CryptoVerification.E2E.Costed.U8,
  ``CryptoVerification.E2E.Costed.U32, ``CryptoVerification.E2E.Costed.U64,
  ``CryptoVerification.E2E.Costed.BV128, ``CryptoVerification.E2E.Costed.BV256,
  ``CryptoVerification.E2E.Costed.BV512, ``CryptoVerification.E2E.Costed.FinT,
  ``CryptoVerification.E2E.Costed.IdKey, ``CryptoVerification.E2E.Costed.PK,
  ``CryptoVerification.E2E.Costed.PlainT,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PB,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PU32,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U8,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U32,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U64,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV128,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV256,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.IdKey,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PK,
  ``Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PlainT,
  ``_root_.ReductionDsl.B, ``_root_.ReductionDsl.PB, ``_root_.ReductionDsl.PU32,
  ``_root_.ReductionDsl.U8, ``_root_.ReductionDsl.U32, ``_root_.ReductionDsl.U64,
  ``_root_.ReductionDsl.BV128, ``_root_.ReductionDsl.BV256, ``_root_.ReductionDsl.BV512,
  ``_root_.ReductionDsl.FinT, ``_root_.ReductionDsl.IdKey, ``_root_.ReductionDsl.PK,
  ``_root_.ReductionDsl.PlainT, ``_root_.ReductionDsl.PtT,
  ``wireTightShp, ``liftTy,
  ``Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort]
elab "e2e_dsimp_records" : tactic => dsimpUsedDecls recordDecls accThms 6

macro "e2e_lin_tail" : tactic => `(tactic| (
  try simp only [true_and, and_true];
  (repeat' fast_shp_step);
  all_goals (
    first
    | (dsimp only [PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]; omega)
    | (e2e_dsimp_outer_shp; dsimp only [PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]; omega)
    | (
      e2e_dsimp_shapes1;
      e2e_dsimp_shapes2;
      try simp only [
        _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.atomicIoCoef,
        _root_.ReductionDsl.AtomicSort.ioCap,
        bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
        SignalPqxdh.F_X25519,
        List.length_nil, List.length_cons, List.length_replicate,
        SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_recv_tot,
        SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot,
        SignalPqxdh.Setup.N_no_opk_tot];
      e2e_dsimp_containers;
      e2e_dsimp_sh2_core;
      e2e_dsimp_type_defs;
      e2e_pnat_simp;
      try simp only [Nat.zero_le, true_and, and_true,
        bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
        decide_ghostJoin17,
        Bool.false_eq_true, Bool.true_and, Bool.and_true,
        ite_self, ite_true, ite_false, max_self, min_self,
        Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLeDiff];
      (repeat' fast_shp_step);
      all_goals (first | (elim_large_divs; (try simp only [max_self, min_self, Nat.mul_add, Nat.add_mul, Nat.reduceMul, Nat.reduceAdd]); omega) | omega)))))

macro "e2e_lin_tac" : tactic => `(tactic| (e2e_dsimp_walk; e2e_lin_tail))

macro "e2e_shp_tail" : tactic => `(tactic| (
  (repeat' fast_shp_step);
  all_goals (
    e2e_dsimp_outer_shp;
    (repeat' (first | fast_shp_step | exact Nat.mul_le_mul_left 4 (by omega) | exact Nat.mul_le_mul_left 2 (by omega) | exact (Nat.min_le_right _ _).trans (by omega) | exact (Nat.min_le_left _ _).trans (by omega)));
    all_goals (
      e2e_dsimp_records;
      (repeat' (first | fast_shp_step | exact Nat.mul_le_mul_left 4 (by omega) | exact Nat.mul_le_mul_left 2 (by omega) | exact (Nat.min_le_right _ _).trans (by omega) | exact (Nat.min_le_left _ _).trans (by omega)));
      all_goals (
        try dsimp only [Shp.max, Shp.zero];
        (repeat' fast_shp_step);
        all_goals (
          e2e_dsimp_shapes1;
          e2e_dsimp_shapes2;
          try simp only [
            _root_.ReductionDsl.AtomicPureOp.cost,
            _root_.ReductionDsl.atomicIoCoef,
            _root_.ReductionDsl.AtomicSort.ioCap,
            bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
            SignalPqxdh.F_X25519,
            List.length_nil, List.length_cons, List.length_replicate,
            SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_recv_tot,
            SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot,
            SignalPqxdh.Setup.N_no_opk_tot];
          e2e_dsimp_containers;
          e2e_dsimp_sh2_core;
          e2e_dsimp_type_defs;
          e2e_pnat_simp;
          try simp only [Nat.zero_le, true_and, and_true,
            bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256, bits_1536, bits_1568, bits_3168,
            decide_ghostJoin17,
            Bool.false_eq_true, Bool.true_and, Bool.and_true,
            ite_self, ite_true, ite_false, max_self, min_self,
            Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub,
            Nat.reduceLeDiff, max_le_iff, le_min_iff, Nat.add_le_add_iff_right];
          (repeat' fast_shp_step);
          all_goals (
            try refine Nat.div_le_div_right ?_;
            first | (elim_large_divs; (try simp only [max_self, min_self, Nat.mul_add, Nat.add_mul, Nat.reduceMul, Nat.reduceAdd]); omega) | omega)))))))

macro "e2e_shp_tac" : tactic => `(tactic| (e2e_dsimp_walk; e2e_shp_tail))

/-- Unfold standard PQXDH DSL let/case/any/find/ext combinators. -/
macro "e2e_dsl_dsimp" : tactic => `(tactic|
  dsimp only [
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eMap,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.letV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseOptV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.anyMV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.findMV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk])

macro "sok_ext_dsimp" : tactic => `(tactic|
  dsimp only [
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ])

/-- Reusable closer for `ε.get (liftVar (Ext.wk ...)) = ...` given hypothesis `h`. -/
macro "sok_hst_of " h:term : tactic => `(tactic| (
  try dsimp only [
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
    liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]
  exact $h))

private theorem sokPre_initV1BraidStE2EE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} :
    SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initV1BraidStE2EE isAlice (.var .zero)))
      (7737, 2 ^ 21) := by
  have hBytesNil : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (ε' : AEnv Δ),
      SOKPre w ℓ capS MP H.hw0 ε'
        (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.bytesLit 32 []) .unit))
        (7737, 2 ^ 21) := fun ε' => by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ?_
    · dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
        _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum,
        aExprPre, e2ePreOpObl, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
        _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
        _root_.ReductionDsl.B, Caps, List.length_nil]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, true_and]
      exact ⟨H.fits_const (by decide), H.fits_opIo (by
        dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
          CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
    · dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
        _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum,
        aExprPre, e2eTblOpShp, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp, tightenShp,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
        _root_.ReductionDsl.B, Shp.Le, List.length_nil]
      simp only [pnat32_val, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
      omega
  have hu8 : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.u8Lit 1#8) .unit))
      (1, 8) := by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ⟨le_rfl, le_rfl⟩
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, aExprPre, e2ePreOpObl, e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
      _root_.ReductionDsl.U8, Caps]
    simp only [true_and]
    exact ⟨H.fits_const (by decide), H.fits_opIo (by
      dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
        CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
  have hu32 : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.u32Lit (if isAlice then 0#32 else 1#32)) .unit))
      (1, 32) := by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ⟨le_rfl, le_rfl⟩
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, aExprPre, e2ePreOpObl, e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
      _root_.ReductionDsl.U32, Caps]
    simp only [true_and]
    exact ⟨H.fits_const (by decide), H.fits_opIo (by
      dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
        CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
  have hbv : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        .bv256ToBytes32 (.var .zero)))
      (2, 577) := by
    refine sokPre_op_any (Sa := (1, 256)) MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
      (.inl (.inl .bv256ToBytes32)) (sokPre_var MP H.hw0 _ .zero) ?_ ?_
    · dsimp only [_root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
        e2ePreOpObl, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
        _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
        _root_.ReductionDsl.B, _root_.ReductionDsl.BV256, Caps]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
      exact ⟨H.fits_const (by decide), H.fits_opIo (by
        dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
          CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
    · dsimp only [_root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
        e2eTblOpShp, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp, tightenShp,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
        _root_.ReductionDsl.B, Shp.Le]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
      omega
  have hNeg : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (.snd (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2eSpqrE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        .spqrNegotiateInit
        (.pair (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.u8Lit 1#8) .unit)
          (.pair (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
              (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
              .bv256ToBytes32 (.var .zero)))))))
      (show Shp (.opt (.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))) from (7737, 2 ^ 21)) := by
    refine sokPre_ret_snd (Ua := ()) ?_
    refine sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
      (.inr (.inr (.inr (.inl .spqrNegotiateInit))))
      (sokPre_ret_pair hu8 (sokPre_ret_pair hu32 hbv)) rfl ?_
    dsimp only [e2eTblOpShp, ofCapTight, tightenShp, e2eOpGuardCap, _root_.ReductionDsl.atomicE2EOps,
      _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.atomicSymOps,
      _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.atomicSpqrKemOps,
      _root_.ReductionDsl.AtomicSpqrKemOp.cod, _root_.ReductionDsl.B, Shp.Le]
    simp only [pnat32_val, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, true_and]
    omega
  have hMaxIdem : Shp.Le (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)
      (Shp.max (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (7737, 2 ^ 21) (7737, 2 ^ 21))
      (7737, 2 ^ 21) := ⟨max_le le_rfl le_rfl, max_le le_rfl le_rfl⟩
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initV1BraidStE2EE
  exact sokPre_mono hMaxIdem
    (sokPre_ret_caseOpt hNeg (hBytesNil _)
      (sokPre_mono hMaxIdem
        (sokPre_ret_caseOpt (sokPre_var MP H.hw0 _ .zero)
          (hBytesNil _) (sokPre_var MP H.hw0 _ .zero))))

theorem sokPre_initKemFailSessionTrackE2EE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt))}
    (hpqr : SOKPre w ℓ capS MP H.hw0 ε (.ret pqrKeyE) (1, 256)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE pqrKeyE))
      (sessHStepShp ℓ u Pt) := by
  have hnil : ∀ (t : Ty (atomicSig ℓ Pt)) (U : Shp (.list t)),
      SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
        (.ret (.nil (t := t))) U := fun t U =>
    sokPre_of_qFree_ret (e := .nil (t := t)) rfl fun _ _ _ =>
      ⟨trivial, Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  have hu64 : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.u64Lit 1#64) .unit))
      (1, 64) := by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ⟨le_rfl, le_rfl⟩
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, aExprPre, e2ePreOpObl,
      e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
      _root_.ReductionDsl.U64, Caps]
    simp only [true_and]
    exact ⟨H.fits_const (by decide), H.fits_opIo (by
      dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
        CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
  have ht0 : SOKPre w ℓ capS MP H.hw0 (.cons (t := BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) ε)
      (.ret (.tconst (.nat 0))) (show Shp (.tbl .nat) from 2 * u + 2 ^ 32) :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .tconst (.nat 0))
      (H.fits_const (by decide)) (Nat.zero_le _)
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemTrackE2EE
  dsimp only [sessHStepShp]
  refine sokPre_ret_pair (sokPre_ret_letE hpqr ?_)
    (sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
      (e := .nil) trivial ⟨Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩, trivial⟩)
  exact sokPre_ret_pair hu64
    (sokPre_ret_pair
      (sokPre_ret_inl (sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
        (e := .unit) trivial trivial))
      (sokPre_ret_pair
        (sokPre_ret_pair
          (sokPre_initV1BraidStE2EE MP H hcap8ℓ hcapFit true)
          (sokPre_initV1BraidStE2EE MP H hcap8ℓ hcapFit false))
        (sokPre_ret_pair (hnil _ _)
          (sokPre_ret_pair (sokPre_ret_pair ht0 ht0)
            (sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
              (e := .none) trivial (shp_zero_le _ _))))))

theorem sokPre_emptyDrvStateHaltedE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ}
    {bE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret bE) ()) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.emptyDrvStateHaltedE (S := S) bE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) 0) := by
  have hnil : ∀ (t : Ty (atomicSig ℓ Pt)) (U : Shp (.list t)),
      SOKPre w ℓ capS MP H.hw0 ε (.ret (.nil (t := t))) U := fun t U =>
    sokPre_of_qFree_ret (e := .nil (t := t)) rfl fun _ _ _ =>
      ⟨trivial, Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  have hfls : SOKPre w ℓ capS MP H.hw0 ε (.ret (.bool false)) () :=
    sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (e := .bool false) trivial trivial
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.emptyDrvStateHaltedE
  exact sokPre_ret_pair
    (sokPre_ret_pair (hnil _ _) (sokPre_ret_pair (hnil _ _) (sokPre_ret_pair (hnil _ _) (hnil _ _))))
    (sokPre_ret_pair (hnil _ _)
      (sokPre_ret_pair (sokPre_ret_pair (hnil _ _) (hnil _ _))
        (sokPre_ret_pair (hnil _ _)
          (sokPre_ret_pair (hnil _ _)
            (sokPre_ret_pair
              (sokPre_ret_pair hfls
                (sokPre_ret_pair (hnil _ _)
                  (sokPre_ret_pair (hnil _ _)
                    (sokPre_ret_pair (hnil _ _)
                      (sokPre_ret_pair (hnil _ _)
                        (sokPre_ret_pair (hnil _ _)
                          (sokPre_ret_pair (hnil _ _)
                            (sokPre_ret_pair (hnil _ _)
                              (sokPre_ret_pair (hnil _ _)
                                (sokPre_ret_pair (hnil _ _) (hnil _ _)))))))))))
              (sokPre_ret_pair hb hfls))))))

theorem sokPre_drvSetBitHaltedE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    {bE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret bE) ()) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE σE bE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) := by
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE
  refine sokPre_lift1Expr (sokPre_ret_pair hσ hb) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit
    (by unfold Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetBitE; e2e_lin_tac)
    (by unfold Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetBitE; e2e_dsimp_walk; dsimp only [drvStepShp]; exact le_refl _ _)

theorem sokPre_defaultPrefixCtxHaltedE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.defaultPrefixCtxHaltedE
        (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ)))
      ((2, 256), ((2, 256), (1, 256))) := by
  have hPbNil : SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.pbytesLit 32 []) .unit))
      (1, 289) := by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ?_
    · dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
        _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum, aExprPre, e2ePreOpObl, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
        _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
        _root_.ReductionDsl.PB, Caps, List.length_nil]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, true_and]
      exact ⟨H.fits_const (by decide), H.fits_opIo (by
        dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
          CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
    · dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
        _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum, aExprPre, e2eTblOpShp, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp, tightenShp,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
        _root_.ReductionDsl.PB, Shp.Le, List.length_nil]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
      omega
  have hZeroId : SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        .idKeyOfPbytes
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE (.pbytesLit 32 []) .unit)))
      (2, 256) := by
    refine sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (.inl (.inl .idKeyOfPbytes)) hPbNil ?_ ?_
    · dsimp only [e2ePreOpObl, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
        _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
        _root_.ReductionDsl.PB, _root_.ReductionDsl.IdKey, Caps]
      simp only [pnat32_val, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd]
      exact ⟨H.fits_const (by decide), H.fits_opIo (by
        dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
          CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
    · dsimp only [e2eTblOpShp, e2ePureHooksG]
      simp only [outerPureHooks_opShp_eq_fast]
      dsimp only [fastOuterOpShp, isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride, genOpHooks, ofB,
        tightenShp, fitB, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
        _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.PB, _root_.ReductionDsl.IdKey,
        Shp.Le]
      exact ⟨le_rfl, le_rfl⟩
  have hBv0 : SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.bv256Lit 0#256) .unit))
      (1, 256) := by
    refine sokPre_of_aExprPre MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit ?_ ⟨le_rfl, le_rfl⟩
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.e2ePureE,
      _root_.ReductionDsl.atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, aExprPre, e2ePreOpObl, e2ePureHooksG]
    simp only [outerPureHooks_opShp_eq_fast, outerPureHooks_opIo_eq]
    dsimp only [fastOuterOpShp, isOuterPureExtra,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, genOpHooks, ofB, tightenShp, fitB,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
      _root_.ReductionDsl.BV256, Caps]
    simp only [true_and]
    exact ⟨H.fits_const (by decide), H.fits_opIo (by
      dsimp only [PrefixHeadroom.ioLinCap, sessionIOBound, sessionGameAnsBound,
        CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)⟩
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.defaultPrefixCtxHaltedE
  exact sokPre_ret_pair hZeroId (sokPre_ret_pair hZeroId hBv0)

theorem sokPre_snocAtomicE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {K L L' : ℕ} {Sel : Shp τ}
    {xsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ)}
    {xE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ τ}
    (hK1 : Fits w (K + 1)) (hKL : min (K + 1) (L + 1) ≤ L')
    (hxs : SOKPre w ℓ capS MP H.hw0 ε (.ret xsE) (L, Sel))
    (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret xE) Sel) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE K xsE xE))
      (L', Sel) := by
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE
  refine sokPre_ret_appendL (L₂ := 1) hK1 hKL hxs ?_
  refine sokPre_ret_cons (H.fits_const (by decide)) le_rfl hx ?_ (le_refl τ Sel)
  exact sokPre_of_qFree_ret (e := .nil (t := τ)) rfl fun _ _ _ =>
    ⟨trivial, le_rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
