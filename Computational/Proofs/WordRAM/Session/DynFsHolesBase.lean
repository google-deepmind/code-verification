/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl, SampQTbl, TEmbed, liftC, liftE, and withOpQ appear in exported bridge signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compNodes appears in exported transfer and wrapper signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and ExtCodeC appear in exported transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import exactX appears in exported transfer and wrapper signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import ExtCode and exprExtra appear in exported wrapper signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in exported liftReC_elimDynComp_transfers signature
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import GsuppFiniteAll appears in exported transfer signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, ValFitsW, ansGuard, gsupp, wireCoins, wireEval, and wireSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampC, reSampI, and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.ElimDynTransferEval  -- proof-setup: allow-public-import maxLIdsC appears in exported maxLIdsC_reSampC_eq signature
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import dropSamplePtC, fig8ToSessOps, inlOpsC, inlOpsE, isSamplePt, liftSessBaseRed, noSamp, reSampEC, sessBaseIface, sessReSampFn, withAtomicSmp, and withBaseSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC appears in exported wireEval and transfer signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported elimDynRed_simPkg_phases_transfer signature
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase

/-!
# Shared Dynamic `elimDyn` Lift, `tagFwd` Bridge, & Phase-Wrapper Infrastructure (`Session/DynFsHolesBase`)

**Not trusted.** Shared foundation extracted from `Fig8DynFsAuthHoles`, `OuterDFDynFsHoles`, and
`AutoSessBankedQDom`:

* `§1` `inlOpsExtE` / `inlOpsExtC` / `inlOpsExtRed` and `fig8ToSessOps` commutation across
  `elimDyn` / `instDyn`.
* `§2` Extended `.pt` sampler commutation (`extPtSampFn`, `reSampStbl`, `toLiftF`, `tagFwd`,
  `ansLiftF`, `liftPtEC'`) bridging `reSampC f (dropSamplePtC d hd)` to `toLiftF`.
* `§3` Unified `wireEval_liftReC_elimDynComp_eq` and `liftReC_elimDynComp_transfers`.
* `§4` Phase wrappers (`wrapInit`, `wrapHdl`, `wrapFin`), their `compNodes`/`cost`/`wireEval`/
  `compFitsW`/`exactX` transfer lemmas, generic `elimDynRed_liftReC_phases_gen`, and
  `elimDynRed_simPkg_phases_transfer`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var
  atomicFig8Ops atomicSamplers atomicSessionOps atomicSig)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynFsHolesBase

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv dynExtOps dynInTy elimDynComp
  elimDynExpr elimDynRed instDynComp instDynExpr instDynRed noLIdsC noLIdsE pureOpLiftFig8
  pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compNodes_renameM exactX_le_of_compXB exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtC_cost
  fig8ToSessOps inlOpsC inlOpsE inlOpsRed isSamplePt liftSessBaseRed noSamp noSamplePt_liftC
  ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)

/-! ## §1. `inlOpsExtE` / `inlOpsExtC` / `inlOpsExtRed` & `fig8ToSessOps` Commutation -/

section InlOpsExt

variable {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)}

/-- Lifts `dynExtOps O₁` expressions into `dynExtOps (Ops.sum O₁ O₂)` by tagging base ops with `.inl`. -/
@[expose] def inlOpsExtE : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O₁) Γ t → Expr (dynExtOps (Ops.sum O₁ O₂)) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .none => .none
  | _, _, .nil => .nil
  | _, _, .add a b => .add (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .sub a b => .sub (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .mulK k a => .mulK k (inlOpsExtE a)
  | _, _, .divK k a => .divK k (inlOpsExtE a)
  | _, _, .modK k a => .modK k (inlOpsExtE a)
  | _, _, .lt a b => .lt (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .eqN a b => .eqN (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .not a => .not (inlOpsExtE a)
  | _, _, .and a b => .and (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .ite c a b => .ite (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .pair a b => .pair (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .fst a => .fst (inlOpsExtE a)
  | _, _, .snd a => .snd (inlOpsExtE a)
  | _, _, .inl a => .inl (inlOpsExtE a)
  | _, _, .inr a => .inr (inlOpsExtE a)
  | _, _, .some a => .some (inlOpsExtE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtE n) (inlOpsExtE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtE l) (inlOpsExtE r)
  | _, _, .letE e b => .letE (inlOpsExtE e) (inlOpsExtE b)
  | _, _, .op (Sum.inl o) a =>
      @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inl (Sum.inl o)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.idKey isB)) a =>
      @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.idKey isB)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.lIds66 odd)) a =>
      @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.lIds66 odd)) (inlOpsExtE a)
  | _, _, .cons x l => .cons (inlOpsExtE x) (inlOpsExtE l)
  | _, _, .len l => .len (inlOpsExtE l)
  | _, _, .take n l => .take (inlOpsExtE n) (inlOpsExtE l)
  | _, _, .appendL K a b => .appendL K (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .findB K l p => .findB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .anyB K l p => .anyB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .mapB K l f => .mapB K (inlOpsExtE l) (inlOpsExtE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtE f)
  | _, _, .tconst a => .tconst (inlOpsExtE a)
  | _, _, .tget m i => .tget (inlOpsExtE m) (inlOpsExtE i)
  | _, _, .tset m i a => .tset (inlOpsExtE m) (inlOpsExtE i) (inlOpsExtE a)

/-- Lifts `dynExtOps O₁` computations into `dynExtOps (Ops.sum O₁ O₂)`. -/
@[expose] def inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O₁) I Γ t → Comp (dynExtOps (Ops.sum O₁ O₂)) I Γ t
  | _, _, .ret e => .ret (inlOpsExtE e)
  | _, _, .bind c k => .bind (inlOpsExtC c) (inlOpsExtC k)
  | _, _, .ite b c d => .ite (inlOpsExtE b) (inlOpsExtC c) (inlOpsExtC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtC n) (inlOpsExtC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtC l) (inlOpsExtC r)
  | _, _, .sample s e => .sample s (inlOpsExtE e)
  | _, _, .query g e => .query g (inlOpsExtE e)
  | _, _, .iter n e body => .iter n (inlOpsExtE e) (inlOpsExtC body)
  | _, _, .findM K l p => .findM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .anyM K l p => .anyM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .mapM K l f => .mapM K (inlOpsExtE l) (inlOpsExtC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsExtE l) (inlOpsExtC p) (inlOpsExtE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtC f)

/-- Lifts a `dynExtOps O₁` costed reduction into `dynExtOps (Ops.sum O₁ O₂)`. -/
@[expose] def inlOpsExtRed {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O₁) I G Cd rIn aIn aOut out) :
    CostedReduction (dynExtOps (Ops.sum O₁ O₂)) I G Cd rIn aIn aOut out :=
  ⟨R.σ, inlOpsExtC R.init, inlOpsExtC R.handle, inlOpsExtC R.finish⟩

/-- `inlOpsExtE` preserves `noLIdsE`. -/
theorem noLIdsE_inlOpsExtE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O₁) Γ t) : noLIdsE (inlOpsExtE (O₂ := O₂) e) = noLIdsE e := by
  induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> first | exact ih | rfl
  | _ => simp only [inlOpsExtE, noLIdsE, *]

/-- `inlOpsExtC` preserves `noLIdsC`. -/
theorem noLIdsC_inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O₁) I Γ t) :
    noLIdsC (inlOpsExtC (O₂ := O₂) c) = noLIdsC c := by
  induction c <;> simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE, *]

/-- `inlOpsE` commutes with variable renaming `Expr.renameM`. -/
theorem inlOpsE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  induction e generalizing Δ with
  | op o _ iha => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (iha ξ)
  | _ => simp only [Expr.renameM, inlOpsE, *]

/-- `inlOpsC` commutes with variable renaming `Comp.renameM`. -/
theorem inlOpsC_renameM {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, inlOpsE_renameM, *]

end InlOpsExt

section Fig8ExtToSessExt

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}

local notation "O_spqr" => ReductionDsl.atomicSpqrKemOps ℓ Pt C K
local notation "O_ptc" => Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "LiftSess" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

/-- `inlOpsE ∘ inlOpsE` commutes with `elimDynExpr` from `atomicFig8Ops` to `atomicSessionOps`. -/
theorem fig8ToSess_elimDynExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t) :
    inlOpsE (O₂ := O_spqr) (inlOpsE (O₂ := O_ptc) (elimDynExpr LiftF8 e)) =
      elimDynExpr LiftSess (inlOpsExtE (inlOpsExtE e)) := by
  induction e with
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;> simp only [inlOpsExtE, elimDynExpr, inlOpsE, Bool.false_eq_true, ↓reduceIte, iha]
    · cases odd <;> (dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; rw [iha]; rfl)
  | _ => simp only [inlOpsExtE, elimDynExpr, inlOpsE, *]

/-- `inlOpsE ∘ inlOpsE` commutes with `instDynExpr` from `atomicFig8Ops` to `atomicSessionOps`. -/
theorem fig8ToSess_instDynExpr (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t) :
    inlOpsE (O₂ := O_spqr) (inlOpsE (O₂ := O_ptc) (instDynExpr LiftF8 idA idB e)) =
      instDynExpr LiftSess idA idB (inlOpsExtE (inlOpsExtE e)) := by
  induction e with
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
    · cases odd <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
  | _ => simp only [inlOpsExtE, instDynExpr, inlOpsE, *]

/-- `inlOpsC ∘ inlOpsC` commutes with `elimDynComp` from `atomicFig8Ops` to `atomicSessionOps`. -/
theorem fig8ToSess_elimDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) :
    inlOpsC (O₂ := O_spqr) (inlOpsC (O₂ := O_ptc) (elimDynComp LiftF8 c)) =
      elimDynComp LiftSess (inlOpsExtC (inlOpsExtC c)) := by
  induction c <;> simp only [inlOpsExtC, elimDynComp, inlOpsC, fig8ToSess_elimDynExpr, *]

/-- `inlOpsC ∘ inlOpsC` commutes with `instDynComp` from `atomicFig8Ops` to `atomicSessionOps`. -/
theorem fig8ToSess_instDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) :
    inlOpsC (O₂ := O_spqr) (inlOpsC (O₂ := O_ptc) (instDynComp LiftF8 idA idB c)) =
      instDynComp LiftSess idA idB (inlOpsExtC (inlOpsExtC c)) := by
  induction c <;> simp only [inlOpsExtC, instDynComp, inlOpsC, fig8ToSess_instDynExpr, *]

/-- `fig8ToSessOps` commutes with `elimDynRed`. -/
theorem fig8ToSessOps_elimDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (elimDynRed LiftF8 R) =
      elimDynRed LiftSess (inlOpsExtRed (O₂ := O_spqr) (inlOpsExtRed (O₂ := O_ptc) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, elimDynRed, inlOpsExtRed, inlOpsC, inlOpsE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [inlOpsC_renameM, fig8ToSess_elimDynComp]

/-- `fig8ToSessOps` commutes with `instDynRed`. -/
theorem fig8ToSessOps_instDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (instDynRed LiftF8 idA idB R) =
      instDynRed LiftSess idA idB (inlOpsExtRed (O₂ := O_spqr) (inlOpsExtRed (O₂ := O_ptc) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, instDynRed, inlOpsExtRed]
  simp only [fig8ToSess_instDynComp]

end Fig8ExtToSessExt

/-! ## §2. Extended `.pt` Sampler Commutation (`DropSamplePtBridge`) -/

section DropSamplePtBridge

/-- Extends a base-sampler resampling function `f` to `withAtomicSmp` by keeping `.pt` unchanged. -/
@[expose] def extPtSampFn {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'}
    (f : SampFn (withBaseSmp J)) : SampFn (withAtomicSmp I₀)
  | .bool, x => f .bool x
  | .index n, x => f (.index n) x
  | .base .bv128, x => f (.base .bv128) x
  | .base .bv256, x => f (.base .bv256) x
  | .base .bv512, x => f (.base .bv512) x
  | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

/-- Re-indexes a sampler query table along `reSampI I f`. -/
@[expose] def reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with
    | none => none
    | some sq => some { q := sq.q, dec := sq.dec }

/-- `reSampStbl` preserves `Option.isSome` on every sampler tag. -/
theorem isSome_reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') (s : I.smp.Samp) :
    (reSampStbl f stbl s).isSome = (stbl s).isSome := by
  dsimp only [reSampStbl]
  cases stbl s <;> rfl

section ToLiftF

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  (fPt : SampFn (withAtomicSmp I₀)) (Emb : TEmbed T T') (tbl : OpQTbl O T')
  (stbl : SampQTbl (withAtomicSmp I₀) T')

local notation "sSig" => atomicSig ℓ Pt
local notation "J_re" => withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)

/-- Transports a lifted computation from `withOpQ (withAtomicSmp I₀)` to
`withOpQ (reSampI (withAtomicSmp I₀) fPt)`. -/
@[expose] def toLiftF : {Γ : List (Ty sSig)} → {t : Ty sSig} →
    Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t → Comp O J_re Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (toLiftF c) (toLiftF k)
  | _, _, .ite b c d => .ite b (toLiftF c) (toLiftF d)
  | _, _, .caseOpt e n s => .caseOpt e (toLiftF n) (toLiftF s)
  | _, _, .caseSum e l r => .caseSum e (toLiftF l) (toLiftF r)
  | _, _, .sample s e => .sample (I := J_re) s e
  | _, _, .query qg e =>
      match qg with
      | Sum.inl g => .query (I := J_re) (Sum.inl g) e
      | Sum.inr (Sum.inl ⟨s, hs⟩) =>
          .query (I := J_re) (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl fPt stbl s).trans hs⟩)) e
      | Sum.inr (Sum.inr g) => .query (I := J_re) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e body => .iter n e (toLiftF body)
  | _, _, .findM K l p => .findM K l (toLiftF p)
  | _, _, .anyM K l p => .anyM K l (toLiftF p)
  | _, _, .mapM K l g => .mapM K l (toLiftF g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (toLiftF p) mk
  | _, _, .foldM K l z g => .foldM K l z (toLiftF g)

/-- `toLiftF` commutes with variable renaming `Comp.renameM`. -/
theorem toLiftF_renameM {Γ Δ : List (Ty sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty sSig} (d : Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t) :
    toLiftF fPt Emb tbl stbl (d.renameM ξ) = (toLiftF fPt Emb tbl stbl d).renameM ξ := by
  induction d generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query qg _ => rcases qg with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [Comp.renameM, toLiftF, *]

/-- `toLiftF` commutes with `liftE`. -/
theorem toLiftF_liftE {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr O Γ t) :
    toLiftF fPt Emb tbl stbl (liftE (withAtomicSmp I₀) Emb tbl stbl e) =
      liftE (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih =>
    dsimp only [liftE]
    split_ifs
    · dsimp only [toLiftF]
      rw [ih]
      rfl
    · unfold guardQ
      split_ifs <;> simp [toLiftF, ih]
  | _ =>
    dsimp only [liftE, guardQ]
    split_ifs <;> simp [toLiftF, Comp.wk1, Comp.wk2, toLiftF_renameM, *]

/-- `toLiftF` commutes with `liftC` and `reSampC`. -/
theorem toLiftF_liftC {Γ : List (Ty sSig)} {t : Ty sSig}
    (c : Comp O (withAtomicSmp I₀) Γ t) :
    toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl c) =
      liftC (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) (reSampC fPt c) := by
  induction c with
  | ret e => exact toLiftF_liftE fPt Emb tbl stbl e
  | bind _ _ ihc ihk => simp [reSampC, liftC, toLiftF, ihc, ihk]
  | sample s e =>
    dsimp only [reSampC, liftC, guardQ]
    have hq : @qFree _ O _ _ tbl _ ((reSampI (withAtomicSmp I₀) fPt).smp.sDom s) e = qFree tbl e := rfl
    have hsEq := isSome_reSampStbl fPt stbl s
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true (hsEq.trans hs)), hq]
      cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false hs),
        dite_eq_right_of_eq_false (eq_false (by rw [hsEq]; exact hs)), hq]
      cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
  | query g e =>
    dsimp only [reSampC, liftC, guardQ]
    have hq : @qFree _ O _ _ tbl _ ((reSampI (withAtomicSmp I₀) fPt).dom g) e = qFree tbl e := rfl
    rw [hq]
    cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
  | _ =>
    dsimp only [reSampC, liftC]
    split_ifs <;> simp [toLiftF, Comp.wk1, toLiftF_liftE, toLiftF_renameM, *]

/-- `toLiftF` preserves syntactic `Comp.cost`. -/
theorem cost_toLiftF_eq {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t) :
    (toLiftF fPt Emb tbl stbl d).cost = d.cost := by
  induction d with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [toLiftF, Comp.cost, *]

end ToLiftF

section TagFwd

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
  (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))

local notation "sSig" => atomicSig ℓ Pt
local notation "J_src" => withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
  (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)
local notation "J_dst" => reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f

/-- Tag map from `J_src.Tag` to `J_dst.Tag` adjusting the `isSome_reSampStbl` proof on sampler tags. -/
abbrev mapTagF : (J_src).Tag → (J_dst).Tag
  | .inl g => .inl g
  | .inr (.inl ⟨s, hs⟩) =>
      .inr (.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)
  | .inr (.inr g) => .inr (.inr g)

/-- Pullback of an answer predicate `Ans : AnsPred J_dst` along `mapTagF`. -/
@[expose] def ansLiftF (Ans : AnsPred J_dst) : AnsPred J_src
  | .inl g, x, y => Ans (.inl g) x y
  | .inr (.inl ⟨s, hs⟩), x, y => Ans (mapTagF f (.inr (.inl ⟨s, hs⟩))) x y
  | .inr (.inr g), x, y => Ans (.inr (.inr g)) x y

/-- Pullback of `ExtCodeC O J_dst` to `ExtCodeC O J_src` (with dummy `.pt` sample entries). -/
@[expose] def liftPtEC' (EC : ExtCodeC O J_dst) : ExtCodeC O J_src where
  ite := EC.ite
  iteLen := EC.iteLen
  iteReq := EC.iteReq
  caseOpt := EC.caseOpt
  caseOptLen := EC.caseOptLen
  caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum
  caseSumLen := EC.caseSumLen
  caseSumReq := EC.caseSumReq
  iter := EC.iter
  iterLen := EC.iterLen
  iterReq := EC.iterReq
  findM := EC.findM
  findMLen := EC.findMLen
  findMReq := EC.findMReq
  anyM := EC.anyM
  anyMLen := EC.anyMLen
  anyMReq := EC.anyMReq
  mapM := EC.mapM
  mapMLen := EC.mapMLen
  mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM
  consumeFirstMLen := EC.consumeFirstMLen
  consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM
  foldMLen := EC.foldMLen
  foldMReq := EC.foldMReq
  sample
    | .bool, ge, le => EC.sample .bool ge le
    | .index n, ge, le => EC.sample (.index n) ge le
    | .base .bv128, ge, le => EC.sample (.base .bv128) ge le
    | .base .bv256, ge, le => EC.sample (.base .bv256) ge le
    | .base .bv512, ge, le => EC.sample (.base .bv512) ge le
    | .base .pt, _, _ => fun _ _ _ => []
  sampleLen
    | .bool, le => EC.sampleLen .bool le
    | .index n, le => EC.sampleLen (.index n) le
    | .base .bv128, le => EC.sampleLen (.base .bv128) le
    | .base .bv256, le => EC.sampleLen (.base .bv256) le
    | .base .bv512, le => EC.sampleLen (.base .bv512) le
    | .base .pt, _ => 0
  sampleReq
    | .bool, re => EC.sampleReq .bool re
    | .index n, re => EC.sampleReq (.index n) re
    | .base .bv128, re => EC.sampleReq (.base .bv128) re
    | .base .bv256, re => EC.sampleReq (.base .bv256) re
    | .base .bv512, re => EC.sampleReq (.base .bv512) re
    | .base .pt, _ => 0
  sampX
    | .bool, x => EC.sampX .bool x
    | .index n, x => EC.sampX (.index n) x
    | .base .bv128, x => EC.sampX (.base .bv128) x
    | .base .bv256, x => EC.sampX (.base .bv256) x
    | .base .bv512, x => EC.sampX (.base .bv512) x
    | .base .pt, _ => 0
  query g ge le := EC.query (mapTagF f g) ge le
  queryLen g le := EC.queryLen (mapTagF f g) le
  queryReq g re := EC.queryReq (mapTagF f g) re
  queryX
    | .inl g, x => EC.queryX (.inl g) x
    | .inr (.inl ⟨s, hs⟩), x => EC.queryX (mapTagF f (.inr (.inl ⟨s, hs⟩))) x
    | .inr (.inr g), x => EC.queryX (.inr (.inr g)) x

/-- Query forwarding implementation from `unifSpec + wireSpec J_src` to `unifSpec + wireSpec J_dst`. -/
@[expose] def tagFwd : QueryImpl (unifSpec + wireSpec J_src) (OracleComp (unifSpec + wireSpec J_dst)) where
  toFun
  | .inl u => liftM ((unifSpec + wireSpec J_dst).query (.inl u))
  | .inr ⟨.inl g, x⟩ => liftM ((unifSpec + wireSpec J_dst).query (.inr ⟨.inl g, x⟩))
  | .inr ⟨.inr (.inl ⟨s, hs⟩), x⟩ =>
      liftM ((unifSpec + wireSpec J_dst).query
        (.inr ⟨.inr (.inl ⟨s, (isSome_reSampStbl _ stbl s).symm.trans hs⟩), x⟩))
  | .inr ⟨.inr (.inr g), x⟩ => liftM ((unifSpec + wireSpec J_dst).query (.inr ⟨.inr (.inr g), x⟩))

/-- One-step `simulateQ (tagFwd f)` reduction on a query-bind. -/
theorem simulateQ_tagFwd_bind {α : Type} (q : (unifSpec + wireSpec J_src).Domain)
    (mx : (unifSpec + wireSpec J_src).Range q → OracleComp (unifSpec + wireSpec J_src) α) :
    simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec J_src).query q) >>= mx) =
      tagFwd (O := O) f q >>= fun v => simulateQ (tagFwd (O := O) f) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

/-- `simulateQ (tagFwd f)` preserves oracle-computation support. -/
theorem support_tagFwd_eq {β : Type} (M : OracleComp (unifSpec + wireSpec J_src) β) :
    support (simulateQ (tagFwd (O := O) f) M) = support M := by
  have hmem : ∀ {ιQ : Type} {S : OracleSpec ιQ} (q₀ : S.Domain) (a : S.Range q₀),
      a ∈ support (liftM (OracleSpec.query q₀) : OracleComp S _) := fun _ a => by
    rw [support_liftM]
    exact ⟨a, rfl⟩
  induction M using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, support_pure]
  | query_bind q mx ih =>
    rw [simulateQ_tagFwd_bind]
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩ <;>
    · dsimp only [tagFwd]
      ext z
      rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, by apply hmem, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, by apply hmem, (ih a).symm ▸ ha⟩⟩

open Classical in
/-- `ansGuard` commutes with `simulateQ (tagFwd f)` via `ansLiftF`. -/
theorem ansGuard_tagFwd_run (Ans : AnsPred J_dst) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J_src) α) :
    (simulateQ (ansGuard J_dst Ans) (simulateQ (tagFwd (O := O) f) oa)).run =
      simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard J_src (ansLiftF f Ans)) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [OptionT.run_pure]
  | query_bind q mx ih =>
    have hite : ∀ (p q : Prop) [Decidable p] [Decidable q] (_ : p = q)
        (a : OracleComp (unifSpec + wireSpec J_dst) (Option α))
        (b : OracleComp (unifSpec + wireSpec J_src) (Option α)),
        a = simulateQ (tagFwd (O := O) f) b →
        (if p then a else pure none) = simulateQ (tagFwd (O := O) f) (if q then b else pure none) := by
      intro p _ _ _ h a b hab
      subst h
      by_cases hp : p <;> simp [hp, hab]
    have hL0 := congrArg (fun z => (simulateQ (ansGuard J_dst Ans) z).run) (simulateQ_tagFwd_bind f q mx)
    rcases q with u | ⟨g, x⟩
    · have hL := hL0.trans (run_simulateQ_ansGuard_inl Ans u _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
        (run_simulateQ_ansGuard_inl (ansLiftF f Ans) u mx)).trans (simulateQ_tagFwd_bind f (.inl u) _)
      exact hL.trans ((bind_congr ih).trans hR.symm)
    · have hR := (congrArg (simulateQ (tagFwd (O := O) f))
        (run_simulateQ_ansGuard_inr (ansLiftF f Ans) g x mx)).trans (simulateQ_tagFwd_bind f (.inr ⟨g, x⟩) _)
      rw [hL0, hR]
      rcases g with g | (⟨s, hs⟩ | g) <;>
      · dsimp only [tagFwd, ansLiftF]
        refine (run_simulateQ_ansGuard_inr Ans _ _ _).trans (bind_congr fun y => ?_)
        exact hite _ _ rfl _ _ (ih y)

/-- Guarded support `gsupp` commutes with `simulateQ (tagFwd f)` via `ansLiftF`. -/
theorem gsupp_tagFwd_eq (Ans : AnsPred J_dst) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J_src) α) :
    gsupp J_dst Ans (simulateQ (tagFwd (O := O) f) oa) = gsupp J_src (ansLiftF f Ans) oa := by
  dsimp only [gsupp]
  rw [ansGuard_tagFwd_run, support_tagFwd_eq]

/-- `ansLiftF` preserves `GsuppFiniteAll`. -/
theorem ansLiftF_finiteAll {Ans : AnsPred J_dst} (hfin : GsuppFiniteAll J_dst Ans) :
    GsuppFiniteAll J_src (ansLiftF f Ans) := fun {_} oa => by
  rw [← gsupp_tagFwd_eq f Ans oa]
  exact hfin (simulateQ (tagFwd (O := O) f) oa)

/-- `wireCoins` commutes with `tagFwd`. -/
theorem wireCoins_tagFwd {α : Type} (p : ProbComp α) :
    simulateQ (wireCoins J_dst) p = simulateQ (tagFwd (O := O) f) (simulateQ (wireCoins J_src) p) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

/-- `wireEval` of `reSampC f (dropSamplePtC d hd)` equals `simulateQ (tagFwd f)` of `wireEval (toLiftF ... d)`. -/
theorem wireEval_dropSamplePt_eq_tagFwd {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    wireEval (reSampC f (dropSamplePtC d hd)) ρ =
      simulateQ (tagFwd (O := O) f) (wireEval (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ) := by
  have hIter : ∀ {t : Ty sSig} (g₁ : t.denote → OracleComp (unifSpec + wireSpec J_dst) t.denote)
      (g₂ : t.denote → OracleComp (unifSpec + wireSpec J_src) t.denote),
      (∀ a, g₁ a = simulateQ (tagFwd (O := O) f) (g₂ a)) →
      ∀ n a, ReductionDsl.iterM g₁ n a = simulateQ (tagFwd (O := O) f) (ReductionDsl.iterM g₂ n a) := by
    intro _ g₁ g₂ hg n
    induction n with
    | zero => intro _; simp [ReductionDsl.iterM]
    | succ _ ih =>
      intro a
      simp only [ReductionDsl.iterM, hg a, simulateQ_bind]
      exact bind_congr ih
  have hFind : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.findML p₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.findML p₂ xs) := by
    intro _ p₁ p₂ hp xs
    induction xs with
    | nil => simp [ReductionDsl.findML]
    | cons x _ ih =>
      simp only [ReductionDsl.findML, hp x, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hAny : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.anyML p₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.anyML p₂ xs) := by
    intro _ p₁ p₂ hp xs
    induction xs with
    | nil => simp [ReductionDsl.anyML]
    | cons x _ ih =>
      simp only [ReductionDsl.anyML, hp x, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hMap : ∀ {t u : Ty sSig} (g₁ : t.denote → OracleComp _ u.denote) (g₂ : t.denote → OracleComp _ u.denote),
      (∀ x, g₁ x = simulateQ (tagFwd (O := O) f) (g₂ x)) →
      ∀ xs, ReductionDsl.mapML g₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.mapML g₂ xs) := by
    intro _ _ g₁ g₂ hg xs
    induction xs with
    | nil => simp [ReductionDsl.mapML]
    | cons x _ ih =>
      simp only [ReductionDsl.mapML, hg x, simulateQ_bind]
      exact bind_congr fun _ => by simp [ih]
  have hCfm : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool)
      (mk : t.denote → t.denote), (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.consumeFirstML p₁ mk xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.consumeFirstML p₂ mk xs) := by
    intro _ p₁ p₂ _ hp xs
    induction xs with
    | nil => simp [ReductionDsl.consumeFirstML]
    | cons x _ ih =>
      simp only [ReductionDsl.consumeFirstML, hp x, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hFold : ∀ {t u : Ty sSig} (g₁ : t.denote → u.denote → OracleComp _ u.denote)
      (g₂ : t.denote → u.denote → OracleComp _ u.denote),
      (∀ x acc, g₁ x acc = simulateQ (tagFwd (O := O) f) (g₂ x acc)) →
      ∀ xs z0, ReductionDsl.foldML g₁ z0 xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.foldML g₂ z0 xs) := by
    intro _ _ g₁ g₂ hg xs
    induction xs with
    | nil => intro _; simp [ReductionDsl.foldML]
    | cons x _ ih =>
      intro z0
      simp only [ReductionDsl.foldML, hg x z0, simulateQ_bind]
      exact bind_congr ih
  induction d with
  | ret _ => simp [dropSamplePtC, reSampC, toLiftF, wireEval]
  | query g e =>
    rcases g with g | (⟨s, hs⟩ | g)
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f) (Sum.inr ⟨Sum.inl g, e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f)
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl _ stbl s).trans hs⟩), e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f) (Sum.inr ⟨Sum.inr (Sum.inr g), e.eval ρ⟩)).symm
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact wireCoins_tagFwd f _ | exact nomatch hd
  | bind _ _ ihc ihk =>
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval, ihc _ ρ, simulateQ_bind]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e _ _ ihl ihr =>
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e _ ih => exact hIter _ _ (fun a => ih hd (.cons a ρ)) n (e.eval ρ)
  | findM K l _ ih => exact hFind _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ih => exact hAny _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ih => exact hMap _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ih =>
    exact hCfm _ _ (fun x => mk.eval (.cons x ρ)) (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ih =>
    exact hFold _ _ (fun x acc => ih hd (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

/-- `gsupp` equality on `iterM` across `dropSamplePtC` and `toLiftF`. -/
theorem gsupp_dropSamplePt_iter (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t : Ty sSig}
    (e : Expr O Γ t) (body : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (t :: Γ) t)
    (hd : noSamp isSamplePt body = true) (ρ : Env Γ) (j : ℕ) :
    gsupp J_dst Ans (ReductionDsl.iterM (fun a => wireEval (reSampC f (dropSamplePtC body hd)) (.cons a ρ)) j (e.eval ρ)) =
      gsupp J_src (ansLiftF f Ans) (ReductionDsl.iterM (fun a => wireEval (toLiftF _ Emb tbl stbl body) (.cons a ρ)) j (e.eval ρ)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.iter j e body) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval] at hw
  rw [hw, gsupp_tagFwd_eq f Ans]

/-- `gsupp` equality on `foldML` across `dropSamplePtC` and `toLiftF`. -/
theorem gsupp_dropSamplePt_fold (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t u : Ty sSig}
    (l : Expr O Γ t.list) (z : Expr O Γ u)
    (g : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (t :: u :: Γ) u)
    (hd : noSamp isSamplePt g = true) (ρ : Env Γ) (j : ℕ) :
    gsupp J_dst Ans (ReductionDsl.foldML (fun x acc => wireEval (reSampC f (dropSamplePtC g hd)) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp J_src (ansLiftF f Ans) (ReductionDsl.foldML (fun x acc => wireEval (toLiftF _ Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.foldM j (.take (.nat j) l) z g) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval, Expr.eval] at hw
  simp only [List.take_take, min_self] at hw
  rw [hw, gsupp_tagFwd_eq f Ans]

/-- `compFitsW` equivalence between `reSampC f (dropSamplePtC d hd)` and `toLiftF ... d`. -/
theorem compFitsW_dropSamplePt_iff_toLiftF {w : ℕ} (enc : (b : (sSig).Base) → (sSig).den b → List Bool)
    (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    compFitsW w enc Ans (reSampC f (dropSamplePtC d hd)) ρ ↔
      compFitsW w enc (ansLiftF f Ans) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  induction d with
  | ret _ => exact Iff.rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> exact Iff.rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch hd
  | bind c _ ihc ihk =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    rw [wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    exact and_congr (ihc _ ρ) (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk _ (.cons x ρ))
  | ite _ _ _ ihc ihd =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e _ _ ihl ihr =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter _ e body ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [gsupp_dropSamplePt_iter f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [ih hd]
  | foldM _ l z g ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [gsupp_dropSamplePt_fold f Ans l z g hd ρ, ih hd]

/-- `exactX` equality between `reSampC f (dropSamplePtC d hd)` and `toLiftF ... d`. -/
theorem exactX_dropSamplePt_eq_toLiftF (Ans : AnsPred J_dst) (E : ExtCode O) (EC : ExtCodeC O J_dst)
    {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    exactX Ans E EC (reSampC f (dropSamplePtC d hd)) ρ =
      exactX (ansLiftF f Ans) E (liftPtEC' f EC) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  induction d with
  | ret _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch hd
  | bind c _ ihc ihk =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    simp only [ihk]
  | ite _ _ _ ihc ihd =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Option.elim_none, Option.elim_some, ihn _ ρ, ihs]
  | caseSum e _ _ ihl ihr =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr, ihl, ihr]
  | iter _ e body ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [gsupp_dropSamplePt_iter f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [ih hd]
  | foldM _ l z g ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [gsupp_dropSamplePt_fold f Ans l z g hd ρ, ih hd]

/-- `compNodes` equality between `reSampC f (dropSamplePtC d hd)` and `toLiftF ... d`. -/
theorem compNodes_dropSamplePt_eq_toLiftF {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) :
    compNodes (reSampC f (dropSamplePtC d hd)) =
      compNodes (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) := by
  induction d with
  | ret _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch hd
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih hd]

end TagFwd

/-- `reSampC` preserves `maxLIdsC`. -/
theorem maxLIdsC_reSampC_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) :
    maxLIdsC (reSampC f c) = maxLIdsC c := by
  induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

end DropSamplePtBridge

/-! ## §3. Unified `liftReC` Transfers for `elimDynComp` (`noLIdsC = true`) -/

section LiftReElimDyn

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

/-- `wireEval` equality between `liftReC (elimDynComp ... c)` and `liftReC (instDynComp ... c)`. -/
theorem wireEval_liftReC_elimDynComp_eq
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) :
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c))
      (appendEnv ρ (.cons (idA, idB) .nil)) =
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)) ρ := by
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t :=
    reSampC fPt (inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
      (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c))
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))
  let hd_elim := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)))
  change wireEval (reSampC f (dropSamplePtC (J := J) d_elim hd_elim)) _ =
    wireEval (reSampC f (dropSamplePtC (J := J) d_inst hd_inst)) _
  rw [wireEval_dropSamplePt_eq_tagFwd f d_elim hd_elim _, wireEval_dropSamplePt_eq_tagFwd f d_inst hd_inst _]
  have hE : toLiftF fPt Emb tbl stbl d_elim = liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    dsimp only [d_elim, c_f]
    rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hI : toLiftF fPt Emb tbl stbl d_inst = liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    dsimp only [d_inst, c_f]
    rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  rw [hE, hI, wireEval_liftC_elimDynComp_eq emb I_f Emb tbl stbl_f (fun _ => rfl) idA idB c_f ρ]

/-- Bundled `wireEval`, `compFitsW`, `exactX`, `compNodes`, and `cost` transfers across
`liftReC (elimDynComp ... c)` when `noLIdsC c = true`. -/
theorem liftReC_elimDynComp_transfers (hWin : RAMWordWindow w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (hno : noLIdsC c = true) :
    let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let c_elim := liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c)
    let c_inst := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c)
    (∀ ρ : Env Γ, wireEval c_elim (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval c_inst ρ) ∧
    (∀ ρ : Env Γ, compFitsW w (aEnc ℓ Pt) Ans c_inst ρ →
      compFitsW w (aEnc ℓ Pt) Ans c_elim (appendEnv ρ (.cons (idA, idB) .nil))) ∧
    (∀ ρ : Env Γ, exactX Ans E_sess EC_re c_elim (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactX Ans E_sess EC_re c_inst ρ) ∧
    compNodes c_elim ≤ 9 * compNodes c_inst ∧
    c_elim.cost ≤ c_inst.cost := by
  intro LiftF f E_sess EC_re c_elim c_inst
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_sess := inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t := reSampC fPt c_sess
  have hmax0 : maxLIdsC c_f = 0 := by
    rw [maxLIdsC_reSampC_eq]
    apply maxLIdsC_eq_zero_of_noLIds
    rw [noLIdsC_inlOpsExtC, noLIdsC_inlOpsExtC]
    exact hno
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fun _ => rfl
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let hd_elim := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  have hElimEq : toLiftF fPt Emb tbl stbl d_elim = liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    dsimp only [d_elim, c_f, c_sess]
    rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hInstEq : toLiftF fPt Emb tbl stbl d_inst = liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    dsimp only [d_inst, c_f, c_sess]
    rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  have hc_elim : c_elim = reSampC f (dropSamplePtC (J := J) d_elim hd_elim) := rfl
  have hc_inst : c_inst = reSampC f (dropSamplePtC (J := J) d_inst hd_inst) := rfl
  refine ⟨wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB c, ?_, ?_, ?_, ?_⟩
  · intro ρ hfit
    rw [hc_inst, compFitsW_dropSamplePt_iff_toLiftF f (aEnc ℓ Pt) Ans d_inst hd_inst ρ, hInstEq] at hfit
    rw [hc_elim, compFitsW_dropSamplePt_iff_toLiftF f (aEnc ℓ Pt) Ans d_elim hd_elim _, hElimEq]
    exact compFitsW_liftC_elimDynComp emb hWin I_f Emb tbl stbl_f hTbl (ansLiftF f Ans) idA idB c_f ρ hfit
  · intro ρ
    rw [hc_elim, hc_inst, exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_elim hd_elim _,
      exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_inst hd_inst _, hElimEq, hInstEq]
    have hle := exactX_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl (ansLiftF f Ans)
      (ansLiftF_finiteAll f hfin) E_sess (liftPtEC' f EC_re) idA idB c_f ρ
    rwa [hmax0, Nat.mul_zero, Nat.add_zero] at hle
  · rw [hc_elim, hc_inst, compNodes_dropSamplePt_eq_toLiftF f d_elim hd_elim,
      compNodes_dropSamplePt_eq_toLiftF f d_inst hd_inst, hElimEq, hInstEq]
    exact compNodes_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
  · rw [hc_elim, hc_inst, cost_reSampC, cost_reSampC,
      dropSamplePtC_cost (J := J) d_elim hd_elim, dropSamplePtC_cost (J := J) d_inst hd_inst,
      ← cost_toLiftF_eq fPt Emb tbl stbl d_elim, ← cost_toLiftF_eq fPt Emb tbl stbl d_inst, hElimEq, hInstEq]
    have hle := cost_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
    rwa [hmax0, Nat.mul_zero, Nat.add_zero] at hle

end LiftReElimDyn

/-! ## §4. Phase Wrappers & Generic `elimDynRed` Phase Transfers -/

/-- `Expr.renameM` preserves `Expr.cost`. -/
theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {u : Ty S}
    (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (e : Expr O Γ u) : (e.renameM ξ).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

/-- `Comp.renameM` preserves `Comp.cost`. -/
theorem comp_renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (cm : Comp O I Γ u) :
    (cm.renameM ξ).cost = cm.cost := by
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

section WrapPhases

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

private theorem env_get_zero {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-- Dynamic-identity `init` phase wrapper threading `(idA, idB)` into the reduction state. -/
@[expose] def wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    Comp O J [dynInTy .unit] (Ty.prod .unit (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (c.renameM ren2) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

/-- Dynamic-identity `handle` phase wrapper threading `(idA, idB)` through the reduction state. -/
@[expose] def wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    Comp O J [Ty.prod σ (IdsT ℓ Pt), Q] (Ty.prod R (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (c.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

/-- Dynamic-identity `finish` phase wrapper unpacking `(idA, idB)` from the reduction state. -/
@[expose] def wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) : Comp O J [Ty.prod σ (IdsT ℓ Pt), .bool] .bool :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (c.renameM ren3)))

/-- `compNodes` bound for `wrapInit`. -/
theorem compNodes_wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    compNodes (wrapInit c) ≤ compNodes c + 32 := by
  dsimp only [wrapInit, dynInTy, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
  rw [compNodes_renameM]
  omega

/-- `compNodes` bound for `wrapHdl`. -/
theorem compNodes_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    compNodes (wrapHdl c) ≤ compNodes c + 32 := by
  dsimp only [wrapHdl, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
  rw [compNodes_renameM]
  omega

/-- `compNodes` bound for `wrapFin`. -/
theorem compNodes_wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    compNodes (wrapFin c) ≤ compNodes c + 32 := by
  dsimp only [wrapFin, compNodes, exprNodes, Expr.v0, Expr.v2]
  rw [compNodes_renameM]
  omega

/-- `Comp.cost` bound for `wrapInit`. -/
theorem cost_wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    (wrapInit c).cost ≤ c.cost + 32 := by
  dsimp only [wrapInit, dynInTy, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  rw [comp_renameM_cost]
  omega

/-- `Comp.cost` bound for `wrapHdl`. -/
theorem cost_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    (wrapHdl c).cost ≤ c.cost + 32 := by
  dsimp only [wrapHdl, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]
  rw [comp_renameM_cost]
  omega

/-- `Comp.cost` bound for `wrapFin`. -/
theorem cost_wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    (wrapFin c).cost ≤ c.cost + 32 := by
  dsimp only [wrapFin, Comp.cost, Expr.cost, Expr.v0, Expr.v2]
  rw [comp_renameM_cost]
  omega

/-- Environment lookup correspondence under `ren2`. -/
theorem ren2_get (idA idB : IdentityKey) (ρTail : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [.unit, IdsT ℓ Pt] u) :
    (Env.cons () (.cons (idA, idB) ρTail)).get (ren2 v) =
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | v⟩ <;> first | rfl | exact nomatch v

/-- Environment lookup correspondence under `ren3`. -/
theorem ren3_get {σ bTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (s₀ : σ.denote) (qv : bTy.denote) (ρTail : Env [Ty.prod σ (IdsT ℓ Pt), bTy])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [σ, bTy, IdsT ℓ Pt] u) :
    (Env.cons s₀ (.cons qv (.cons (idA, idB) ρTail))).get (ren3 v) =
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | ⟨_ | v⟩⟩ <;> first | rfl | exact nomatch v

/-- `wireEval` reduction for `wrapInit`. -/
theorem wireEval_wrapInit {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    wireEval (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapInit, wireEval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)]

/-- `wireEval` reduction for `wrapHdl`. -/
theorem wireEval_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    wireEval (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) =
      (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapHdl, wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)]

/-- `compFitsW` preservation across `wrapInit`. -/
theorem compFitsW_wrapInit {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ))
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) σ v.2) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) := by
  dsimp only [wrapInit, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨trivial, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren2 c (ren2_get idA idB _)).mpr hc, fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)] at hv
  exact ⟨⟨trivial, hOut v hv⟩, ⟨trivial, trivial, trivial⟩⟩

/-- `compFitsW` preservation across `wrapHdl`. -/
theorem compFitsW_wrapHdl {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote)
    (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀) (hqVal : ValFitsW w (aEnc ℓ Pt) Q qv)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) (Ty.prod R σ) v) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapHdl c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) := by
  dsimp only [wrapHdl, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨hqVal, trivial, fun _ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃
  cases mem_gsupp_pure hx₃
  refine ⟨hsVal, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ qv _)).mpr hc, fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)] at hv
  exact ⟨hOut v hv, ⟨trivial, trivial, trivial⟩⟩

/-- `compFitsW` preservation across `wrapFin`. -/
theorem compFitsW_wrapFin {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapFin c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) := by
  dsimp only [wrapFin, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨trivial, trivial, fun _ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃
  cases mem_gsupp_pure hx₃
  exact ⟨hsVal, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ b _)).mpr hc⟩

/-- `exactX` elimination for a zero-extra leading `.bind (.ret e) k`. -/
theorem exactX_bind_ret_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ a) (k : Comp O J (a :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactX Ans E EC (.bind (.ret e) k) ρ ≤ exactX Ans E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]
  rw [he, Nat.zero_add]
  refine nat_sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [wireEval] at hx
  cases mem_gsupp_pure hx
  exact le_rfl

/-- `exactX` elimination for a zero-extra trailing `.bind c (.ret e)`. -/
theorem exactX_bind_ret_tail_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (c : Comp O J Γ a) (e : Expr O (a :: Γ) u) (ρ : Env Γ) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX Ans E EC (.bind c (.ret e)) ρ ≤ exactX Ans E EC c ρ := by
  have hsup0 : sSup ((fun x => exprExtra E e (.cons x ρ)) '' gsupp J Ans (wireEval c ρ)) ≤ 0 :=
    nat_sSup_le fun _ ⟨x, _, h⟩ => h ▸ (he x).le
  dsimp only [exactX]
  omega

/-- `exactX` bound across `wrapInit`. -/
theorem exactX_wrapInit_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    exactX Ans E EC (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ≤
      exactX Ans E EC c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] := Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil
  refine (exactX_bind_ret_zero Ans E EC (.fst .v0) _ ρ0 rfl).trans
    ((exactX_bind_ret_zero Ans E EC (.snd .v1) _ _ rfl).trans ?_)
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren2 c (ren2_get idA idB ρ0)]

/-- `exactX` bound across `wrapHdl`. -/
theorem exactX_wrapHdl_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    exactX Ans E EC (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), Q] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans
    ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ qv ρ0)]

/-- `exactX` bound across `wrapFin`. -/
theorem exactX_wrapFin_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) :
    exactX Ans E EC (wrapFin c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), .bool] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans
    ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ b ρ0)]

end WrapPhases

section LiftRePhases

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRC" => liftReC C K Dh encPt encT decT lam I
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam

/-- Definitional phase-wise identification between `reSampR ∘ liftSessBaseRed ∘ fig8ToSessOps`
and `liftReC` for any game `G` and codec `Cd`. -/
theorem reSampR_phases_eq_gen (hw0 : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction aFig8Ops (withAtomicSmp I) G Cd rIn .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    R_re.init = lRC hw0 R₀.init ∧ R_re.handle = lRC hw0 R₀.handle ∧ R_re.finish = lRC hw0 R₀.finish :=
  ⟨rfl, rfl, rfl⟩

/-- Phase decomposition of `reSampR (liftSessBaseRed (fig8ToSessOps (elimDynRed LiftF8 R_ext)))`
into `wrapInit`, `wrapHdl`, and `wrapFin` around `liftReC (elimDynComp LiftF8 ...)`. -/
theorem elimDynRed_liftReC_phases_gen (hw0 : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    R_re.init = wrapInit (lRC hw0 (elimDynComp LiftF8 R_ext.init)) ∧
    R_re.handle = wrapHdl (lRC hw0 (elimDynComp LiftF8 R_ext.handle)) ∧
    R_re.finish = wrapFin (lRC hw0 (elimDynComp LiftF8 R_ext.finish)) := by
  intro R_re
  obtain ⟨hI, hH, hF⟩ := reSampR_phases_eq_gen (K := K) (decT := decT) hw0 (elimDynRed LiftF8 R_ext)
  refine ⟨?_, ?_, ?_⟩
  · rw [hI]
    dsimp only [elimDynRed, wrapInit]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]
    rfl
  · rw [hH]
    dsimp only [elimDynRed, wrapHdl]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]
    rfl
  · rw [hF]
    dsimp only [elimDynRed, wrapFin]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]
    rfl

/-- Syntactic phase-cost bounds (`+ 32` wrapper overhead) for `elimDynRed` under `liftReC`. -/
theorem elimDynRed_liftReC_cost_le_gen (hw0 : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    R_re.init.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.init)).cost + 32 ∧
    R_re.handle.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.handle)).cost + 32 ∧
    R_re.finish.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.finish)).cost + 32 := by
  intro R_re
  obtain ⟨hI, hH, hF⟩ := elimDynRed_liftReC_phases_gen (K := K) (decT := decT) hw0 R_ext
  exact ⟨hI ▸ cost_wrapInit _, hH ▸ cost_wrapHdl _, hF ▸ cost_wrapFin _⟩

/-- Shared dynamic-phase witness transfer for `NatCodecHolesRB` assembly (used by both `Fig8G` and
`Fig8DFG`): transports static `Reach`/`fits`/`exactX`/`outMatch` witnesses from `instDynRed` to the
wrapped dynamic phases `(R_init, R_hdl, R_fin)`. -/
theorem elimDynRed_simPkg_phases_transfer (hWin : RAMWordWindow w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {xI xS xF qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : G.Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn (pos_of_ramWordWindow hWin)))
      [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn (pos_of_ramWordWindow hWin)))
      [Ty.prod R_ext.σ (IdsT ℓ Pt), Cd.Q] (Ty.prod Cd.R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn (pos_of_ramWordWindow hWin)))
      [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh : let hw0 := pos_of_ramWordWindow hWin
      R_init = wrapInit (lRC hw0 (elimDynComp LiftF8 R_ext.init)) ∧
      R_hdl = wrapHdl (lRC hw0 (elimDynComp LiftF8 R_ext.handle)) ∧
      R_fin = wrapFin (lRC hw0 (elimDynComp LiftF8 R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (OutP : G.Domain → Cd.R.denote → Prop)
    (Reach : ℕ → R_ext.σ.denote → Prop)
    (hReachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hQinVal : ∀ tq, Q_in tq → ValFitsW w (aEnc ℓ Pt) Cd.Q (Cd.qenc tq))
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.init)) (.cons () .nil))
    (hFitsStep : ∀ k tq s, k < qFuel → Q_in tq → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R_ext.σ s → ValFitsW w (aEnc ℓ Pt) Cd.Q (Cd.qenc tq) →
      compFitsW w (aEnc ℓ Pt) Ans (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.handle)) (.cons s (.cons (Cd.qenc tq) .nil)))
    (hFitsFin : ∀ k s b, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s →
      compFitsW w (aEnc ℓ Pt) Ans (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.finish)) (.cons s (.cons b .nil)))
    (hXInit : let hw0 := pos_of_ramWordWindow hWin
      let E_s := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC (sReFn hw0) (sessBaseExtCodeC w hw0 qc)
      ∃ XI, CompXB Ans E_s EC_re (lRC hw0 (instDynComp LiftF8 idA idB R_ext.init)) XI ∧ XI (.cons () .nil) ≤ xI)
    (hXStep : let hw0 := pos_of_ramWordWindow hWin
      let E_s := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC (sReFn hw0) (sessBaseExtCodeC w hw0 qc)
      ∃ XS, CompXB Ans E_s EC_re (lRC hw0 (instDynComp LiftF8 idA idB R_ext.handle)) XS ∧
        ∀ k tq s, k < qFuel → Q_in tq → Reach (k + 1) s →
          ValFitsW w (aEnc ℓ Pt) R_ext.σ s → ValFitsW w (aEnc ℓ Pt) Cd.Q (Cd.qenc tq) →
          XS (.cons s (.cons (Cd.qenc tq) .nil)) ≤ xS)
    (hXFin : let hw0 := pos_of_ramWordWindow hWin
      let E_s := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC (sReFn hw0) (sessBaseExtCodeC w hw0 qc)
      ∃ XF, CompXB Ans E_s EC_re (lRC hw0 (instDynComp LiftF8 idA idB R_ext.finish)) XF ∧
        ∀ k s b, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s →
          XF (.cons s (.cons b .nil)) ≤ xF)
    (hReachInit : ∀ v ∈ gsupp _ Ans (wireEval (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.init)) (.cons () .nil)),
      Reach qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach (k + 1) s → ∀ tq, Q_in tq →
      ∀ v ∈ gsupp _ Ans (wireEval (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.handle)) (.cons s (.cons (Cd.qenc tq) .nil))),
        Reach k v.2)
    (hOutMatch : ∀ k tq s, k < qFuel → Q_in tq → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R_ext.σ s → ValFitsW w (aEnc ℓ Pt) Cd.Q (Cd.qenc tq) →
      ∀ v ∈ gsupp _ Ans (wireEval (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 idA idB R_ext.handle)) (.cons s (.cons (Cd.qenc tq) .nil))),
        OutP tq v.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sReFn hw0)
    let E_s := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC (sReFn hw0) (sessBaseExtCodeC w hw0 qc)
    let Reach_dyn : ℕ → (Ty.prod R_ext.σ (IdsT ℓ Pt)).denote → Prop := fun k s => Reach k s.1 ∧ s.2 = (idA, idB)
    ((lRC hw0 (elimDynComp LiftF8 R_ext.init)).cost ≤ (lRC hw0 (instDynComp LiftF8 idA idB R_ext.init)).cost ∧
     (lRC hw0 (elimDynComp LiftF8 R_ext.handle)).cost ≤ (lRC hw0 (instDynComp LiftF8 idA idB R_ext.handle)).cost ∧
     (lRC hw0 (elimDynComp LiftF8 R_ext.finish)).cost ≤ (lRC hw0 (instDynComp LiftF8 idA idB R_ext.finish)).cost) ∧
    (∃ XI, CompXB Ans E_s EC_re R_init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ xI) ∧
    (∃ XS, CompXB Ans E_s EC_re R_hdl XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons (Cd.qenc tq) .nil)) ≤ xS) ∧
    (∃ XF, CompXB Ans E_s EC_re R_fin XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
    compFitsW w (aEnc ℓ Pt) Ans R_init (.cons ((idA, idB), ()) .nil) ∧
    (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_hdl (.cons s (.cons (Cd.qenc tq) .nil))) ∧
    (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_fin (.cons s (.cons b .nil))) ∧
    (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_hdl (.cons s (.cons (Cd.qenc tq) .nil))), OutP tq v.1) ∧
    (∀ v ∈ gsupp J_re Ans (wireEval R_init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2) ∧
    (∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq →
      ∀ v ∈ gsupp J_re Ans (wireEval R_hdl (.cons s (.cons (Cd.qenc tq) .nil))), Reach_dyn k v.2) := by
  intro hw0 J_re E_s EC_re Reach_dyn
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  obtain ⟨hWI, hFI, hXI_le, _, hcI⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.init hNo.1
  obtain ⟨hWH, hFH, hXH_le, _, hcH⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.handle hNo.2.1
  obtain ⟨_, hFF, hXF_le, _, hcF⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.finish hNo.2.2
  obtain ⟨hPhI', hPhH', hPhF'⟩ := hPh
  let c_id_init := lRC hw0 (instDynComp LiftF8 idA idB R_ext.init)
  let c_id_hdl := lRC hw0 (instDynComp LiftF8 idA idB R_ext.handle)
  have hWireInit : wireEval R_init (.cons ((idA, idB), ()) .nil) =
      (wireEval c_id_init (.cons () .nil) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    (congrArg (fun c => wireEval c (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI').trans
      ((wireEval_wrapInit idA idB _).trans (by rw [hWI (.cons () .nil)]))
  have hWireHdl : ∀ (s₀ : R_ext.σ.denote) (qv : Cd.Q.denote),
      wireEval R_hdl (.cons (s₀, (idA, idB)) (.cons qv .nil) : Env [Ty.prod R_ext.σ (IdsT ℓ Pt), Cd.Q]) =
        (wireEval c_id_hdl (.cons s₀ (.cons qv .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    fun s₀ qv =>
      (congrArg (fun c => wireEval c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
        (Env.cons (t := Cd.Q) qv .nil))) hPhH').trans
        ((wireEval_wrapHdl idA idB _ s₀ qv).trans (by rw [hWH (.cons s₀ (.cons qv .nil))]))
  obtain ⟨XI_id, hXI_id, hbI_id⟩ := hXInit
  obtain ⟨XS_id, hXS_id, hbS_id⟩ := hXStep
  obtain ⟨XF_id, hXF_id, hbF_id⟩ := hXFin
  refine ⟨⟨hcI, hcH, hcF⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨exactX Ans E_s EC_re R_init, compXB_exactX Ans E_s EC_re hfin R_init,
      (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s EC_re c
          (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI')
        ((exactX_wrapInit_le Ans E_s EC_re idA idB _).trans (hXI_le (.cons () .nil)))).trans
        ((exactX_le_of_compXB hXI_id _).trans hbI_id)⟩
  · refine ⟨exactX Ans E_s EC_re R_hdl, compXB_exactX Ans E_s EC_re hfin R_hdl, ?_⟩
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩
    let qv := Cd.qenc tq
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s EC_re c
        (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Cd.Q) qv .nil))) hPhH')
      ((exactX_wrapHdl_le Ans E_s EC_re idA idB _ s₀ qv).trans
        (hXH_le (.cons s₀ (.cons qv .nil))))).trans
      ((exactX_le_of_compXB hXS_id _).trans
        (hbS_id k tq s₀ hk htq hs₀ (hReachVal (k + 1) s₀ (by omega) hs₀) (hQinVal tq htq)))
  · refine ⟨exactX Ans E_s EC_re R_fin, compXB_exactX Ans E_s EC_re hfin R_fin, ?_⟩
    rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s EC_re c
        (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil))) hPhF')
      ((exactX_wrapFin_le Ans E_s EC_re idA idB _ s₀ b).trans
        (hXF_le (.cons s₀ (.cons b .nil))))).trans
      ((exactX_le_of_compXB hXF_id _).trans (hbF_id k s₀ b hk hs₀ (hReachVal k s₀ hk hs₀)))
  · exact hPhI'.symm ▸ compFitsW_wrapInit hw9 Ans idA idB _ (hFI (.cons () .nil) hFitsInit) fun v hv => by
      rw [hWI (.cons () .nil)] at hv
      exact hReachVal qFuel v.2 le_rfl (hReachInit v hv)
  · rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩
    let qv := Cd.qenc tq
    have hsVal := hReachVal (k + 1) s₀ (by omega) hs₀
    have hqVal := hQinVal tq htq
    have hIdFits := hFitsStep k tq s₀ hk htq hs₀ hsVal hqVal
    exact hPhH'.symm ▸ compFitsW_wrapHdl hw9 Ans idA idB _ s₀ qv hsVal hqVal
      (hFH (.cons s₀ (.cons qv .nil)) hIdFits) fun v hv => by
        rw [hWH (.cons s₀ (.cons qv .nil))] at hv
        exact compFitsW_val w (aEnc ℓ Pt) Ans c_id_hdl (.cons s₀ (.cons qv .nil))
          ⟨hsVal, hqVal, trivial⟩ hIdFits v hv
  · rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩
    have hsVal := hReachVal k s₀ hk hs₀
    exact hPhF'.symm ▸ compFitsW_wrapFin hw9 Ans idA idB _ s₀ b hsVal
      (hFF (.cons s₀ (.cons b .nil)) (hFitsFin k s₀ b hk hs₀ hsVal))
  · rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩ v hv
    rw [hWireHdl s₀] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    exact hOutMatch k tq s₀ hk htq hs₀ (hReachVal (k + 1) s₀ (by omega) hs₀) (hQinVal tq htq) w₀ hw₀
  · intro v hv
    rw [hWireInit] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    exact ⟨hReachInit w₀ hw₀, rfl⟩
  · rintro k ⟨s₀, _⟩ hk ⟨hs₀, rfl⟩ tq htq v hv
    rw [hWireHdl s₀] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    exact ⟨hReachStep k s₀ hk hs₀ tq htq w₀ hw₀, rfl⟩

end LiftRePhases

end Computational.Proofs.WordRAM.Session.DynFsHolesBase
