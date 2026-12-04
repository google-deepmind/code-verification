/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import

/-!
# Closed-form bound on `auTGdhN0` (`AuthGdhN0Bound`)

Untrusted, proof-side only.

`auTGdhN0_le` bounds the base level `auTGdhN0 S b q_cap` linearly in `q_cap`, the `Setup`
count sum `auTGdhSetupSum S` and `b.q_total`. Constants: `A = 6`, `B = 130000`, `C = 30000000`.

* §1 rename invariance of `sumCapsComp` / `compDelta` / `exprDelta`.
* §2 init: `sumCapsComp ≤ 5 * setupSum + 1000` and `compDelta ≤ 1000` (`split_ifs` over the
  `Setup` ifs), plus the clamp prefix adds nothing.
* §3 handle: generic `dispatchAuthQ` sum lemma, then a per-arm bound (no whole-program simp).
* §4 finish, the fuel bounds of `AuthKindFuels.ofBudget`, and the headline `auTGdhN0_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound

open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps pqAtomicSig PB)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (compDelta exprDelta sumCapsComp sumCapsExpr isNatLit?)

/-! ## 1. Rename invariance -/

private theorem isNatLit?_exprRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    isNatLit? (exprRename ξ e) = isNatLit? e := by
  cases e <;> rfl

private theorem exprDelta_exprRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    exprDelta (exprRename ξ e) = exprDelta e := by
  induction e generalizing Δ <;>
    simp only [exprRename, exprDelta, isNatLit?_exprRename, *]

private theorem sumCapsExpr_exprRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    sumCapsExpr (exprRename ξ e) = sumCapsExpr e := by
  induction e generalizing Δ <;> simp only [exprRename, sumCapsExpr, *]

theorem compDelta_compRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compDelta (compRename ξ c) = compDelta c := by
  induction c generalizing Δ <;>
    simp only [compRename, compDelta, exprDelta_exprRename, *]

private theorem sumCapsComp_compRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    sumCapsComp (compRename ξ c) = sumCapsComp c := by
  induction c generalizing Δ <;>
    simp only [compRename, sumCapsComp, sumCapsExpr_exprRename, *]

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit
  a1g2KindFinish a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_recv
  a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (sampIdxCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhN0 auTGdhSetupSum)

theorem castLegacySamp_tlAuth
    (h : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (s : SignalPqxdh.LegacyCosted.PSamp) :
    _root_.Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp
      (I := SignalPqxdh.LegacyCosted.pqSigAndDdhIface) h s = s := rfl

/-- Fixed-simpset unfolding tactic for `Auth.gdh` per-arm `sumCapsComp` / `compDelta` proofs. -/
syntax (name := pqGdhUnfold) "pq_gdh_unfold" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

meta abbrev PqGdhSimpArgStx :=
  Lean.TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]

meta def pqGdhBaseNames : Array Lean.Name :=
  #[
    ``Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampIn1, ``ReductionDsl.Expr.v0,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgExtract2K,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sePeerSpk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.seEkASk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.bytesEmpty, ``ReductionDsl.Expr.litBytes,
    ``ReductionDsl.Expr.bytesBeq, ``SignalPqxdh.Security.ReductionDsl.AuthHs.zero32,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.respCand2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sbSpkSk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.nat2Eq,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.natEq, ``ReductionDsl.Expr.boolAnd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.v, ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsBase,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stSpks,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eFind, ``ReductionDsl.Expr.findBounded,
    ``ReductionDsl.Comp.queryPrimC, ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsResp,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.initDh1Cand2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peIkAPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stPrin,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.seSid,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseSum,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsPows, ``ReductionDsl.Expr.boolNot,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.letV, ``ReductionDsl.Comp.letC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stSess,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.findMap2C, ``ReductionDsl.Expr.someE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pa2V,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pa2U,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, ``ReductionDsl.Comp.queryChal,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV, ``ReductionDsl.Comp.caseOptC,
    ``ReductionDsl.Expr.noneE, ``SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
    ``ReductionDsl.Comp.foldBoundedM, ``SignalPqxdh.Security.ReductionDsl.AuthHs.sbSpkPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV, ``ReductionDsl.Comp.mapBoundedM,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.logScan2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.slice32, ``ReductionDsl.Expr.litNat,
    ``ReductionDsl.Expr.bytesDrop, ``ReductionDsl.Expr.bytesTakeK,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsLog,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eMap, ``ReductionDsl.Expr.mapBounded,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.findMV, ``ReductionDsl.Comp.findBoundedM,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pa2Dh1, ``ReductionDsl.Expr.litBool,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pa2Role, ``ReductionDsl.Comp.iteC,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftGdh1,
    ``SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs1,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapComp,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.TagLift.mapQuery,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, ``ReductionDsl.Expr.v2,
    ``ReductionDsl.Expr.v1, ``Computational.Proofs.SignalPqxdh.AtomicLift.aop,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_registerKey,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_registerKey,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRegisterLegC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fgRegisterC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsRaw,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsRootL,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsL,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stAdv, ``ReductionDsl.Expr.listCons,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot
  ] ++
  #[
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stRo,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stROE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stKyb,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedN,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedO,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedS,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stOpks,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stSecb,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stUpd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.stMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsUpd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk, ``SignalPqxdh.Security.ReductionDsl.AuthHs.aPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aNone, ``ReductionDsl.Expr.litUnit,
    ``ReductionDsl.Expr.bytesLen,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gWrapCoreArm,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gHaltGuard2E,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peCorrupted,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_revealDh,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_revealDh,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_roRootQuery,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_roRootQuery,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gArm_roRootQueryH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_roRootQueryH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.roRootBoth32E,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.sendBundleOkB5E,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.bundleLenOkE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxRawAvlE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgRoAvlE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgCtrE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgSessE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgAuxMkE,
    ``ReductionDsl.Expr.v5,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.simPrependRootE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aRootKdfAtomicE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aRootKdf,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgRootCtrE,
    ``ReductionDsl.Expr.v4,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRebalanceStepE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.maxNatE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.nodeHeightE,
    ``ReductionDsl.Expr.v3,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlShapeE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlKvE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlCountE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sampleRootPair64LegC,
    ``ReductionDsl.Comp.sampleBytes32C,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftGdh0,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs0,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgRootSessE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootSessScanC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.rePos,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC, ``ReductionDsl.Expr.boolOr,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV, ``ReductionDsl.Comp.caseSumC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.reRk,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxFgRootRoAvlE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.orBoolE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRootE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_roQuery,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_roQuery,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.simPrependFgAndLogE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pkSs,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pkP4,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pkP3,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pkP2,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pkP1,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgSessScanC
  ] ++
  #[
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feP3,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feP1,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feSs,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.simPrependLogE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.simPrependRawAndLogE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aDrKeyAtomicE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aDrKey, ``ReductionDsl.Comp.sampleDrKey96C,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.roParsedPrePosC,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_recv,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_recv,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxPutSessSliceE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowB,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRecvShadowC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aRecvHonest,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aRecvUnfresh,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.oeUpd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.oeMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC, ``ReductionDsl.Comp.queryPrim,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pmAeadCt,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.firstMsgADE, ``ReductionDsl.Expr.bytesVarint,
    ``ReductionDsl.Expr.bytesCons, ``SignalPqxdh.Security.ReductionDsl.AuthHs.encEC,
    ``ReductionDsl.Expr.bytesAppend, ``SignalPqxdh.Security.ReductionDsl.AuthHs.pmPqMsg,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.saRootCtr,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.saRootSess,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootPatchWithShadowC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.reCk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.reRk1,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.saFgCtr,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.saFgSess,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.patchWithShadowC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.feDk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peSecIKA0,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.q4,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdKemCt,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkSk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.kyberCheckE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq, ``ReductionDsl.Expr.u32Beq,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eAny, ``ReductionDsl.Expr.anyBounded,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.eLet,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.oeOpkPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.oeOpkSk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.oeConsumed,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.isSomeE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC, ``ReductionDsl.Comp.liftChal,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.nat3Eq,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pmEphAPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdEkAPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdIkAPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdOpkId,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.optU32Eq,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdPqspkId, ``ReductionDsl.Expr.u32OfNat,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdSpkId,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pmHdr,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gArm_sendH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_sendH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgSend2ShadowCH,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aSendFresh,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aSendUnfresh,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.optSnd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.seMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkId,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.optFst,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkId
  ] ++
  #[
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.hdMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buOpkB,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkSig,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.encKEM,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkSig,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkB,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV, ``ReductionDsl.Comp.anyBoundedM,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buIkB,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sidEq,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sendGuardE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_genOPK,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_genOPK,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgGenOpkLegC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.genOpkB, ``ReductionDsl.Comp.sampleBytes32,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.rs,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.onBaseF,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_genSPK,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gArm_genSPKH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgCoreArm_genSPKH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2LegCH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1gGenSpk2CH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.fgGenSpk2CH,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_genSPK,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gGenSpk2LegC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fgGenSpk2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sbMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.buMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aBundle,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peSecIKAsign, ``ReductionDsl.Comp.sampleRandom64C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.pa2TS,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.a1gGenSpk2C,
    ``SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_corrupt,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_corrupt,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCorruptLegC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.corruptB,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peUpd,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.peMk,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aCorr,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gArm_initPrin,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgCoreArm_initPrin,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1gInitPrin2LegC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.a1gInitPrin2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.aInitPrin,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.emptyFgAuthShadowAuxE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoAvlE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.emptyFgRootRoAvlE,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPbytesPair32E,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPair32E,
    ``Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.emptyFgRoAvlE,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE, ``ReductionDsl.Expr.listNil,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.emptyAuthStE, ``ReductionDsl.Comp.sampleBoolC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C, ``ReductionDsl.Comp.sampleIndexC,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    ``SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound.castLegacySamp_tlAuth, ``Nat.add_zero,
    ``Nat.zero_add, ``Computational.Proofs.SignalPqxdh.AtomicLift.compRename,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh,
    ``Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery, ``ite_true, ``ite_false,
    ``Bool.false_eq_true
  ]

meta def pqGdhBaseSimpArgs : Lean.MacroM (Array PqGdhSimpArgStx) := do
  let mut out : Array PqGdhSimpArgStx := #[]
  for n in pqGdhBaseNames do
    let i := Lean.mkIdent n
    let l ← `(Lean.Parser.Tactic.simpLemma| $i:ident)
    out := out.push ⟨l.raw⟩
  let r ← `(Lean.Parser.Tactic.simpLemma| ↓reduceIte)
  return out.push ⟨r.raw⟩

macro_rules
  | `(tactic| pq_gdh_unfold [$args,*]) => do
    let all : Array PqGdhSimpArgStx := (← pqGdhBaseSimpArgs) ++ args.getElems.map (⟨·.raw⟩)
    `(tactic| set_option linter.unusedSimpArgs false in simp only [$all,*])

private theorem n0_bits_le (n : ℕ) : _root_.ReductionDsl.bits n ≤ n + 1 := by
  unfold _root_.ReductionDsl.bits; have := Nat.log_le_self 2 n; omega

private theorem n0_mapComp_ite {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface SignalPqxdh.LegacyCosted.pqSig T} {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I A) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} (p : Prop) [Decidable p]
    (a b : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tl (if p then a else b) = if p then Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tl a else Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tl b := by
  split <;> rfl

private theorem n0_liftGdh_ite {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} (p : Prop) [Decidable p]
    (a b : Comp SignalPqxdh.LegacyCosted.pqxdhOps SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (if p then a else b) =
      if p then SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp a
      else SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp b := by
  split <;> rfl

/-! ## 2. Init -/

theorem n0_init_sumCaps_le (S : Setup) (b : QueryBudget) :
    sumCapsComp (a1g2KindInit S b) ≤ 5 * auTGdhSetupSum S + 1000 := by
  unfold auTGdhSetupSum
  pq_gdh_unfold [a1g2KindInit, n0_mapComp_ite, n0_liftGdh_ite, sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  split_ifs <;> simp only [sumCapsComp, sumCapsExpr, sampIdxCap, Nat.add_zero, Nat.zero_add] <;>
    omega

theorem n0_init_compDelta_le (S : Setup) (b : QueryBudget) :
    compDelta (a1g2KindInit S b) ≤ 1000 := by
  pq_gdh_unfold [a1g2KindInit, n0_mapComp_ite, n0_liftGdh_ite, sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  split_ifs <;> simp only [compDelta, exprDelta, isNatLit?, Nat.add_zero, Nat.zero_add] <;> omega

private theorem n0_clamp_init_sumCaps (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).init = sumCapsComp (a1g2KindInit S b) := by
  change sumCapsComp (.bind (.ret (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE _ (.var .zero)))
    (compRename Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.renClamp1 (a1g2KindInit S b))) = _
  rw [sumCapsComp, sumCapsComp_compRename]
  simp only [sumCapsComp, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE, sumCapsExpr, Nat.zero_add]

private theorem n0_clamp_init_compDelta (S : Setup) (b : QueryBudget) :
    compDelta (clampIn1 (a1g2KindProgH S b)).init = compDelta (a1g2KindInit S b) := by
  change compDelta (.bind (.ret (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE _ (.var .zero)))
    (compRename Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.renClamp1 (a1g2KindInit S b))) = _
  rw [compDelta, compDelta_compRename]
  simp only [compDelta, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE, exprDelta, Nat.zero_add]

/-! ## 3. Handle -/

private theorem n0_dispatch_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out) :
    sumCapsComp (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ≤
      sumCapsExpr qE + (sumCapsComp a1 + sumCapsComp a2 + sumCapsComp a3 + sumCapsComp a4 +
        sumCapsComp a5 + sumCapsComp a6 + sumCapsComp a7 + sumCapsComp a8 + sumCapsComp a9 +
        sumCapsComp a10 + sumCapsComp a11 + sumCapsComp a12) := by
  simp only [dispatchAuthQ, sumCapsComp, sumCapsComp_compRename, sumCapsExpr, Expr.v0]
  omega

private theorem n0_arm_initPrin (F : AuthKindFuels) :
    sumCapsComp (a1gArm_initPrin F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_corrupt (F : AuthKindFuels) :
    sumCapsComp (a1gArm_corrupt F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_genSPK (F : AuthKindFuels) :
    sumCapsComp (a1gArm_genSPKH F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_genOPK (F : AuthKindFuels) :
    sumCapsComp (a1gArm_genOPK F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_sendOpk (S : Setup) (F : AuthKindFuels) :
    sumCapsComp (a1gArm_sendH S F true) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_sendNoOpk (S : Setup) (F : AuthKindFuels) :
    sumCapsComp (a1gArm_sendH S F false) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_recvOpk (S : Setup) (F : AuthKindFuels) :
    sumCapsComp (a1gArm_recv S F true) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_recvNoOpk (S : Setup) (F : AuthKindFuels) :
    sumCapsComp (a1gArm_recv S F false) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_ro (F : AuthKindFuels) :
    sumCapsComp (a1gArm_roQuery F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_roRoot (F : AuthKindFuels) :
    sumCapsComp (a1gArm_roRootQueryH F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_revealDh (F : AuthKindFuels) :
    sumCapsComp (a1gArm_revealDh F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_arm_register (F : AuthKindFuels) :
    sumCapsComp (a1gArm_registerKey F) ≤ 1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) + 2000000 := by
  have := n0_bits_le F.K_cap
  pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

private theorem n0_fuels (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total ∧ (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total ∧
    (AuthKindFuels.ofBudget S b).M_dh ≤ b.q_total ∧ (AuthKindFuels.ofBudget S b).M_sess ≤ b.q_total ∧
    (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total ∧ (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total ∧
    (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total ∧
    (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
  simp only [AuthKindFuels.ofBudget]
  omega

theorem n0_handle_le (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ 120000 * (b.q_total + 1) + 25000000 := by
  change sumCapsComp (a1g2KindHandleH S b) ≤ _
  have hd := n0_dispatch_le (Expr.v1 : Expr pqAtomicOps
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1g2ShadowStTy,
        authQueryAtomicTy] _)
    (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) (a1gArm_corrupt (AuthKindFuels.ofBudget S b))
    (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) (a1gArm_genOPK (AuthKindFuels.ofBudget S b))
    (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true)
    (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false)
    (a1gArm_recv S (AuthKindFuels.ofBudget S b) true)
    (a1gArm_recv S (AuthKindFuels.ofBudget S b) false)
    (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b))
    (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) (a1gArm_registerKey (AuthKindFuels.ofBudget S b))
  have h0 : sumCapsExpr (Expr.v1 : Expr pqAtomicOps
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1g2ShadowStTy,
        authQueryAtomicTy] authQueryAtomicTy) = 0 := rfl
  have e1 := n0_arm_initPrin (AuthKindFuels.ofBudget S b)
  have e2 := n0_arm_corrupt (AuthKindFuels.ofBudget S b)
  have e3 := n0_arm_genSPK (AuthKindFuels.ofBudget S b)
  have e4 := n0_arm_genOPK (AuthKindFuels.ofBudget S b)
  have e5 := n0_arm_sendOpk S (AuthKindFuels.ofBudget S b)
  have e6 := n0_arm_sendNoOpk S (AuthKindFuels.ofBudget S b)
  have e7 := n0_arm_recvOpk S (AuthKindFuels.ofBudget S b)
  have e8 := n0_arm_recvNoOpk S (AuthKindFuels.ofBudget S b)
  have e9 := n0_arm_ro (AuthKindFuels.ofBudget S b)
  have e10 := n0_arm_roRoot (AuthKindFuels.ofBudget S b)
  have e11 := n0_arm_revealDh (AuthKindFuels.ofBudget S b)
  have e12 := n0_arm_register (AuthKindFuels.ofBudget S b)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := n0_fuels S b
  refine le_trans hd ?_
  omega

/-! ## 4. Finish and headline -/

theorem n0_finish_le (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2KindProgH S b)).finish ≤ 100 * (b.q_total + 1) + 1000 := by
  change sumCapsComp (a1g2KindFinish S b) ≤ _
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := n0_fuels S b
  pq_gdh_unfold [a1g2KindFinish, sumCapsComp, sumCapsExpr, sampIdxCap, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap]
  omega

/-- Closed-form linear bound on the `Auth.gdh` base level `auTGdhN0`. -/
theorem auTGdhN0_le (S : Setup) (b : QueryBudget) (q_cap : ℕ) :
    auTGdhN0 S b q_cap ≤ 9000000000 + q_cap + 10 * (q_cap / 9) + 6 * auTGdhSetupSum S +
      130000 * (b.q_total + 1) + 30000000 := by
  have hi := n0_init_sumCaps_le S b
  have hd := n0_init_compDelta_le S b
  have hci := n0_clamp_init_sumCaps S b
  have hcd := n0_clamp_init_compDelta S b
  have hh := n0_handle_le S b
  have hf := n0_finish_le S b
  unfold auTGdhN0
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
