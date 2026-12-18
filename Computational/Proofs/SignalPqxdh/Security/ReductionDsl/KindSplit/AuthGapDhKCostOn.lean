/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Kind-0 Online Arm Cost, Query, and Size Bounds

Proves per-arm syntactic `.cost`, `.queries`, and `.size` upper bounds for the ten
online `AuthQuery` constructors of `a1g2KindProg` and `a1s2KindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn

open _root_.SignalPqxdh (Setup QueryBudget F_X25519)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface gapDhDdhOracle
  sigAndDdhOracle chalIfaceDdhQueryWeight chalIfaceSigQueryWeight chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfaceSigQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy drKeyTy fgPosTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV caseSumV findMV mapMV eAny eFind eMap eCaseOpt eCaseSum natEq nat2Eq nat3Eq sidEq
  optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM slice32 bytesEmpty zero32 optFst optSnd
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stAdv stSecb stUpd peMk peSecIKA0 peIkAPk
  peSecIKAsign peCorrupted sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed oeUpd buMk buIkB
  buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId
  hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk aNone aInitPrin aBundle aPk aSendFresh aSendUnfresh aRecvHonest
  aRecvUnfresh findHonestC resolveSigPkC corruptB genOpkB rootEntryTy fgSimTy patchKeyTy sendQTy recvQTy
  a1gParams2Ty a1g2StTy a1sStTy a1sRS fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd pa2U pa2Role pkP1 pkP2
  pkP3 pkP4 pkSs feDk reRk rePos reRk1 reCk q4 mkSecretPosC twoSideC twoSideOptC ddhEqC ddhEqOptC entryMatchesC
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC onBaseF fgRegisterC fgGenSpk2C a1gInitPrin2C a1gGenSpk2C
  a1sCaseAPa2 a1sG a1sTp a1sTpk a1sFg a1sMk a1sBase bits_0 bits_1 extractC_queries_prim)
open _root_.ReductionDsl (Ty Var Expr Comp bits pqAtomicSig pqAtomicOps PB AtomicPureOp atomicPureOps
  pqAtomicSamplers atomicBaseSamplers unifSamplers AtomicBaseUnif)
open _root_.ReductionDsl.Expr (litBytes)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedCtx embedVar exprRename compRename mapOpExpr mapExpr mapComp mapSamp mapSampH
  mapSampCast castLegacySamp aiAuthSigDdh tlAuthSigDdh r64W sampR64W exprRename_cost compRename_cost
  compRename_queries exprRename_size compRename_size mapExpr_size exprLitSize compLitSize mapSampH_cost_le
  mapSampH_size_le expr_cost_two_mul_le mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
  tlAuthSigDdh_primW tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_sizeLe samplerZeroQueryWeight_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels wk1 wk2 liftExpr1 liftExpr2 authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
  authRespAtomicTy aNoneAtomicE extractKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
  auxSessSliceE auxPutSessSliceE wk0 liftCs0 liftCs1 liftGdh0 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
  patchWithShadowC rootPatchWithShadowC fgSend2ShadowC fgRecvShadowC fgRecvShadowB a1gInitPrin2LegC
  fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC fgRegisterLegC a1sSendCheckLegC a1gHaltGuard2E fgCoreArm_initPrin
  fgCoreArm_corrupt fgCoreArm_genSPK fgCoreArm_genOPK fgCoreArm_send fgCoreArm_recv fgCoreArm_revealDh
  fgCoreArm_registerKey a1gWrapCoreArm a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_send
  a1gArm_recv a1gArm_revealDh a1gArm_registerKey a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE
  a1sPutSimSigBE a1sDelegateCoreArm a1sWrapNonSendArm a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK
  a1sArm_send a1sArm_recv a1sArm_revealDh a1sArm_registerKey a1gHaltGuard2E_cost_le a1gHaltGuard2E_size_le
  a1sIsFrozenE_cost_le a1sIsFrozenE_size_le a1sCaseAPa2AtomicE_cost_le a1sCaseAPa2AtomicE_size_le
  a1sPutSimSigBE_cost_le a1sPutSimSigBE_size_le)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM astCompW astExprW sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem liftCs1_cost {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftCs1 c argE).cost = 2 + argE.cost + (mapComp tlAuthSigDdh c).cost := by
  have h := compRename_cost (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh c)
  change (argE.cost + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh c)).cost + 1 = _; omega
private theorem liftCs1_queries {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftCs1 c argE).queries wq samplerZeroQueryWeight = (mapComp tlAuthSigDdh c).queries wq (fun _ => 0) := by
  have h := compRename_queries (I := pqAuthSigAndDdhIface) wq (fun _ => 0) (ξ := fun {_} => wk1 (Γ := Γ))
    (mapComp tlAuthSigDdh c)
  simp only [liftCs1, Comp.queries, samplerZeroQueryWeight_eq, h, Nat.zero_add]
private theorem liftCs1_size {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftCs1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh c).size := by
  have h := compRename_size (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh c)
  change (argE.size + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh c)).size + 1 = _; omega
private theorem liftGdh1_cost {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).cost = 2 + argE.cost + (mapComp tlAuthSigDdh (liftGdhComp c)).cost := by
  simp only [liftGdh1, liftCs1_cost]
private theorem liftGdh1_queries {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftGdh1 c argE).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh (liftGdhComp c)).queries wq (fun _ => 0) :=
  liftCs1_queries (liftGdhComp c) argE wq
private theorem liftGdh1_size {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh (liftGdhComp c)).size := by
  simp only [liftGdh1, liftCs1_size]
private theorem a1gWrapCoreArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).cost ≤ 3 * stE.cost + 5 * F.K_on + 60 + core.cost := by
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))
  simp only [Expr.cost] at hHalt
  simp only [a1gWrapCoreArm, aNoneAtomicE, Expr.v0, Expr.v1, Comp.cost, Expr.cost, compRename_cost]; omega
private theorem a1gWrapCoreArm_queries_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gWrapCoreArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight := by
  simp [a1gWrapCoreArm, Comp.queries, compRename_queries]
private theorem a1gWrapCoreArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).size ≤ 4 * stE.size + bits F.K_on + 75 + core.size := by
  have hHalt := a1gHaltGuard2E_size_le F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))
  simp only [Expr.size] at hHalt
  simp only [a1gWrapCoreArm, aNoneAtomicE, Expr.v0, Expr.v1, Comp.size, Expr.size, compRename_size]; omega
private theorem a1sDelegateCoreArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).cost ≤ 3 * stE.cost + 5 * F.K_on + 110 + core.cost := by
  have hPa := a1sCaseAPa2AtomicE_cost_le (.fst stE)
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))
  have hPut := a1sPutSimSigBE_cost_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  simp only [a1sSimAtomicE, Expr.v0, Expr.v1, Expr.cost] at hPa hHalt hPut
  simp only [a1sDelegateCoreArm, a1sSimAtomicE, aNoneAtomicE, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, compRename_cost]; omega
private theorem a1sDelegateCoreArm_queries_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sDelegateCoreArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight := by
  simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]
private theorem a1sDelegateCoreArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).size ≤ 4 * stE.size + bits F.K_on + 120 + core.size := by
  have hPa := a1sCaseAPa2AtomicE_size_le (.fst stE)
  have hHalt := a1gHaltGuard2E_size_le F.K_on (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))
  have hPut := a1sPutSimSigBE_size_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  simp only [a1sSimAtomicE, Expr.v0, Expr.v1, Expr.size] at hPa hHalt hPut
  simp only [a1sDelegateCoreArm, a1sSimAtomicE, aNoneAtomicE, Expr.v0, Expr.v1,
    Comp.size, Expr.size, compRename_size]; omega
private theorem a1sWrapNonSendArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).cost ≤ 4 * stE.cost + 5 * F.K_on + 130 + core.cost := by
  have hFrz := a1sIsFrozenE_cost_le (.fst stE); have hDel := a1sDelegateCoreArm_cost_le F stE core
  simp only [Expr.cost] at hFrz; simp only [a1sWrapNonSendArm, aNoneAtomicE, Comp.cost, Expr.cost]; omega
private theorem a1sWrapNonSendArm_queries_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sWrapNonSendArm F stE core).queries wq samplerZeroQueryWeight = core.queries wq samplerZeroQueryWeight := by
  simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]
private theorem a1sWrapNonSendArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy) (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).size ≤ 6 * stE.size + bits F.K_on + 145 + core.size := by
  have hFrz := a1sIsFrozenE_size_le (.fst stE); have hDel := a1sDelegateCoreArm_size_le F stE core
  simp only [Expr.size] at hFrz; simp only [a1sWrapNonSendArm, aNoneAtomicE, Comp.size, Expr.size]; omega

private theorem pqBytesOps_opSize_zero (o : SignalPqxdh.LegacyCosted.pqBytesOps.Op) :
    SignalPqxdh.LegacyCosted.pqBytesOps.opSize o = 0 := rfl
private theorem pqU32Ops_opSize_zero (o : SignalPqxdh.LegacyCosted.pqU32Ops.Op) :
    SignalPqxdh.LegacyCosted.pqU32Ops.opSize o = 0 := rfl
private theorem mapComp_ddh_le {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Comp pqxdhOps pqSigAndDdhIface Δ out) :
    (mapComp tlAuthSigDdh c).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤
      c.queries chalIfaceDdhQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ tlAuthSigDdh_ddhW c
private theorem mapComp_sig_le {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Comp pqxdhOps pqSigAndDdhIface Δ out) :
    (mapComp tlAuthSigDdh c).queries authChalIfaceSigQueryWeight (fun _ => 0) ≤
      c.queries chalIfaceSigQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ tlAuthSigDdh_sigW c
private theorem mapComp_prim_le {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Comp pqxdhOps pqSigAndDdhIface Δ out) :
    (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ tlAuthSigDdh_primW c
private theorem liftGdhComp_sig_zero {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) : (liftGdhComp c).queries chalIfaceSigQueryWeight (fun _ => 0) = 0 := by
  induction c <;> simp_all [liftGdhComp, Comp.queries]; rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
private theorem liftGdhComp_atomic_sig_zero {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 := by
  have h1 := mapComp_sig_le (liftGdhComp c); have h2 := liftGdhComp_sig_zero c; omega
private theorem liftGdhComp_r64_eq {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (ws : SignalPqxdh.LegacyCosted.PSamp → ℕ) (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (liftGdhComp c).queries (fun _ => 0) ws = c.queries (fun _ => 0) ws := by
  induction c <;> simp_all [liftGdhComp, Comp.queries]; rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
private theorem liftGdhComp_compLitSize {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) : compLitSize (liftGdhComp c) = compLitSize c := by
  induction c <;> simp_all [liftGdhComp, compLitSize]; rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
private theorem liftGdhComp_cost {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) : (liftGdhComp c).cost = c.cost :=
  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_cost c
private theorem mapComp_liftGdhComp_cost_le {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ 2 * c.cost + 39 * c.queries (fun _ => 0) r64W := by
  have h := mapComp_cost_two_mul_le tlAuthSigDdh (liftGdhComp c)
  have hsmp : sampR64W tlAuthSigDdh.hsmp = r64W := rfl
  rw [liftGdhComp_cost, hsmp, liftGdhComp_r64_eq] at h; omega
private theorem mapComp_liftGdhComp_size_le {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ 10 * c.size + compLitSize c := by
  have h := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (liftGdhComp c)
  rw [SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_size, liftGdhComp_compLitSize] at h
  exact h

private theorem mapComp_liftGdhComp_cost_le_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) {B C : ℕ}
    (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) r64W = 0) (hBC : 2 * B ≤ C) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ C := by
  have h := mapComp_liftGdhComp_cost_le c
  rw [hr] at h
  exact h.trans (by omega)

private theorem mapComp_liftGdhComp_size_le_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) {B L C : ℕ}
    (hs : c.size ≤ B) (hl : compLitSize c ≤ L) (hBC : 10 * B + L ≤ C) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ C :=
  (mapComp_liftGdhComp_size_le c).trans (by omega)

private theorem mapComp_cost_le_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) {B R C : ℕ}
    (hc : c.cost ≤ B) (hr : c.queries (fun _ => 0) (sampR64W tlAuthSigDdh.hsmp) ≤ R)
    (hBC : 3 * B + 78 * R ≤ 2 * C) :
    (mapComp tlAuthSigDdh c).cost ≤ C := by
  have h := mapComp_cost_two_mul_le tlAuthSigDdh c
  omega

private theorem mapComp_size_le_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) {B L C : ℕ}
    (hs : c.size ≤ B) (hl : compLitSize c ≤ L) (hBC : 10 * B + L ≤ C) :
    (mapComp tlAuthSigDdh c).size ≤ C :=
  (mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe c).trans (by omega)

private theorem castLegacySamp_eq (s : SignalPqxdh.LegacyCosted.PSamp) :
    castLegacySamp tlAuthSigDdh.hsmp s = s := rfl

set_option linter.unusedSimpArgs false in
private theorem patchWithShadowC_atomic_cost_both (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      400 + 1350 * K_ro + (mapExpr fgL).cost + (mapExpr fgSess).cost + (mapExpr fgCtr).cost ∧
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC 0 k fgL fgSess fgCtr))).cost +
        1350 * K_ro := by
  simp only [patchWithShadowC, liftGdhComp, findMV, entryMatchesC, ddhEqOptC, ddhEqC, letV, bindV,
    caseOptV, caseSumV, eCaseOpt, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.sampleDrKey96C, SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Comp.queryChal, v, Expr.bytesBeq, Expr.boolAnd, Expr.boolOr, Expr.boolNot, Expr.litBool,
    Expr.litNat, Expr.listCons, pkP1, pkP2, pkP3, pkP4, pkSs,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, feDk, embedTy, embedCtx, mapComp, mapExpr, mapOpExpr]
  simp only [tlAuthSigDdh, mapSampCast, mapSampH, castLegacySamp_eq, mapSamp, aiAuthSigDdh,
    Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface, AtomicIface.toIface,
    pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
    SignalPqxdh.Costed.gapDhDdhOracle, pqAtomicSamplers, atomicBaseSamplers, unifSamplers,
    AtomicBaseUnif.cost, Computational.Proofs.SignalPqxdh.AtomicLift.aop, pqAtomicOps,
    atomicPureOps, AtomicPureOp.cost, Expr.v0, Expr.v1, Expr.v2, bits_0, bits_1,
    Comp.cost, Expr.cost, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]
  exact ⟨by omega, by omega⟩

theorem patchWithShadowC_atomic_cost_le (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      400 + 1350 * K_ro + (mapExpr fgL).cost + (mapExpr fgSess).cost + (mapExpr fgCtr).cost :=
  (patchWithShadowC_atomic_cost_both K_ro k fgL fgSess fgCtr).1

private theorem patchWithShadowC_atomic_cost_split (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC 0 k fgL fgSess fgCtr))).cost +
        1350 * K_ro :=
  (patchWithShadowC_atomic_cost_both K_ro k fgL fgSess fgCtr).2

set_option linter.unusedSimpArgs false in
private theorem rootPatchWithShadowC_atomic_cost_both (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (SignalPqxdh.LegacyCosted.B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh
      (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      350 + 383 * K_ro + (mapExpr rk).cost + (mapExpr pos).cost +
        (mapExpr rootL).cost + (mapExpr rootSess).cost + (mapExpr rootCtr).cost ∧
    (mapComp tlAuthSigDdh
      (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      (mapComp tlAuthSigDdh
        (liftGdhComp (rootPatchWithShadowC 0 rk pos rootL rootSess rootCtr))).cost +
        383 * K_ro := by
  simp only [rootPatchWithShadowC, AuthGapDhK.sampleRootPair64LegC, liftGdhComp, findMV, ddhEqC,
    letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.sampleBytes32C, SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Comp.queryChal, v, Expr.bytesBeq, Expr.boolAnd, Expr.boolOr, Expr.boolNot, Expr.litBool,
    Expr.litNat, Expr.listCons, reRk, rePos, reRk1, reCk, embedTy, embedCtx, mapComp, mapExpr, mapOpExpr]
  simp only [tlAuthSigDdh, mapSampCast, mapSampH, castLegacySamp_eq, mapSamp, aiAuthSigDdh,
    Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface, AtomicIface.toIface,
    pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
    SignalPqxdh.Costed.gapDhDdhOracle, pqAtomicSamplers, atomicBaseSamplers, unifSamplers,
    AtomicBaseUnif.cost, Computational.Proofs.SignalPqxdh.AtomicLift.aop, pqAtomicOps,
    atomicPureOps, AtomicPureOp.cost, Expr.v0, Expr.v1, Expr.v2, bits_0, bits_1,
    Comp.cost, Expr.cost, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]
  exact ⟨by omega, by omega⟩

theorem rootPatchWithShadowC_atomic_cost_le (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (SignalPqxdh.LegacyCosted.B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      350 + 383 * K_ro + (mapExpr rk).cost + (mapExpr pos).cost +
        (mapExpr rootL).cost + (mapExpr rootSess).cost + (mapExpr rootCtr).cost :=
  (rootPatchWithShadowC_atomic_cost_both K_ro rk pos rootL rootSess rootCtr).1

private theorem rootPatchWithShadowC_atomic_cost_split (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (SignalPqxdh.LegacyCosted.B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (rootPatchWithShadowC 0 rk pos rootL rootSess rootCtr))).cost +
        383 * K_ro :=
  (rootPatchWithShadowC_atomic_cost_both K_ro rk pos rootL rootSess rootCtr).2

private theorem acost_letV {Δ : List (Ty pqSig)} {a out : Ty pqSig} (e : Expr pqxdhOps Δ a)
    (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (letV e b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (letV e b0))).cost + D := by
  simp only [letV, Comp.letC, liftGdhComp, mapComp, Comp.cost]; omega
private theorem acost_ite_r {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Expr pqxdhOps Δ .bool)
    (t b1 b0 : Comp pqxdhOps pqGapDhIface Δ out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp b1)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp b0)).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (.iteC c t b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (.iteC c t b0))).cost + D := by
  simp only [liftGdhComp, mapComp, Comp.cost]; omega
private theorem acost_caseOpt_r {Δ : List (Ty pqSig)} {a out : Ty pqSig} (e : Expr pqxdhOps Δ (.opt a))
    (n : Comp pqxdhOps pqGapDhIface Δ out) (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n b0))).cost + D := by
  simp only [caseOptV, Comp.caseOptC, liftGdhComp, mapComp, Comp.cost]; omega
private theorem acost_bind_r {Δ : List (Ty pqSig)} {a out : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Δ a)
    (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (bindV c b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (bindV c b0))).cost + D := by
  simp only [bindV, liftGdhComp, mapComp, Comp.cost]; omega
private theorem acost_bind_lr {Δ : List (Ty pqSig)} {a out : Ty pqSig}
    {c1 c0 : Comp pqxdhOps pqGapDhIface Δ a} {b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out} {D1 D2 : ℕ}
    (hc : (mapComp tlAuthSigDdh (liftGdhComp c1)).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp c0)).cost + D1)
    (hb : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤ (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D2) :
    (mapComp tlAuthSigDdh (liftGdhComp (bindV c1 b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (bindV c0 b0))).cost + (D1 + D2) := by
  simp only [bindV, liftGdhComp, mapComp, Comp.cost]; omega

private theorem bits_32 : bits 32 = 6 := by decide
private theorem bits_33 : bits 33 = 6 := by decide
private theorem bits_64 : bits 64 = 7 := by decide
private theorem bits_96 : bits 96 = 7 := by decide
private theorem bits_158 : bits 158 = 8 := by decide
private theorem bits_192 : bits 192 = 8 := by decide
private theorem bits_1536 : bits 1536 = 11 := by decide
private theorem bits_1568 : bits 1568 = 11 := by decide
private theorem bits_1569 : bits 1569 = 11 := by decide
private theorem bits_3168 : bits 3168 = 12 := by decide
/-- The message/wire byte-width constants (named size lemmas for `omega`/`simp`). -/
private theorem authMaxMsgLen_coe : (_root_.SignalPqxdh.authMaxMsgLen : ℕ) = 4096 := rfl
private theorem authMaxWireLen_coe : (_root_.SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
private theorem bits_4096 : bits 4096 = 13 := by decide
private theorem bits_8192 : bits 8192 = 14 := by decide
private theorem F_X25519_len : F_X25519.length = 32 := by decide

/-! ## `AstMetric` specs & lift lemmas -/

private def szLitSpec {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 10; cUnit := 10; cBool := 10; cNat := fun k => 10 * bits k
  cNone := 10; cNil := 10
  cOp := fun o => 10 * (pqxdhOps.opSize o + 1) + Computational.Proofs.SignalPqxdh.AtomicLift.pqOpLitSize o
  cNot := 10; cFst := 10; cSnd := 10; cInl := 10; cInr := 10; cSome := 10; cLen := 10; cTconst := 10
  cMulK := fun k => 10 * bits k; cDivK := fun k => 10 * bits k; cModK := fun k => 10 * bits k
  cAdd := 10; cSub := 10; cLt := 10; cEqN := 10; cAnd := 10; cPair := 10; cCons := 10
  cTake := 10; cTget := 10; cLetE := 10
  cAppendL := fun k => 10 * (bits k + 1); cFindB := fun k => 10 * (bits k + 1)
  cAnyB := fun k => 10 * (bits k + 1); cMapB := fun k => 10 * (bits k + 1)
  cIte := 10; cCaseOpt := 10; cCaseSum := 10; cTset := 10; cFoldrB := fun k => 10 * (bits k + 1)
  cRet := 10; cBind := 10; cCIte := 10; cCCaseOpt := 10; cCCaseSum := 10
  cSample := fun _ => 10; cQuery := fun _ => 10
  cIter := fun k => 10 * (bits k + 1); cFindM := fun k => 10 * (bits k + 1)
  cAnyM := fun k => 10 * (bits k + 1); cMapM := fun k => 10 * (bits k + 1)
  cConsumeFirstM := fun k => 10 * (bits k + 1); cFoldM := fun k => 10 * (bits k + 1)

private theorem ten_expr_size_add_lit_eq_ast {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    10 * e.size + exprLitSize e = astExprM (szLitSpec I) e := by
  induction e <;>
    simp only [Expr.size, exprLitSize, astExprM, *] <;>
    dsimp only [szLitSpec] at * <;> omega

private theorem ten_comp_size_add_lit_le_ast {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    10 * c.size + compLitSize c ≤ astCompM (szLitSpec I) c := by
  induction c <;>
    simp only [Comp.size, compLitSize, astCompM, ← ten_expr_size_add_lit_eq_ast I, *] <;>
    dsimp only [szLitSpec] at * <;> omega

private def costSpec {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := pqxdhOps.cost
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 64; cLetE := 1
  cAppendL := fun k => k + 1; cFindB := fun k => k + 1
  cAnyB := fun k => k + 1; cMapB := fun k => k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 128; cFoldrB := fun k => k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := I.smp.sCost; cQuery := I.qCost
  cIter := fun k => k + 1; cFindM := fun k => k + 1
  cAnyM := fun k => k + 1; cMapM := fun k => k + 1
  cConsumeFirstM := fun k => k + 1; cFoldM := fun k => k + 1

private theorem expr_cost_eq_astW {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    e.cost = astExprW (costSpec I) e := by
  induction e <;>
    simp only [Expr.cost, astExprW, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

private theorem comp_cost_eq_astW {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    c.cost = astCompW (costSpec I) c := by
  induction c <;>
    simp only [Comp.cost, astCompW, ← expr_cost_eq_astW I, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

private theorem expr_sqWeight_zero {ι : Type} {T : OracleSpec ι} (I : ReductionDsl.Iface pqSig T)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    astExprW (sqWeightSpec I ws w) e = 0 := by
  induction e <;> simp only [astExprW, *] <;> dsimp only [sqWeightSpec] <;> omega

private theorem comp_queries_eq_astW {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface pqSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    c.queries w ws = astCompW (sqWeightSpec I ws w) c := by
  induction c <;>
    simp only [Comp.queries, astCompW, expr_sqWeight_zero, *] <;>
    dsimp only [sqWeightSpec] <;> simp only [Nat.zero_add, Nat.add_zero]

private theorem astM_szLit_liftBase {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (szLitSpec (SignalPqxdh.LegacyCosted.pqChalIface C)) (liftBase (C := C) c) =
      astCompM (szLitSpec pqPrimIface) c := by
  induction c <;> simp_all only [liftBase, astCompM, ← ten_expr_size_add_lit_eq_ast] <;> rfl

private theorem astM_szLit_liftChal {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (szLitSpec (SignalPqxdh.LegacyCosted.pqChalIface C)) (Comp.liftChal (C := C) c) =
      astCompM (szLitSpec pqPrimIface) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompM, ← ten_expr_size_add_lit_eq_ast] <;> rfl

private theorem astM_szLit_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompM (szLitSpec pqSigAndDdhIface) (liftGdhComp c) =
      astCompM (szLitSpec pqGapDhIface) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompM, ← ten_expr_size_add_lit_eq_ast]; rfl
    · cases u; simp only [liftGdhComp, astCompM, ← ten_expr_size_add_lit_eq_ast]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompM, ← ten_expr_size_add_lit_eq_ast]; rfl
  | _ => simp_all only [liftGdhComp, astCompM, ← ten_expr_size_add_lit_eq_ast]; rfl

private theorem astW_cost_liftBase {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (costSpec (SignalPqxdh.LegacyCosted.pqChalIface C)) (liftBase (C := C) c) =
      astCompW (costSpec pqPrimIface) c := by
  induction c <;> simp_all only [liftBase, astCompW, ← expr_cost_eq_astW] <;> rfl

private theorem astW_cost_liftChal {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (costSpec (SignalPqxdh.LegacyCosted.pqChalIface C)) (Comp.liftChal (C := C) c) =
      astCompW (costSpec pqPrimIface) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, ← expr_cost_eq_astW] <;> rfl

private theorem astW_cost_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompW (costSpec pqSigAndDdhIface) (liftGdhComp c) =
      astCompW (costSpec pqGapDhIface) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, ← expr_cost_eq_astW]; rfl
    · cases u; simp only [liftGdhComp, astCompW, ← expr_cost_eq_astW]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompW, ← expr_cost_eq_astW]; rfl
  | _ => simp_all only [liftGdhComp, astCompW, ← expr_cost_eq_astW]; rfl

private theorem astW_q_liftBase_r64 {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (SignalPqxdh.LegacyCosted.pqChalIface C) r64W (fun _ => 0)) (liftBase (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface r64W (fun _ => 0)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_r64 {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (SignalPqxdh.LegacyCosted.pqChalIface C) r64W (fun _ => 0)) (Comp.liftChal (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface r64W (fun _ => 0)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftGdhComp_r64 {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface r64W (fun _ => 0)) (liftGdhComp c) =
      astCompW (sqWeightSpec pqGapDhIface r64W (fun _ => 0)) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
    · cases u; simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | _ => simp_all only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl

private theorem astW_q_liftGdhComp_ddh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceDdhQueryWeight) (liftGdhComp c) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
    · cases u; simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | _ => simp_all only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl

private theorem astW_q_liftGdhComp_sig {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceSigQueryWeight) (liftGdhComp c) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (fun _ => 0)) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
    · cases u; simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | _ => simp_all only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl

private theorem astW_q_liftGdhComp_prim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfacePrimQueryWeight) (liftGdhComp c) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
    · cases u; simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | sample _ _ => simp only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl
  | _ => simp_all only [liftGdhComp, astCompW, expr_sqWeight_zero]; rfl

private theorem astW_q_liftBase_gdhDdh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW)
      (liftBase (C := gapDhDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_gdhDdh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW)
      (Comp.liftChal (C := gapDhDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftBase_gdhPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW)
      (liftBase (C := gapDhDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 1)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_gdhPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW)
      (Comp.liftChal (C := gapDhDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 1)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftBase_sigDdh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceDdhQueryWeight)
      (liftBase (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_sigDdh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceDdhQueryWeight)
      (Comp.liftChal (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftBase_sigSig {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceSigQueryWeight)
      (liftBase (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_sigSig {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfaceSigQueryWeight)
      (Comp.liftChal (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftBase_sigPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfacePrimQueryWeight)
      (liftBase (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 1)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_sigPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) chalIfacePrimQueryWeight)
      (Comp.liftChal (C := sigAndDdhOracle) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 1)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftBase_zero {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (SignalPqxdh.LegacyCosted.pqChalIface C) (fun _ => 0) (fun _ => 0))
      (liftBase (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [liftBase, astCompW, expr_sqWeight_zero] <;> rfl

private theorem astW_q_liftChal_zero {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (SignalPqxdh.LegacyCosted.pqChalIface C) (fun _ => 0) (fun _ => 0))
      (Comp.liftChal (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 0)) c := by
  induction c <;> simp_all only [Comp.liftChal, astCompW, expr_sqWeight_zero] <;> rfl

local macro "with_ast_cost" : tactic => `(tactic| (
  have _h1 := @astW_cost_liftBase
  have _h2 := @astW_cost_liftChal
  have _h3 := @astW_cost_liftGdhComp))

local macro "with_ast_sz" : tactic => `(tactic| (
  have _h1 := @astM_szLit_liftBase
  have _h2 := @astM_szLit_liftChal
  have _h3 := @astM_szLit_liftGdhComp))

local macro "with_ast_q" : tactic => `(tactic| (
  have _hr1 := @astW_q_liftBase_r64
  have _hr2 := @astW_q_liftChal_r64
  have _hr3 := @astW_q_liftGdhComp_r64
  have _hd1 := @astW_q_liftGdhComp_ddh
  have _hd2 := @astW_q_liftBase_gdhDdh
  have _hd3 := @astW_q_liftChal_gdhDdh
  have _hd4 := @astW_q_liftBase_sigDdh
  have _hd5 := @astW_q_liftChal_sigDdh
  have _hs1 := @astW_q_liftGdhComp_sig
  have _hs2 := @astW_q_liftBase_sigSig
  have _hs3 := @astW_q_liftChal_sigSig
  have _hp1 := @astW_q_liftGdhComp_prim
  have _hp2 := @astW_q_liftBase_gdhPrim
  have _hp3 := @astW_q_liftChal_gdhPrim
  have _hp4 := @astW_q_liftBase_sigPrim
  have _hp5 := @astW_q_liftChal_sigPrim
  have _hz1 := @astW_q_liftBase_zero
  have _hz2 := @astW_q_liftChal_zero))

private theorem a1gInitPrin2LegC_atomic_bounds (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).cost ≤ 1000 + 30 * F.K_on ∧
    (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).size ≤ 4500 + 10 * bits F.K_on := by
  have hc0 : (a1gInitPrin2LegC F).cost ≤ 500 + 15 * F.K_on := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : (a1gInitPrin2LegC F).queries (fun _ => 0) r64W = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (liftGdhComp (a1gInitPrin2LegC F)).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (liftGdhComp (a1gInitPrin2LegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (liftGdhComp (a1gInitPrin2LegC F))).size ≤ 4500 + 10 * bits F.K_on := by
    refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_liftGdhComp_cost_le_of _ hc0 hr64 (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    liftGdhComp_atomic_sig_zero _, (mapComp_prim_le _).trans hprim0, hsz⟩

private theorem fgCorruptLegC_atomic_bounds (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).cost ≤ 1200 + 100 * F.K_on ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).queries authChalIfacePrimQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).size ≤ 4500 + 20 * bits F.K_on := by
  have hc0 : (fgCorruptLegC F).cost ≤ 600 + 50 * F.K_on := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : (fgCorruptLegC F).queries (fun _ => 0) r64W = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (liftGdhComp (fgCorruptLegC F)).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (liftGdhComp (fgCorruptLegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (liftGdhComp (fgCorruptLegC F))).size ≤ 4500 + 20 * bits F.K_on := by
    refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_liftGdhComp_cost_le_of _ hc0 hr64 (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    liftGdhComp_atomic_sig_zero _,
    Nat.eq_zero_of_le_zero ((mapComp_prim_le _).trans hprim0.le), hsz⟩

private theorem fgGenOpkLegC_atomic_bounds (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).cost ≤ 1200 + 50 * F.K_on ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).size ≤ 4000 + 10 * bits F.K_on := by
  have hc0 : (fgGenOpkLegC F).cost ≤ 600 + 25 * F.K_on := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : (fgGenOpkLegC F).queries (fun _ => 0) r64W = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (liftGdhComp (fgGenOpkLegC F)).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (liftGdhComp (fgGenOpkLegC F)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (liftGdhComp (fgGenOpkLegC F))).size ≤ 4000 + 10 * bits F.K_on := by
    refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_liftGdhComp_cost_le_of _ hc0 hr64 (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    liftGdhComp_atomic_sig_zero _, (mapComp_prim_le _).trans hprim0, hsz⟩

private theorem fgRegisterLegC_atomic_bounds :
    (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).cost ≤ 1000 ∧
    (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ 2 ∧
    (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).size ≤ 3500 := by
  have hc0 : fgRegisterLegC.cost ≤ 500 := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : fgRegisterLegC.queries (fun _ => 0) r64W = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (liftGdhComp fgRegisterLegC).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (liftGdhComp fgRegisterLegC).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 2 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (liftGdhComp fgRegisterLegC)).size ≤ 3500 := by
    refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_liftGdhComp_cost_le_of _ hc0 hr64 (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    liftGdhComp_atomic_sig_zero _, (mapComp_prim_le _).trans hprim0, hsz⟩

private theorem a1gGenSpk2LegC_atomic_bounds (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).cost ≤ 14500 + 100 * F.K_on ∧
    (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).queries authChalIfaceSigQueryWeight (fun _ => 0) ≤ 2 ∧
    (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ 4 ∧
    (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).size ≤ 13000 + 40 * bits F.K_on := by
  have hc0 : (a1gGenSpk2LegC F).cost ≤ 9500 + 50 * F.K_on := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : (a1gGenSpk2LegC F).queries (fun _ => 0) (sampR64W tlAuthSigDdh.hsmp) ≤ 3 := by
    change (a1gGenSpk2LegC F).queries (fun _ => 0) r64W ≤ 3
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (a1gGenSpk2LegC F).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsig0 : (a1gGenSpk2LegC F).queries chalIfaceSigQueryWeight (fun _ => 0) ≤ 2 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (a1gGenSpk2LegC F).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 4 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (a1gGenSpk2LegC F)).size ≤ 13000 + 40 * bits F.K_on := by
    refine (mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_cost_le_of _ hc0 hr64 (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    (mapComp_sig_le _).trans hsig0,
    (mapComp_prim_le _).trans hprim0, hsz⟩

theorem a1sSendCheckLegC_atomic_bounds (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).cost ≤
      11500 + 5500 * F.K_on + 320 * min F.K_on S.N_dh ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      2 + 2 * min F.K_on S.N_dh ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).size ≤
      9500 + 20 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have hc0 : (a1sSendCheckLegC S F).cost ≤ 7500 + 3500 * F.K_on + 210 * min F.K_on S.N_dh := by
    rw [comp_cost_eq_astW]; with_ast_cost; auto_ast
  have hr64 : (a1sSendCheckLegC S F).queries (fun _ => 0) (sampR64W tlAuthSigDdh.hsmp) = 0 := by
    change (a1sSendCheckLegC S F).queries (fun _ => 0) r64W = 0
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hddh0 : (a1sSendCheckLegC S F).queries chalIfaceDdhQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsig0 : (a1sSendCheckLegC S F).queries chalIfaceSigQueryWeight (fun _ => 0) = 0 := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hprim0 : (a1sSendCheckLegC S F).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      2 + 2 * min F.K_on S.N_dh := by
    rw [comp_queries_eq_astW]; with_ast_q; auto_ast
  have hsz : (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).size ≤
      9500 + 20 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) := by
    refine (mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
    with_ast_sz; auto_ast
  exact ⟨mapComp_cost_le_of _ hc0 hr64.le (by omega),
    Nat.eq_zero_of_le_zero ((mapComp_ddh_le _).trans hddh0.le),
    Nat.eq_zero_of_le_zero ((mapComp_sig_le _).trans hsig0.le),
    (mapComp_prim_le _).trans hprim0, hsz⟩

private theorem fgSend2ShadowC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).cost ≤
      1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 166000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgSend2ShadowC]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgSend2ShadowC S { F with K_ro := 0 } opk).cost ≤
      82450 + 4000 * F.K_on + 5000 * min F.K_on S.N_dh := by
    clear hsplit
    rw [comp_cost_eq_astW]; with_ast_cost
    have _hKon : ({ F with K_ro := 0 } : AuthKindFuels).K_on = F.K_on := rfl
    have _hm : ({ F with K_ro := 0 } : AuthKindFuels).K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    cases opk <;> auto_ast
  have hr64 : (fgSend2ShadowC S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    clear hsplit hc0
    rw [comp_queries_eq_astW]; with_ast_q
    cases opk <;> auto_ast
  have hcMap := mapComp_liftGdhComp_cost_le_of (fgSend2ShadowC S { F with K_ro := 0 } opk) hc0 hr64 (by rfl)
  exact hsplit.trans (Nat.add_le_add_right hcMap _ |>.trans (by omega))

private theorem fgSend2ShadowC_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 26 + 12 * min F.K_on S.N_dh := by
  have hddh0 : (liftGdhComp (fgSend2ShadowC S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    rw [comp_queries_eq_astW]; with_ast_q; cases opk <;> auto_ast
  have hprim0 : (liftGdhComp (fgSend2ShadowC S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      26 + 12 * min F.K_on S.N_dh := by
    rw [comp_queries_eq_astW]; with_ast_q
    have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    cases opk <;> auto_ast
  exact ⟨(mapComp_ddh_le _).trans hddh0, liftGdhComp_atomic_sig_zero _, (mapComp_prim_le _).trans hprim0⟩

private theorem fgSend2ShadowC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowC S F opk))).size ≤
      46000 + 80 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh) := by
  refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
  with_ast_sz
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  cases opk <;> auto_ast

private theorem fgRecvShadowB_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).cost ≤
      1733 * F.K_ro + 5000 * F.K_on + 8000 * min F.K_on S.N_dh + 137000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgRecvShadowB, fgRecvShadowC]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgRecvShadowB S { F with K_ro := 0 } opk).cost ≤
      68450 + 2500 * F.K_on + 4000 * min F.K_on S.N_dh := by
    clear hsplit
    rw [comp_cost_eq_astW]; with_ast_cost
    have _hKon : ({ F with K_ro := 0 } : AuthKindFuels).K_on = F.K_on := rfl
    have _hm : ({ F with K_ro := 0 } : AuthKindFuels).K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    cases opk <;> auto_ast
  have hr64 : (fgRecvShadowB S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    clear hsplit hc0
    rw [comp_queries_eq_astW]; with_ast_q
    cases opk <;> auto_ast
  have hcMap := mapComp_liftGdhComp_cost_le_of (fgRecvShadowB S { F with K_ro := 0 } opk) hc0 hr64 (by rfl)
  exact hsplit.trans (Nat.add_le_add_right hcMap _ |>.trans (by omega))

private theorem fgRecvShadowB_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 22 + 4 * min F.K_on S.N_dh := by
  have hddh0 : (liftGdhComp (fgRecvShadowB S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    rw [comp_queries_eq_astW]; with_ast_q; cases opk <;> auto_ast
  have hprim0 : (liftGdhComp (fgRecvShadowB S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      22 + 4 * min F.K_on S.N_dh := by
    rw [comp_queries_eq_astW]; with_ast_q
    have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    cases opk <;> auto_ast
  exact ⟨(mapComp_ddh_le _).trans hddh0, liftGdhComp_atomic_sig_zero _, (mapComp_prim_le _).trans hprim0⟩

private theorem fgRecvShadowB_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgRecvShadowB S F opk))).size ≤
      46000 + 80 * bits F.K_on + 20 * bits F.K_ro + 20 * bits (min F.K_on S.N_dh) := by
  refine (mapComp_liftGdhComp_size_le _).trans ((ten_comp_size_add_lit_le_ast _).trans ?_)
  with_ast_sz
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  cases opk <;> auto_ast

@[expose] def a1g2Kind0ArmCostBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 171000
@[expose] def a1s2Kind0ArmCostBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 15000 * F.K_on + 13000 * min F.K_on S.N_dh + 181000
@[expose] def authKind0ArmSizeBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  105 * bits F.K_on + 25 * bits F.K_ro + 75 * bits (min F.K_on S.N_dh) + 60000

private def CoreBnd {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (cb db sb pb szb : ℕ) : Prop :=
  c.cost ≤ cb ∧ c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ db ∧
  c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ sb ∧
  c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ pb ∧ c.size ≤ szb

private def ArmBnd {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) (cb db sb pb szb : ℕ) : Prop :=
  c.cost ≤ cb ∧ c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ db ∧
  c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ sb ∧
  c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ pb ∧ c.size ≤ szb

local macro "core_all_simp" : tactic => `(tactic|
  simp only [CoreBnd, fgCoreArm_initPrin, fgCoreArm_corrupt, fgCoreArm_genSPK, fgCoreArm_genOPK,
    fgCoreArm_send, fgCoreArm_recv, fgCoreArm_revealDh, fgCoreArm_registerKey,
    auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
    auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE, aNoneAtomicE,
    liftGdh1_cost, liftCs1_cost, liftGdh1_size, liftCs1_size,
    exprRename_cost, exprRename_size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Comp.cost, Expr.cost, Comp.size, Expr.size, Comp.queries, Nat.zero_add, Nat.add_zero, Nat.zero_max])

set_option linter.unusedSimpArgs false in
private theorem fgCore_initPrin_bnd (F : AuthKindFuels) {Γ} (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (uE : Expr pqAtomicOps Γ .nat) :
    CoreBnd (fgCoreArm_initPrin F paE simE sigBE auxE uE)
      (paE.cost + simE.cost + sigBE.cost + auxE.cost + uE.cost + 1050 + 30 * F.K_on) 0 0 1
      (paE.size + simE.size + sigBE.size + auxE.size + uE.size + 4550 + 10 * bits F.K_on) := by
  rcases a1gInitPrin2LegC_atomic_bounds F with ⟨hc, hd, hs, hp, hsz⟩; core_all_simp
  exact ⟨by omega, (liftGdh1_queries _ _ _).trans_le hd.le, (liftGdh1_queries _ _ _).trans_le hs.le,
    (liftGdh1_queries _ _ _).trans_le hp, by omega⟩
set_option linter.unusedSimpArgs false in
private theorem fgCore_corrupt_bnd (F : AuthKindFuels) {Γ} (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (uE : Expr pqAtomicOps Γ .nat) :
    CoreBnd (fgCoreArm_corrupt F simE sigBE auxE uE)
      (simE.cost + sigBE.cost + auxE.cost + uE.cost + 1250 + 100 * F.K_on) 0 0 0
      (simE.size + sigBE.size + auxE.size + uE.size + 4550 + 20 * bits F.K_on) := by
  rcases fgCorruptLegC_atomic_bounds F with ⟨hc, hd, hs, hp, hsz⟩; core_all_simp
  exact ⟨by omega, (liftGdh1_queries _ _ _).trans_le hd.le, (liftGdh1_queries _ _ _).trans_le hs.le,
    (liftGdh1_queries _ _ _).trans_le hp.le, by omega⟩
set_option linter.unusedSimpArgs false in
private theorem fgCore_genSPK_bnd (F : AuthKindFuels) {Γ} (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) :
    CoreBnd (fgCoreArm_genSPK F paE simE sigBE auxE xE)
      (paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost + 14550 + 100 * F.K_on) 0 2 4
      (paE.size + simE.size + sigBE.size + auxE.size + xE.size + 13050 + 40 * bits F.K_on) := by
  rcases a1gGenSpk2LegC_atomic_bounds F with ⟨hc, hd, hs, hp, hsz⟩; core_all_simp
  exact ⟨by omega, (liftCs1_queries _ _ _).trans_le hd.le, (liftCs1_queries _ _ _).trans_le hs,
    (liftCs1_queries _ _ _).trans_le hp, by omega⟩
set_option linter.unusedSimpArgs false in
private theorem fgCore_genOPK_bnd (F : AuthKindFuels) {Γ} (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) :
    CoreBnd (fgCoreArm_genOPK F simE sigBE auxE xE)
      (simE.cost + sigBE.cost + auxE.cost + xE.cost + 1250 + 50 * F.K_on) 0 0 1
      (simE.size + sigBE.size + auxE.size + xE.size + 4050 + 10 * bits F.K_on) := by
  rcases fgGenOpkLegC_atomic_bounds F with ⟨hc, hd, hs, hp, hsz⟩; core_all_simp
  exact ⟨by omega, (liftGdh1_queries _ _ _).trans_le hd.le, (liftGdh1_queries _ _ _).trans_le hs.le,
    (liftGdh1_queries _ _ _).trans_le hp, by omega⟩
set_option linter.unusedSimpArgs false in
private theorem fgCore_revealDh_bnd {Γ} (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) :
    CoreBnd (fgCoreArm_revealDh simE sigBE auxE)
      (simE.cost + sigBE.cost + auxE.cost + 20) 0 0 0 (simE.size + sigBE.size + auxE.size + 25) := by
  core_all_simp; exact ⟨by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by omega⟩
set_option linter.unusedSimpArgs false in
private theorem fgCore_registerKey_bnd {Γ} (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (skE : Expr pqAtomicOps Γ (PB 32)) :
    CoreBnd (fgCoreArm_registerKey simE sigBE auxE skE)
      (simE.cost + sigBE.cost + auxE.cost + skE.cost + 1050) 0 0 2
      (simE.size + sigBE.size + auxE.size + skE.size + 3550) := by
  rcases fgRegisterLegC_atomic_bounds with ⟨hc, hd, hs, hp, hsz⟩; core_all_simp
  exact ⟨by omega, (liftGdh1_queries _ _ _).trans_le hd.le, (liftGdh1_queries _ _ _).trans_le hs.le,
    (liftGdh1_queries _ _ _).trans_le hp, by omega⟩
private theorem fgCore_liftGdh_sessSlice_bnd {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (.prod authRespTy (.prod fgSimTy (.prod (.list seqFgEntryTy) (.prod .nat (.prod (.list seqRootEntryTy) .nat))))))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    {cb db pb szb ac asz cb' szb' : ℕ}
    (hc : (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ cb)
    (hd : (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤ db)
    (hs : (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0)
    (hp : (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ pb)
    (hsz : (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ szb)
    (hac : argE.cost ≤ ac) (hasz : argE.size ≤ asz)
    (hcb : sigBE.cost + auxE.cost + ac + cb + 95 ≤ cb')
    (hszb : sigBE.size + auxE.size + asz + szb + 100 ≤ szb') :
    CoreBnd (.bind (.ret (.pair sigBE auxE))
      (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0)))))))) cb' db 0 pb szb' := by
  simp only [CoreBnd, auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    liftGdh1_cost, liftGdh1_size, Expr.v0, Expr.v1, Comp.cost, Expr.cost, Comp.size, Expr.size,
    Comp.queries, Nat.zero_add, Nat.add_zero]
  exact ⟨by omega, (liftGdh1_queries _ _ _).trans_le hd, (liftGdh1_queries _ _ _).trans_le hs.le,
    (liftGdh1_queries _ _ _).trans_le hp, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem fgCore_send_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    CoreBnd (fgCoreArm_send S F opk paE simE sigBE auxE xE)
      (paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 166150)
      (5 * F.K_ro) 0 (26 + 12 * min F.K_on S.N_dh)
      (paE.size + simE.size + sigBE.size + auxE.size + xE.size +
        46150 + 80 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh)) := by
  have hC := fgSend2ShadowC_cost_le S F opk; rcases fgSend2ShadowC_q_le S F opk with ⟨hd, hs, hp⟩
  have hS := fgSend2ShadowC_size_le S F opk
  exact fgCore_liftGdh_sessSlice_bnd (fgSend2ShadowC S F opk) sigBE auxE _ hC hd hs hp hS
    (ac := paE.cost + simE.cost + xE.cost + 45) (asz := paE.size + simE.size + xE.size + 45)
    (by simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_cost, Expr.v0, Expr.cost]; omega)
    (by simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_size, Expr.v0, Expr.size]; omega)
    (by clear * -; omega) (by clear * -; omega)

set_option linter.unusedSimpArgs false in
private theorem fgCore_recv_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ authRecvQAtomicTy) :
    CoreBnd (fgCoreArm_recv S F opk simE sigBE auxE xE)
      (simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 5000 * F.K_on + 8000 * min F.K_on S.N_dh + 137150)
      (5 * F.K_ro) 0 (22 + 4 * min F.K_on S.N_dh)
      (simE.size + sigBE.size + auxE.size + xE.size +
        46150 + 80 * bits F.K_on + 20 * bits F.K_ro + 20 * bits (min F.K_on S.N_dh)) := by
  have hC := fgRecvShadowB_cost_le S F opk; rcases fgRecvShadowB_q_le S F opk with ⟨hd, hs, hp⟩
  have hS := fgRecvShadowB_size_le S F opk
  exact fgCore_liftGdh_sessSlice_bnd (fgRecvShadowB S F opk) sigBE auxE _ hC hd hs hp hS
    (ac := simE.cost + xE.cost + 45) (asz := simE.size + xE.size + 45)
    (by simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_cost, Expr.v0, Expr.cost]; omega)
    (by simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_size, Expr.v0, Expr.size]; omega)
    (by clear * -; omega) (by clear * -; omega)
private theorem a1gWrap_bnd (F : AuthKindFuels) {qTy : Ty pqAtomicSig}
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
    {cb db sb pb szb cb' db' sb' pb' szb' : ℕ} (hc : CoreBnd core cb db sb pb szb)
    (h1 : 5 * F.K_on + 63 + cb ≤ cb') (h2 : db ≤ db') (h3 : sb ≤ sb') (h4 : pb ≤ pb')
    (h5 : bits F.K_on + 79 + szb ≤ szb') : ArmBnd (a1gWrapCoreArm F .v1 core) cb' db' sb' pb' szb' := by
  have hC := a1gWrapCoreArm_cost_le F (Γ := [qTy, a1g2ShadowStTy, authQueryAtomicTy]) .v1 core
  have hS := a1gWrapCoreArm_size_le F (Γ := [qTy, a1g2ShadowStTy, authQueryAtomicTy]) .v1 core
  rcases hc with ⟨hc1, hc2, hc3, hc4, hc5⟩
  refine ⟨?_, (a1gWrapCoreArm_queries_eq F .v1 core _).trans_le (hc2.trans h2),
    (a1gWrapCoreArm_queries_eq F .v1 core _).trans_le (hc3.trans h3),
    (a1gWrapCoreArm_queries_eq F .v1 core _).trans_le (hc4.trans h4), ?_⟩
  · dsimp only [Expr.v1, Expr.cost] at hC ⊢; omega
  · dsimp only [Expr.v1, Expr.size] at hS ⊢; omega
private theorem a1sWrap_bnd (F : AuthKindFuels) {qTy : Ty pqAtomicSig}
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1s2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
    {cb db sb pb szb cb' db' sb' pb' szb' : ℕ} (hc : CoreBnd core cb db sb pb szb)
    (h1 : 5 * F.K_on + 134 + cb ≤ cb') (h2 : db ≤ db') (h3 : sb ≤ sb') (h4 : pb ≤ pb')
    (h5 : bits F.K_on + 151 + szb ≤ szb') : ArmBnd (a1sWrapNonSendArm F .v1 core) cb' db' sb' pb' szb' := by
  have hC := a1sWrapNonSendArm_cost_le F (Γ := [qTy, a1s2ShadowStTy, authQueryAtomicTy]) .v1 core
  have hS := a1sWrapNonSendArm_size_le F (Γ := [qTy, a1s2ShadowStTy, authQueryAtomicTy]) .v1 core
  rcases hc with ⟨hc1, hc2, hc3, hc4, hc5⟩
  refine ⟨?_, (a1sWrapNonSendArm_queries_eq F .v1 core _).trans_le (hc2.trans h2),
    (a1sWrapNonSendArm_queries_eq F .v1 core _).trans_le (hc3.trans h3),
    (a1sWrapNonSendArm_queries_eq F .v1 core _).trans_le (hc4.trans h4), ?_⟩
  · dsimp only [Expr.v1, Expr.cost] at hC ⊢; omega
  · dsimp only [Expr.v1, Expr.size] at hS ⊢; omega
private theorem a1s_send_wrap_bnd (F : AuthKindFuels)
    (cChk : Comp pqxdhOps pqSigAndDdhIface [.prod a1sStTy sendQTy] (.sum a1sRS .unit))
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface
      (embedTy .unit :: embedTy (.sum a1sRS .unit) :: [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) fgCoreOutTy)
    {chkC chkP chkS cC cD cSg cP cS cb db sb pb szb : ℕ}
    (hChkC : (mapComp tlAuthSigDdh cChk).cost ≤ chkC)
    (hChkD : (mapComp tlAuthSigDdh cChk).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0)
    (hChkSg : (mapComp tlAuthSigDdh cChk).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0)
    (hChkP : (mapComp tlAuthSigDdh cChk).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ chkP)
    (hChkS : (mapComp tlAuthSigDdh cChk).size ≤ chkS)
    (hCore : CoreBnd core cC cD cSg cP cS)
    (h1 : chkC + cC + 5 * F.K_on + 260 ≤ cb) (h2 : cD ≤ db) (h3 : cSg ≤ sb)
    (h4 : chkP + cP ≤ pb) (h5 : chkS + cS + bits F.K_on + 260 ≤ szb) :
    ArmBnd (.ite (a1sIsFrozenE (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] _)))
      (.ret (.pair aNoneAtomicE .v1))
      (.bind (liftCs1 cChk (.pair (.fst .v1) .v0))
        (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
          (a1sDelegateCoreArm F .v3 core)))) cb db sb pb szb := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  have hFrzC := a1sIsFrozenE_cost_le (Γ := Γ0) (.fst .v1)
  have hFrzS := a1sIsFrozenE_size_le (Γ := Γ0) (.fst .v1)
  have hDelC := a1sDelegateCoreArm_cost_le F (Γ := Γ2) .v3 core
  have hDelS := a1sDelegateCoreArm_size_le F (Γ := Γ2) .v3 core
  rcases hCore with ⟨hcC, hcD, hcSg, hcP, hcS⟩
  simp only [ArmBnd, aNoneAtomicE, liftCs1_cost, liftCs1_size, Comp.cost, Comp.size, Comp.queries,
    Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v3, Nat.zero_max] at hFrzC hFrzS hDelC hDelS ⊢
  refine ⟨by omega,
    (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkD.le) ((a1sDelegateCoreArm_queries_eq F .v3 core _).trans_le hcD)).trans (by omega),
    (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkSg.le) ((a1sDelegateCoreArm_queries_eq F .v3 core _).trans_le hcSg)).trans (by omega),
    (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkP) ((a1sDelegateCoreArm_queries_eq F .v3 core _).trans_le hcP)).trans (by omega),
    by omega⟩

set_option linter.unusedSimpArgs false in
private theorem a1s_send_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1sArm_send S F opk) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  rcases a1sSendCheckLegC_atomic_bounds S F with ⟨hChkC, hChkD, hChkSg, hChkP, hChkS⟩
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := Γ2) (.fst .v3); have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := Γ2) (.fst .v3)
  have hCore := fgCore_send_bnd S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  refine a1s_send_wrap_bnd F (a1sSendCheckLegC S F) _ hChkC hChkD hChkSg hChkP hChkS hCore ?_ ?_ ?_ ?_ ?_
  · simp only [a1s2Kind0ArmCostBound, a1sSimAtomicE, a1sSigBAtomicE, Expr.v2, Expr.v3, Expr.cost] at hPaC ⊢; omega
  · omega
  · omega
  · omega
  · simp only [authKind0ArmSizeBound, a1sSimAtomicE, a1sSigBAtomicE, Expr.v2, Expr.v3, Expr.size] at hPaS ⊢; omega
local macro "arm_fin" : tactic => `(tactic| (
  try simp only [a1g2Kind0ArmCostBound, a1s2Kind0ArmCostBound, authKind0ArmSizeBound,
    a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.cost, Expr.size] at *
  omega))
private theorem a1g_initPrin (F : AuthKindFuels) : ArmBnd (a1gArm_initPrin F) (1200 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_initPrin_bnd F _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_corrupt (F : AuthKindFuels) : ArmBnd (a1gArm_corrupt F) (1400 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_corrupt_bnd F _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_genSPK (F : AuthKindFuels) : ArmBnd (a1gArm_genSPK F) (14700 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_genSPK_bnd F _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_genOPK (F : AuthKindFuels) : ArmBnd (a1gArm_genOPK F) (1400 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_genOPK_bnd F _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_revealDh (F : AuthKindFuels) : ArmBnd (a1gArm_revealDh F) (200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd (qTy := .unit) F _ (fgCore_revealDh_bnd _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_registerKey (F : AuthKindFuels) : ArmBnd (a1gArm_registerKey F) (1200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_registerKey_bnd _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1gArm_send S F opk) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2 (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1gWrap_bnd F _ (fgCore_send_bnd S F opk _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1g_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1gArm_recv S F opk) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2 (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1gWrap_bnd F _ (fgCore_recv_bnd S F opk _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_initPrin (F : AuthKindFuels) : ArmBnd (a1sArm_initPrin F) (1300 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := [.nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := [.nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  change ArmBnd (a1sWrapNonSendArm F .v1 (fgCoreArm_initPrin F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)) _ _ _ _ _
  generalize a1sCaseAPa2AtomicE (.fst .v1) = pa at hPaC hPaS ⊢
  refine a1sWrap_bnd F _ (fgCore_initPrin_bnd F pa _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_corrupt (F : AuthKindFuels) : ArmBnd (a1sArm_corrupt F) (1500 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1sWrap_bnd F _ (fgCore_corrupt_bnd F _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_genSPK (F : AuthKindFuels) : ArmBnd (a1sArm_genSPK F) (14800 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) := by
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  change ArmBnd (a1sWrapNonSendArm F .v1 (fgCoreArm_genSPK F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)) _ _ _ _ _
  generalize a1sCaseAPa2AtomicE (.fst .v1) = pa at hPaC hPaS ⊢
  refine a1sWrap_bnd F _ (fgCore_genSPK_bnd F pa _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_genOPK (F : AuthKindFuels) : ArmBnd (a1sArm_genOPK F) (1500 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1sWrap_bnd F _ (fgCore_genOPK_bnd F _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_revealDh (F : AuthKindFuels) : ArmBnd (a1sArm_revealDh F) (250 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1sWrap_bnd (qTy := .unit) F _ (fgCore_revealDh_bnd _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_registerKey (F : AuthKindFuels) : ArmBnd (a1sArm_registerKey F) (1300 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1sWrap_bnd F _ (fgCore_registerKey_bnd _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin
private theorem a1s_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1sArm_recv S F opk) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2 (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1sWrap_bnd F _ (fgCore_recv_bnd S F opk _ _ _ _) ?_ ?_ ?_ ?_ ?_ <;> arm_fin

theorem a1gArm_initPrin_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_initPrin F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_initPrin_ddh_le (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_initPrin F).2.1
theorem a1gArm_initPrin_sig_le (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_initPrin F).2.2.1
theorem a1gArm_initPrin_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_initPrin F).2.2.2.1.trans (by omega)
theorem a1gArm_initPrin_size_sharp_le (F : AuthKindFuels) : (a1gArm_initPrin F).size ≤ 22 * bits F.K_on + 15000 := (a1g_initPrin F).2.2.2.2
theorem a1gArm_initPrin_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).size ≤ authKind0ArmSizeBound S F := (a1g_initPrin F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_corrupt_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_corrupt F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_corrupt_ddh_le (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_corrupt F).2.1
theorem a1gArm_corrupt_sig_le (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_corrupt F).2.2.1
theorem a1gArm_corrupt_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_corrupt F).2.2.2.1.trans (by omega)
theorem a1gArm_corrupt_size_sharp_le (F : AuthKindFuels) : (a1gArm_corrupt F).size ≤ 22 * bits F.K_on + 15000 := (a1g_corrupt F).2.2.2.2
theorem a1gArm_corrupt_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).size ≤ authKind0ArmSizeBound S F := (a1g_corrupt F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_genSPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_genSPK F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_genSPK_ddh_le (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_genSPK F).2.1
theorem a1gArm_genSPK_sig_le (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_genSPK F).2.2.1
theorem a1gArm_genSPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_genSPK F).2.2.2.1.trans (by omega)
theorem a1gArm_genSPK_size_sharp_le (F : AuthKindFuels) : (a1gArm_genSPK F).size ≤ 42 * bits F.K_on + 15000 := (a1g_genSPK F).2.2.2.2
theorem a1gArm_genSPK_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).size ≤ authKind0ArmSizeBound S F := (a1g_genSPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_genOPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_genOPK F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_genOPK_ddh_le (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_genOPK F).2.1
theorem a1gArm_genOPK_sig_le (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_genOPK F).2.2.1
theorem a1gArm_genOPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_genOPK F).2.2.2.1.trans (by omega)
theorem a1gArm_genOPK_size_sharp_le (F : AuthKindFuels) : (a1gArm_genOPK F).size ≤ 22 * bits F.K_on + 15000 := (a1g_genOPK F).2.2.2.2
theorem a1gArm_genOPK_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).size ≤ authKind0ArmSizeBound S F := (a1g_genOPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_send_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_send S F opk).1
theorem a1gArm_send_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_send S F opk).2.1
theorem a1gArm_send_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_send S F opk).2.2.1
theorem a1gArm_send_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_send S F opk).2.2.2.1
theorem a1gArm_send_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).size ≤ authKind0ArmSizeBound S F := (a1g_send S F opk).2.2.2.2
theorem a1gArm_recv_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_recv S F opk).1
theorem a1gArm_recv_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_recv S F opk).2.1
theorem a1gArm_recv_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_recv S F opk).2.2.1
theorem a1gArm_recv_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_recv S F opk).2.2.2.1
theorem a1gArm_recv_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).size ≤ authKind0ArmSizeBound S F := (a1g_recv S F opk).2.2.2.2
theorem a1gArm_revealDh_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_revealDh F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_revealDh_ddh_le (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_revealDh F).2.1
theorem a1gArm_revealDh_sig_le (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_revealDh F).2.2.1
theorem a1gArm_revealDh_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_revealDh F).2.2.2.1.trans (by omega)
theorem a1gArm_revealDh_size_sharp_le (F : AuthKindFuels) : (a1gArm_revealDh F).size ≤ 22 * bits F.K_on + 15000 := (a1g_revealDh F).2.2.2.2
theorem a1gArm_revealDh_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).size ≤ authKind0ArmSizeBound S F := (a1g_revealDh F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_registerKey_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_registerKey F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_registerKey_ddh_le (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_registerKey F).2.1
theorem a1gArm_registerKey_sig_le (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_registerKey F).2.2.1
theorem a1gArm_registerKey_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_registerKey F).2.2.2.1.trans (by omega)
theorem a1gArm_registerKey_size_sharp_le (F : AuthKindFuels) : (a1gArm_registerKey F).size ≤ 22 * bits F.K_on + 15000 := (a1g_registerKey F).2.2.2.2
theorem a1gArm_registerKey_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).size ≤ authKind0ArmSizeBound S F := (a1g_registerKey F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)

theorem a1sArm_initPrin_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_initPrin F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_initPrin_ddh_le (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_initPrin F).2.1
theorem a1sArm_initPrin_sig_le (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_initPrin F).2.2.1
theorem a1sArm_initPrin_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_initPrin F).2.2.2.1.trans (by omega)
theorem a1sArm_initPrin_size_sharp_le (F : AuthKindFuels) : (a1sArm_initPrin F).size ≤ 22 * bits F.K_on + 15000 := (a1s_initPrin F).2.2.2.2
theorem a1sArm_initPrin_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).size ≤ authKind0ArmSizeBound S F := (a1s_initPrin F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_corrupt_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_corrupt F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_corrupt_ddh_le (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_corrupt F).2.1
theorem a1sArm_corrupt_sig_le (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_corrupt F).2.2.1
theorem a1sArm_corrupt_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_corrupt F).2.2.2.1.trans (by omega)
theorem a1sArm_corrupt_size_sharp_le (F : AuthKindFuels) : (a1sArm_corrupt F).size ≤ 22 * bits F.K_on + 15000 := (a1s_corrupt F).2.2.2.2
theorem a1sArm_corrupt_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).size ≤ authKind0ArmSizeBound S F := (a1s_corrupt F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_genSPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_genSPK F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_genSPK_ddh_le (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_genSPK F).2.1
theorem a1sArm_genSPK_sig_le (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_genSPK F).2.2.1
theorem a1sArm_genSPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_genSPK F).2.2.2.1.trans (by omega)
theorem a1sArm_genSPK_size_sharp_le (F : AuthKindFuels) : (a1sArm_genSPK F).size ≤ 42 * bits F.K_on + 15000 := (a1s_genSPK F).2.2.2.2
theorem a1sArm_genSPK_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).size ≤ authKind0ArmSizeBound S F := (a1s_genSPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_genOPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_genOPK F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_genOPK_ddh_le (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_genOPK F).2.1
theorem a1sArm_genOPK_sig_le (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_genOPK F).2.2.1
theorem a1sArm_genOPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_genOPK F).2.2.2.1.trans (by omega)
theorem a1sArm_genOPK_size_sharp_le (F : AuthKindFuels) : (a1sArm_genOPK F).size ≤ 22 * bits F.K_on + 15000 := (a1s_genOPK F).2.2.2.2
theorem a1sArm_genOPK_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).size ≤ authKind0ArmSizeBound S F := (a1s_genOPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_send_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_send_bnd S F opk).1
theorem a1sArm_send_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_send_bnd S F opk).2.1
theorem a1sArm_send_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_send_bnd S F opk).2.2.1
theorem a1sArm_send_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_send_bnd S F opk).2.2.2.1
theorem a1sArm_send_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).size ≤ authKind0ArmSizeBound S F := (a1s_send_bnd S F opk).2.2.2.2
theorem a1sArm_recv_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_recv S F opk).1
theorem a1sArm_recv_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_recv S F opk).2.1
theorem a1sArm_recv_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_recv S F opk).2.2.1
theorem a1sArm_recv_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_recv S F opk).2.2.2.1
theorem a1sArm_recv_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).size ≤ authKind0ArmSizeBound S F := (a1s_recv S F opk).2.2.2.2
theorem a1sArm_revealDh_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_revealDh F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_revealDh_ddh_le (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_revealDh F).2.1
theorem a1sArm_revealDh_sig_le (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_revealDh F).2.2.1
theorem a1sArm_revealDh_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_revealDh F).2.2.2.1.trans (by omega)
theorem a1sArm_revealDh_size_sharp_le (F : AuthKindFuels) : (a1sArm_revealDh F).size ≤ 22 * bits F.K_on + 15000 := (a1s_revealDh F).2.2.2.2
theorem a1sArm_revealDh_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).size ≤ authKind0ArmSizeBound S F := (a1s_revealDh F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_registerKey_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_registerKey F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_registerKey_ddh_le (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_registerKey F).2.1
theorem a1sArm_registerKey_sig_le (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_registerKey F).2.2.1
theorem a1sArm_registerKey_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_registerKey F).2.2.2.1.trans (by omega)
theorem a1sArm_registerKey_size_sharp_le (F : AuthKindFuels) : (a1sArm_registerKey F).size ≤ 22 * bits F.K_on + 15000 := (a1s_registerKey F).2.2.2.2
theorem a1sArm_registerKey_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).size ≤ authKind0ArmSizeBound S F := (a1s_registerKey F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
