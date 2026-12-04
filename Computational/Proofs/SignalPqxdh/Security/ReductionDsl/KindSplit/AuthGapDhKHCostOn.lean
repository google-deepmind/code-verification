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
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire

/-!
# Kind-0 Send-Arm Cost Bounds for the Hoisted `a1g2KindProgH` / `a1s2KindProgH` (E8 lane A2)

Proves `.cost` bounds for the two hoisted send arms `a1gArm_sendH` / `a1sArm_sendH` of
`AuthGapDhKH`, against the same per-arm budgets `a1g2Kind0ArmCostBound` /
`a1s2Kind0ArmCostBound` used for the unhoisted arms. The private helper lemmas are copied
verbatim from `AuthGapDhKCostOn` (which is left unchanged); the leg simp sets additionally unfold
the hoisted helpers of `AuthHandshakeHoist`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn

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
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH a1gArm_genSPKH
  a1sArm_genSPKH fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH a1gArm_sendH a1sArm_sendH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1g2Kind0ArmCostBound a1s2Kind0ArmCostBound)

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
    (c : Comp pqxdhOps pqGapDhIface Δ out) : (liftGdhComp c).cost = c.cost := by
  induction c <;> simp_all [liftGdhComp, Comp.cost]; rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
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
private theorem liftGdhComp_ddh_eq {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (liftGdhComp c).queries chalIfaceDdhQueryWeight (fun _ => 0) =
      c.queries SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS := by
  induction c <;> simp_all [liftGdhComp, Comp.queries, SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS]
  rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
private theorem liftGdhComp_prim_eq {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Δ out) :
    (liftGdhComp c).queries chalIfacePrimQueryWeight (fun _ => 0) =
      c.queries SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS := by
  induction c <;> simp_all [liftGdhComp, Comp.queries, SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS]
  rename_i g _; rcases g with _ | ⟨⟩ <;> rfl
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

local macro "leg_base_simp" : tactic => `(tactic|
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC,
    rootPatchWithShadowC, AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC,
    twoSideOptC, mkSecretPosC, SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC,
    resolveSigPkC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC, SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC, SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.bundleLenOkE,
    sendBundleOkB5E, fgGenSpk2CH, a1gGenSpk2CH, a1gGenSpk2LegCH,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC, pkP1, pkP2, pkP3, pkP4, pkSs, feDk, reRk, rePos,
    reRk1, reCk, SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN,
    stKyb, stAdv, stSecb, stUpd, SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE, SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stROE, SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stRo, SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stMk, pa2U, pa2Role, SignalPqxdh.Security.ReductionDsl.AuthHs.pa2V,
    SignalPqxdh.Security.ReductionDsl.AuthHs.pa2TS, peMk, peSecIKA0, peIkAPk, peSecIKAsign, peCorrupted,
    SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk, SignalPqxdh.Security.ReductionDsl.AuthHs.peUpd,
    sbMk, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk, oeOpkPk, oeConsumed, oeUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.oeMk, buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId,
    buPqspkB, buPqspkSig, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, pmHdr, pmEphAPk,
    pmPqMsg, pmAeadCt, seMk, aNone, aInitPrin, aBundle, aPk, aSendFresh, aSendUnfresh, aRecvHonest,
    aRecvUnfresh, SignalPqxdh.Security.ReductionDsl.AuthHs.aCorr, SignalPqxdh.Security.ReductionDsl.AuthHs.rs,
    a1sG, a1sTp, a1sTpk, a1sFg, a1sMk, a1sBase, saFgSess, saFgCtr, saRootSess, saRootCtr, natEq, nat2Eq,
    nat3Eq, sidEq, optU32Eq, isSomeE, sendGuardE, kyberCheckE, firstMsgADE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq, SignalPqxdh.Security.ReductionDsl.AuthHs.eLet,
    SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2, encEC, encKEM, slice32, bytesEmpty, zero32, optFst, optSnd,
    q4, letV, bindV, caseOptV, caseSumV, findMV, mapMV, eAny, eFind, eMap, eCaseOpt, eCaseSum, v,
    SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, Comp.sampleBytes32, Comp.sampleRandom64,
    Comp.sampleDrKey96, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrim,
    Comp.queryPrimC, Comp.queryChal, SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl, Expr.litUnit, Expr.litBool, Expr.litNat,
    Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons,
    Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Expr.litBytes, Expr.bytesAppend, Expr.bytesCons,
    Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint,
    Expr.u32OfNat, Expr.u32Beq])

/-- Rewrites the message/wire width constants to numerals (named size lemmas). -/
local macro "wire_simp" : tactic => `(tactic| (
  (try simp only [authMaxMsgLen_coe, authMaxWireLen_coe, bits_4096, bits_8192, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMul]);
  (try simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]);
  (try simp (discharger := omega) only [Nat.max_eq_right])))

local macro "leg_cost_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [↓reduceIte, pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    SignalPqxdh.LegacyCosted.pqBytesOps, SignalPqxdh.LegacyCosted.pqU32Ops, pqPrimIface, pqGapDhIface,
    pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.pqSamplers,
    SignalPqxdh.LegacyCosted.PSamp.cost, SignalPqxdh.LegacyCosted.PSamp.ty, SignalPqxdh.LegacyCosted.PTag.dom,
    SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B,
    SignalPqxdh.LegacyCosted.drKeyT, SignalPqxdh.LegacyCosted.msgKeysT, sigAndDdhOracle, gapDhDdhOracle,
    SignalPqxdh.LegacyCosted.eufCmaSignOracle, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
    Comp.cost, Expr.cost, PNat.add_coe, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    List.length_nil, List.length_cons, List.length_replicate, F_X25519_len,
    bits_0, bits_1, bits_32, bits_33, bits_64, bits_96, bits_158, bits_192, bits_1536, bits_1568, bits_1569,
    bits_3168];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_size_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [Comp.size, Expr.size, pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    pqBytesOps_opSize_zero, pqU32Ops_opSize_zero, bits_0, bits_1, bits_32, bits_33, bits_64, bits_96,
    bits_158, bits_192, bits_1536, bits_1568, bits_1569, bits_3168];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_litsz_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [compLitSize, exprLitSize, Computational.Proofs.SignalPqxdh.AtomicLift.pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, F_X25519_len]))

local macro "leg_q_simp" : tactic => `(tactic|
  simp [liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC, rootPatchWithShadowC,
    AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC, mkSecretPosC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC, resolveSigPkC, koskBundleOkPowsC,
    koskSenderOkPowsC, lookupSpkSkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC, SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC, SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.bundleLenOkE,
    sendBundleOkB5E, fgGenSpk2CH, a1gGenSpk2CH, a1gGenSpk2LegCH,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    letV, bindV, caseOptV, caseSumV, findMV, mapMV, SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96, Comp.sampleBytes32C, Comp.sampleRandom64C,
    Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
    chalIfaceDdhQueryWeight, chalIfaceSigQueryWeight, chalIfacePrimQueryWeight,
    SignalPqxdh.Security.ReductionDsl.AuthHs.gdhChalW, SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW,
    SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS, SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
    SignalPqxdh.Security.ReductionDsl.AuthHs.primWS, r64W, Comp.queries])

@[expose] def a1g2Kind0ArmCostBoundH (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 180000
@[expose] def a1s2Kind0ArmCostBoundH (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 16000 * F.K_on + 13000 * min F.K_on S.N_dh + 199800

set_option linter.unusedSimpArgs false in
private theorem a1gGenSpk2LegCH_atomic_cost_le (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1gGenSpk2LegCH F)).cost ≤ 25500 + 100 * F.K_on := by
  have hc0 : (a1gGenSpk2LegCH F).cost ≤ 16500 + 50 * F.K_on := by
    simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_cost_simp; omega
  have hr64 : (a1gGenSpk2LegCH F).queries (fun _ => 0) (sampR64W tlAuthSigDdh.hsmp) ≤ 3 := by
    change (a1gGenSpk2LegCH F).queries (fun _ => 0) r64W ≤ 3
    simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_q_simp
  have hcost := mapComp_cost_two_mul_le tlAuthSigDdh (a1gGenSpk2LegCH F)
  omega

set_option linter.unusedSimpArgs false in
private theorem fgCore_genSPKH_cost_le (F : AuthKindFuels) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) :
    (fgCoreArm_genSPKH F paE simE sigBE auxE xE).cost ≤
      paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost + 25550 + 100 * F.K_on := by
  have hc := a1gGenSpk2LegCH_atomic_cost_le F
  simp only [fgCoreArm_genSPKH, liftCs1_cost, exprRename_cost, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, Nat.zero_add, Nat.add_zero]
  omega

set_option linter.unusedSimpArgs false in
theorem a1gArm_genSPKH_cost_le (S : Setup) (F : AuthKindFuels) :
    (a1gArm_genSPKH F).cost ≤ a1g2Kind0ArmCostBoundH S F := by
  have hW := a1gWrapCoreArm_cost_le F (Γ := [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_cost_le F (Γ := [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy])
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1
    (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)).cost ≤ _
  simp only [a1g2Kind0ArmCostBoundH, Expr.v0, Expr.v1, Expr.cost] at hW hK ⊢
  omega

set_option linter.unusedSimpArgs false in
theorem a1sArm_genSPKH_cost_le (S : Setup) (F : AuthKindFuels) :
    (a1sArm_genSPKH F).cost ≤ a1s2Kind0ArmCostBoundH S F := by
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hW := a1sWrapNonSendArm_cost_le F (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_genSPKH F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_cost_le F (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy])
    (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
  change (a1sWrapNonSendArm F .v1
    (fgCoreArm_genSPKH F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)).cost ≤ _
  simp only [a1s2Kind0ArmCostBoundH, a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.cost] at hPaC hW hK ⊢
  omega

set_option linter.unusedSimpArgs false in
/-- Atomic cost of the hoisted `a1s` send-side extraction leg. -/
theorem a1sSendCheckLegCH_atomic_cost_le (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).cost ≤
      25000 + 7000 * F.K_on + 420 * min F.K_on S.N_dh := by
  have hc0 : (a1sSendCheckLegCH S F).cost ≤ 12500 + 3500 * F.K_on + 210 * min F.K_on S.N_dh := by
    simp only [a1sSendCheckLegCH]; leg_cost_simp; omega
  have hr64 : (a1sSendCheckLegCH S F).queries (fun _ => 0) (sampR64W tlAuthSigDdh.hsmp) = 0 := by
    change (a1sSendCheckLegCH S F).queries (fun _ => 0) r64W = 0
    simp only [a1sSendCheckLegCH]; leg_q_simp
  have hcost := mapComp_cost_two_mul_le tlAuthSigDdh (a1sSendCheckLegCH S F)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- Atomic cost of the hoisted send leg `fgSend2ShadowCH`. -/
theorem fgSend2ShadowCH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))).cost ≤
      1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 174000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgSend2ShadowCH]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgSend2ShadowCH S { F with K_ro := 0 } opk).cost ≤
      86500 + 4000 * F.K_on + 5000 * min F.K_on S.N_dh := by
    clear hsplit
    cases opk <;> (simp only [fgSend2ShadowCH]; leg_cost_simp; wire_simp; omega)
  have hr64 : (fgSend2ShadowCH S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    cases opk <;> (simp only [fgSend2ShadowCH]; leg_q_simp)
  have hcost := mapComp_liftGdhComp_cost_le (fgSend2ShadowCH S { F with K_ro := 0 } opk)
  omega

local macro "core_sendH_simp" : tactic => `(tactic|
  simp only [fgCoreArm_sendH, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
    auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE, aNoneAtomicE,
    liftGdh1_cost, exprRename_cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Comp.cost, Expr.cost, Nat.zero_add, Nat.add_zero, Nat.zero_max])

set_option linter.unusedSimpArgs false in
private theorem fgCore_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).cost ≤
      paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 174150 := by
  have hC := fgSend2ShadowCH_cost_le S F opk; core_sendH_simp; omega

set_option linter.unusedSimpArgs false in
/-- The hoisted `a1g` send arm fits `a1g2Kind0ArmCostBoundH`. -/
theorem a1gArm_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).cost ≤ a1g2Kind0ArmCostBoundH S F := by
  have hW := a1gWrapCoreArm_cost_le F (Γ := [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy]) .v1
    (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_sendH_cost_le S F opk (Γ := [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy])
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1
    (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)).cost ≤ _
  simp only [a1g2Kind0ArmCostBoundH, Expr.v0, Expr.v1, Expr.cost] at hW hK ⊢
  omega

set_option linter.unusedSimpArgs false in
/-- The hoisted `a1s` send arm fits `a1s2Kind0ArmCostBoundH`. -/
theorem a1sArm_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).cost ≤ a1s2Kind0ArmCostBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  have hFrzC := a1sIsFrozenE_cost_le (Γ := Γ0) (.fst .v1)
  have hChkC := a1sSendCheckLegCH_atomic_cost_le S F
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := Γ2) (.fst .v3)
  let core := fgCoreArm_sendH S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
    (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  have hcC := fgCore_sendH_cost_le S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
    (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  change core.cost ≤ _ at hcC
  have hDelC := a1sDelegateCoreArm_cost_le F (Γ := Γ2) .v3 core
  change (Comp.ite (a1sIsFrozenE (.fst .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.bind (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0))
      (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
        (a1sDelegateCoreArm F .v3 core)))).cost ≤ _
  simp only [a1s2Kind0ArmCostBoundH, aNoneAtomicE, liftCs1_cost, Comp.cost, Nat.zero_add, Nat.add_zero,
    Nat.zero_max]
  simp only [a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.cost] at *; omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
