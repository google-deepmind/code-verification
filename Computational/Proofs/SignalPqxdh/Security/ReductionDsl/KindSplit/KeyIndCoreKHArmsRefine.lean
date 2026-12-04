/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimHelpers -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec

/-!
# Arm-Level Refinement of the Hoisted `KemShCr` Handlers (E8 lane A1)

Lifts the step-level refinements of `KeyIndCoreKHRefine` through the atomic arm wrappers
(`runAt*`, `mapComp tlPrimKeyInd`, `roShadowQueryC`) of `KeyIndCoreKH`. The kind-state lift
`liftK` applies `liftSc` to the embedded `shcrStTy` component and leaves the `roAvl` shadow alone.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift embedTy embedVal projVal embedEnv mapComp compRename embedVal_projVal projVal_embedVal
  mapComp_eval tlPrimKeyInd keyIndUnsupportedPrimW)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlSearchB192C avlInsertAtPathC avlRootE avlShapeE avlKvE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec (
  avlInsertAtPathC_eval_congr)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT SCS shcrStTy initQTy accQTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine (
  liftSc liftScs liftMid shcrInitiatePreRo_refine shcrInitiatePostRo_refine shcrResumePostRo_refine
  shcrAcceptPreRo_refine shcrAcceptPostRo_refine tryPause_refine)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrResumePostRoCH shcrAcceptPreRoCH
  shcrAcceptPostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePostCH
  shcrKindHandlePreCH shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  roAvlTy roListAtomicTy roListLegacyTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
  shcrKindStTy shcrRoListAtomicE shcrInitiatePreRoC shcrInitiatePostRoC shcrResumePostRoC
  shcrAcceptPreRoC shcrAcceptPostRoC shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK
  shcrKindHandlePostC shcrKindHandlePreC shcrKindResumeC shcrInitMidTy shcrAccMidTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  runAt2_eval runAt3_eval runAt4_eval runAt5_eval runAt6_eval stRoList)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimHelpers (
  shcrRoListAtomicE_eval)

/-! ## Kind-state lift -/

/-- `liftSc` on the embedded `shcrStTy` half of a `shcrKindStTy` value. -/
@[expose] def liftK (P : Primitives) (s : shcrKindStTy.denote) : shcrKindStTy.denote :=
  (embedVal shcrStTy (liftSc P (projVal shcrStTy s.1)), s.2)

/-! ## Generic helpers -/

section Generic

variable (P : Primitives)

private theorem avlSearchB192C_eval_nil' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ
      (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy
        (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) :
    (avlSearchB192C (I := I) cap tblE keyE).eval ρ =
      (avlSearchB192C (I := I) cap (.var .zero) (.var (.succ .zero))).eval
        (.cons (tblE.eval ρ) (.cons (keyE.eval ρ) .nil)) := by
  simp only [avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop]

/-- The environment-free `drKey96` sampler used by `roShadowQueryC tlPrimKeyInd`. -/
@[expose] def sampleDrKeyOC :=
  (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC
    (I := _root_.Computational.Proofs.SignalPqxdh.AtomicLift.aiPrim.toIface) rfl (Γ := [])).eval .nil

theorem sampleDrKey_eval_const {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC
      (I := _root_.Computational.Proofs.SignalPqxdh.AtomicLift.aiPrim.toIface) rfl).eval ρ =
      sampleDrKeyOC := by
  simp only [sampleDrKeyOC,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.samplePbytes32C,
    Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, aop, bind_assoc, pure_bind]
  rfl

/-- `roShadowQueryC` depends on its environment only through its three argument values. -/
theorem roShadowQueryC_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)} (cap : ℕ)
    (roE₁ : Expr pqAtomicOps Γ₁ roListAtomicTy) (tblE₁ : Expr pqAtomicOps Γ₁ roAvlTy)
    (secE₁ : Expr pqAtomicOps Γ₁ (PB 192)) (ρ₁ : Env Γ₁)
    (roE₂ : Expr pqAtomicOps Γ₂ roListAtomicTy) (tblE₂ : Expr pqAtomicOps Γ₂ roAvlTy)
    (secE₂ : Expr pqAtomicOps Γ₂ (PB 192)) (ρ₂ : Env Γ₂)
    (hRo : roE₁.eval ρ₁ = roE₂.eval ρ₂) (hTbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂)
    (hSec : secE₁.eval ρ₁ = secE₂.eval ρ₂) :
    (roShadowQueryC tlPrimKeyInd cap roE₁ tblE₁ secE₁).eval ρ₁ =
      (roShadowQueryC tlPrimKeyInd cap roE₂ tblE₂ secE₂).eval ρ₂ := by
  simp only [roShadowQueryC, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, aop, avlSearchB192C_eval_nil',
    avlInsertAtPathC_eval_congr, hRo, hTbl, hSec, sampleDrKey_eval_const]

/-- Transport of a primitive-eliminated refinement through `mapComp`. -/
theorem mapComp_refine {Γ Γ' : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (c' : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ' t)
    (hc' : c'.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (ρ : Env Γ) (ρ' : Env Γ') (f : t.denote → t.denote)
    (h : f <$> simulateQ (primElim0 P) (c.eval ρ) = simulateQ (primElim0 P) (c'.eval ρ')) :
    simulateQ (primElim0 P) ((mapComp tlPrimKeyInd c').eval (embedEnv ρ')) =
      embedVal t <$> (f <$> simulateQ (primElim0 P) (c.eval ρ)) := by
  rw [mapComp_eval tlPrimKeyInd c' hc', simulateQ_map, h]

end Generic

/-! ## Unsupported-query vanishing for the hoisted legs -/

section Unsup

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  acceptKeysC anyMV bindV bundleP8C caseOptV checkProvHC findHonestHC findMV honestPeerHC initQTy
  isGameOpkHC isGameSpkHC koskBundleOkPowsHC letV lookupSpkSkHC partnerHC qHkdfDerive96
  qIsCanonical qKemDecaps qKemEncaps qKemKeyGen qPow8 qSigPkGen qSigSign qSigVerify qX25519
  qX25519Base recordRespHC resolveSigPkHC sBytes32 sDrKey96 shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  preCheckHC checkSigsHC koskBundleOkHC koskSenderOkHC initFinishPostRoCH coreAcceptPreRoCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (initFinishPreRoC)

set_option linter.unusedSimpArgs false in
theorem tryPauseHC_unsup (S : Setup) (K : Nat) (opk : Bool) :
    (tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy])
      .zero .zero).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
    (Δ := [shcrStTy, initQTy]) .zero .zero).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  simp [tryPauseHC, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

set_option linter.unusedSimpArgs false in
theorem shcrInitiatePreRoCH_unsup (S : Setup) (K : Nat) (opk : Bool) :
    (shcrInitiatePreRoCH S K opk).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrInitiatePreRoCH S K opk).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  simp [shcrInitiatePreRoCH, tryPauseHC, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

set_option linter.unusedSimpArgs false in
theorem shcrInitiatePostRoCH_unsup (S : Setup) (K : Nat) :
    (shcrInitiatePostRoCH S K).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrInitiatePostRoCH S K).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  simp [shcrInitiatePostRoCH, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

set_option linter.unusedSimpArgs false in
theorem shcrResumePostRoCH_unsup (S : Setup) (K : Nat) :
    (shcrResumePostRoCH S K).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrResumePostRoCH S K).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  simp [shcrResumePostRoCH, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

set_option linter.unusedSimpArgs false in
theorem shcrAcceptPreRoCH_unsup (S : Setup) (K : Nat) (opk : Bool) :
    (shcrAcceptPreRoCH S K opk).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrAcceptPreRoCH S K opk).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  cases opk <;> simp [shcrAcceptPreRoCH, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

set_option linter.unusedSimpArgs false in
theorem shcrAcceptPostRoCH_unsup (S : Setup) (K : Nat) (opk : Bool) :
    (shcrAcceptPostRoCH S K opk).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrAcceptPostRoCH S K opk).queries keyIndUnsupportedPrimW (fun _ => 0) = 0
  simp [shcrAcceptPostRoCH, -sup_of_le_left, -sup_of_le_right, Comp.queries, letV, bindV, caseOptV, bundleP8C, preCheckHC, checkSigsHC,
    koskBundleOkHC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
    honestPeerHC, checkProvHC, koskBundleOkPowsHC, lookupSpkSkHC, partnerHC, recordRespHC,
    initFinishPreRoC, initFinishPostRoCH, coreAcceptPreRoCH, qPow8, findMV, anyMV, keyIndUnsupportedPrimW, qSigVerify,
    sBytes32, sDrKey96, qKemEncaps, qKemDecaps, qX25519, qX25519Base, acceptKeysC, qHkdfDerive96,
    qIsCanonical, qKemKeyGen, qSigSign, qSigPkGen]

end Unsup

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine
