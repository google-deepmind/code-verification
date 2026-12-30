/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.KindedDispatch
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.RoTableBudget -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost Bounds for Shadow-Indexed `KeyInd` Gap-DH Handlers

Proves closed-form `Comp.cost` and per-arm `costAt` upper bounds for the shadow-indexed `KeyInd`
Gap-DH random-oracle arm, online session arms, 14-way handlers (`gdhShadowHandleAtomic`,
`gdhShadowHandle2Atomic`), and clamped finishers (`gdhShadowFinishAtomic`, `gdhShadowFinish2Atomic`).
Exports the exact `atomicLiftCostSpec` metric bridge and quadratic finisher helper reused by
`KeyIndGapDhKHCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost

open OracleSpec
open _root_.SignalPqxdh (Setup Bytes F_X25519 KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.ReductionDsl (
  Ty Var Expr Comp Iface
  pqAtomicSig pqAtomicOps pqKeyIndCodec
  AtomicPureOp atomicPureOps
  PB drKeyT bits
)
open _root_.SignalPqxdh.LegacyCosted (
  B pqSig pqxdhOps pqPrimIface pqGapDhIface PSamp gapDhDdhOracle
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV caseSumV findMV foldMV
  fgPosTy fgPatchEntryTy simTy keyIndStateTy keyIndRespTy
  keyIndSessionEntryTy keyIndRespEntryTy spkBundleEntryTy
  paramsTy params2Ty initQTy accQTy
  fePos1 fePos2 fePos3 fePos4 feSs feDk feMk ddhQ ddhEqC ddhEqOptC
  liftBase eqB orE litB takeKB lenB natEq
  smBase smFgL smRaw smLog smPows smMk smUpd
  rDrKey
  wrapBase wrapSim wrapBase2 wrapSim2
  initPrinGdhB initPrinGdh2B corruptB genSpkGdhB genSpkGdh2B genOpkGdhB genOpkGdh2B
  testB revealB registerGdhB revealSpkB
  initDh1CandC respDh1CandC findMapStepC findMapStep2C
  entryMatchesC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlSearchResTy
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface aiOfIface aiGapDh aiSigDdh
  embedTy exprRename_cost compRename_cost
  aop mapOpExpr mapExpr mapSamp mapComp
  tlGapDhKeyInd tlSigDdhKeyInd
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.RoTableBudget (
  roTableKappa roTableStepCost
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  atomicRNoneE
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  runAt2_cost runAt3_cost runAt4_cost keyIndPayExprs_cost_le
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels
  seqFgEntryTy fgSessCtrTy roPosPackTy
  fgPatchShadowC sessScanMinPredC fgSessScanC fgSessScanPackC
  roParsedPrePos160C roParsedPrePos192C
  gdhFinishK gdhFinish2K
  fgRoValAtomicTy rawRoValAtomicTy fgShadowAtomicTy simShadowAtomicTy
  gdhShadowStateAtomicTy gdhShadowState2AtomicTy
  genSpkGdhActiveKB initiateGdhShadowB initiateGdh2ShadowB initiateGdhActiveShadowInnerB
  acceptOpkGdhCoreShadowB acceptOpkGdhShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  GdhAtomicLift gdhLift2Key gdhLift1Key liftGdhAtomic
  runAt1 sampleDrKey96LiftC
  roNotPrefixE roLenEqE seqFgEntryDkE roHitRespSimE rawMissRespSimE parsedMissRespSimE
  roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC roParsedShadowAtomicC
  liftKind0NoFgArm liftKind0SessArm liftKind1RoArm wrapSimSessArm wrapNoFgArm
  gdhShadowHandle2Atomic gdhShadowHandleAtomic gdhShadowFinish2Atomic gdhShadowFinishAtomic
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec
)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  AstCostSpec astExprW astCompW
)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## Section 1: `StdGdhLift` and Exact `atomicLiftCostSpec` Bridge -/

theorem liftGdhAtomic_gdhLift1Key_cost_eq {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (liftGdhAtomic gdhLift1Key c).cost = (liftGdhAtomic gdhLift2Key c).cost := by
  simp only [liftGdhAtomic, gdhLift1Key, gdhLift2Key]
  induction c with
  | ret _ => rfl
  | sample s _ =>
    change (mapSamp aiSigDdh s).cost = (mapSamp aiGapDh s).cost
    cases s <;> rfl
  | query g _ =>
    cases g with
    | inl t => cases t <;> rfl
    | inr u =>
      cases u
      rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [liftGdhComp, mapComp, Comp.cost, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [liftGdhComp, mapComp, Comp.cost, ih]

/-- Typeclass witnessing that `gl : GdhAtomicLift A` has the same syntactic `Comp.cost` as `gdhLift2Key`. -/
class StdGdhLift {ι : Type} {T : OracleSpec ι} {A : AtomicIface T} (gl : GdhAtomicLift A) : Prop where
  cost_eq_twoKey : ∀ {Γ : List PT} {τ : PT} (c : Comp pqxdhOps pqGapDhIface Γ τ),
    (liftGdhAtomic gl c).cost = (liftGdhAtomic gdhLift2Key c).cost

instance instStdGdhLift2Key : StdGdhLift gdhLift2Key := ⟨fun _ => rfl⟩
instance instStdGdhLift1Key : StdGdhLift gdhLift1Key := ⟨liftGdhAtomic_gdhLift1Key_cost_eq⟩

/-- Atomic `pqAtomicOps` step cost of `mapOpExpr o` for each legacy `pqxdhOps` operator. -/
@[expose] def pqOpAtomicCost : pqxdhOps.Op → ℕ
  | .inl (.lit w v) => AtomicPureOp.cost 0 (.pbytesLit w v)
  | .inl (.cat m n) => AtomicPureOp.cost 0 (.pbytesCat m n)
  | .inl (.cons b w) => AtomicPureOp.cost 0 (.pbytesCons b w)
  | .inl (.widen w d) => AtomicPureOp.cost 0 (.pbytesWiden w d)
  | .inl (.takeK w k) => AtomicPureOp.cost 0 (.pbytesTakeK w k)
  | .inl (.take w) => AtomicPureOp.cost 0 (.pbytesTake w)
  | .inl (.drop w) => AtomicPureOp.cost 0 (.pbytesDrop w)
  | .inl (.len w) => AtomicPureOp.cost 0 (.pbytesLen w)
  | .inl (.eq m n) => AtomicPureOp.cost 0 (.pbytesEq m n)
  | .inl .varint => AtomicPureOp.cost 0 .pbVarint
  | .inr (.lit k) => AtomicPureOp.cost 0 (.pu32Lit k)
  | .inr .ofNat => AtomicPureOp.cost 0 .pu32OfNat
  | .inr .toNat => AtomicPureOp.cost 0 .pu32ToNat
  | .inr .eq => AtomicPureOp.cost 0 .pu32Eq

/-- Atomic `Comp.cost` of `mapSamp aiGapDh s` for each legacy `PSamp` tag. -/
@[expose] def pqSampAtomicCost (s : PSamp) : ℕ :=
  (mapSamp aiGapDh (Γ := []) s).cost

/-- `AstCostSpec` matching `mapExpr` step cost and upper-bounding `mapComp` step cost on `I`. -/
@[expose] def atomicLiftCostSpec {ι : Type} {T : OracleSpec ι}
    (I : Iface pqSig T) (cSamp : I.smp.Samp → ℕ) : AstCostSpec pqSig pqxdhOps I :=
  { dslCostSpec (O := pqxdhOps) I with cOp := pqOpAtomicCost, cSample := cSamp }

/-- Canonical atomic-lift `AstCostSpec` for `pqGapDhIface` (shared with `KeyIndGapDhKHCost`). -/
abbrev gdhAtomicSpec : AstCostSpec pqSig pqxdhOps pqGapDhIface :=
  atomicLiftCostSpec pqGapDhIface pqSampAtomicCost

/-- Canonical atomic-lift `AstCostSpec` for `pqPrimIface` (shared with `KeyIndGapDhKHCost`). -/
abbrev primAtomicSpec : AstCostSpec pqSig pqxdhOps pqPrimIface :=
  atomicLiftCostSpec pqPrimIface pqSampAtomicCost

private theorem mapOpExpr_cost {Γ : List (Ty pqAtomicSig)} (o : pqxdhOps.Op)
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    (mapOpExpr o a).cost = a.cost + pqOpAtomicCost o := by
  rcases o with o | o <;> cases o <;> rfl

/-- Exact identity `(mapExpr e).cost = astExprW (atomicLiftCostSpec I cSamp) e`. -/
theorem mapExpr_cost_eq_astW {ι : Type} {T : OracleSpec ι}
    (I : Iface pqSig T) (cSamp : I.smp.Samp → ℕ) {Γ : List PT} {τ : PT}
    (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost = astExprW (atomicLiftCostSpec I cSamp) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    simp only [mapExpr, mapOpExpr_cost, astExprW, atomicLiftCostSpec, iha]
    omega
  | findB k _ _ iha ihb | anyB k _ _ iha ihb | mapB k _ _ iha ihb =>
    simp only [mapExpr, Expr.cost, astExprW, iha, ihb]
    change _ = (k + 1) + _ + k * _
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | foldrB k _ _ _ iha ihb ihc =>
    simp only [mapExpr, Expr.cost, astExprW, iha, ihb, ihc]
    change _ = (k + 1) + _ + _ + k * _
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | _ =>
    simp only [mapExpr, Expr.cost, astExprW, *]
    dsimp only [atomicLiftCostSpec, dslCostSpec]
    omega

private theorem mapExpr_cost_eq_gdhAstW {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost = astExprW gdhAtomicSpec e :=
  mapExpr_cost_eq_astW pqGapDhIface pqSampAtomicCost e

private theorem mapSamp_aiGapDh_cost {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    (mapSamp aiGapDh (Γ := Γ) s).cost = pqSampAtomicCost s := by
  cases s <;> rfl

/-- Upper bound `(liftGdhAtomic gl c).cost ≤ astCompW gdhAtomicSpec c` (shared with `KeyIndGapDhKHCost`). -/
theorem liftGdhAtomic_cost_le_astW {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (liftGdhAtomic gl c).cost ≤ astCompW gdhAtomicSpec c := by
  rw [StdGdhLift.cost_eq_twoKey]
  dsimp only [liftGdhAtomic, gdhLift2Key]
  induction c with
  | ret e =>
    change (mapExpr e).cost + 1 ≤ 1 + astExprW gdhAtomicSpec e
    rw [mapExpr_cost_eq_gdhAstW]
    omega
  | sample s e =>
    change (mapSamp aiGapDh s).cost ≤ pqSampAtomicCost s + astExprW gdhAtomicSpec e
    rw [mapSamp_aiGapDh_cost]
    exact Nat.le_add_right _ _
  | query g e =>
    have hq := tlGapDhKeyInd.cost_le g (mapExpr e)
    rw [mapExpr_cost_eq_gdhAstW e] at hq
    change (tlGapDhKeyInd.mapQuery g (mapExpr e)).cost ≤
      pqGapDhIface.qCost g + astExprW gdhAtomicSpec e
    omega
  | bind _ _ ih1 ih2 =>
    change _ + _ + 1 ≤ 1 + _ + _
    omega
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    change (mapExpr e).cost + max _ _ + 1 ≤ 1 + astExprW gdhAtomicSpec e + max _ _
    rw [mapExpr_cost_eq_gdhAstW]
    omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    change (mapExpr e).cost + n * (_ + 1) + 1 ≤ (n + 1) + astExprW gdhAtomicSpec e + n * _
    rw [mapExpr_cost_eq_gdhAstW, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n ih
    omega
  | consumeFirstM n l _ mk ih =>
    change (mapExpr l).cost + n * (_ + (mapExpr mk).cost + 1) + 1 ≤
      (n + 1) + astExprW gdhAtomicSpec l + n * (_ + astExprW gdhAtomicSpec mk)
    rw [mapExpr_cost_eq_gdhAstW l, mapExpr_cost_eq_gdhAstW mk, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n (Nat.add_le_add_right ih (astExprW gdhAtomicSpec mk))
    omega
  | foldM n l z _ ih =>
    change (mapExpr l).cost + (mapExpr z).cost + n * (_ + 1) + 1 ≤
      (n + 1) + astExprW gdhAtomicSpec l + astExprW gdhAtomicSpec z + n * _
    rw [mapExpr_cost_eq_gdhAstW l, mapExpr_cost_eq_gdhAstW z, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n ih
    omega

/-- `liftBase` (`gPrim`) preserves `astCompW` from `gdhAtomicSpec` to `primAtomicSpec`. -/
theorem astW_atomicLift_liftBase {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompW gdhAtomicSpec (liftBase (C := gapDhDdhOracle) c) =
      astCompW primAtomicSpec c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprW gdhAtomicSpec e = astExprW primAtomicSpec e := fun e =>
    (mapExpr_cost_eq_astW pqGapDhIface pqSampAtomicCost e).symm.trans
      (mapExpr_cost_eq_astW pqPrimIface pqSampAtomicCost e)
  induction c
  all_goals
    simp only [liftBase, astCompW, *]
    rfl

@[local simp] private theorem runAt1_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (c : Comp pqAtomicOps I [A] R) :
    (runAt1 aE c).cost = aE.cost + c.cost + 2 := by
  simp only [runAt1, Comp.cost, compRename_cost]
  omega

@[local simp] private theorem mapExpr_v_cost {Γ Δ : List PT} {τ : PT} [Ext Γ Δ] (x : Var Γ τ) :
    (mapExpr (v (Δ := Δ) x)).cost = 1 := rfl

/-! ## Section 2: Exact Scan-Predicate Costs & Random-Oracle Arm Bounds -/

theorem ddhEqC_atomic_cost_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT}
    (p1 p2 : Expr pqxdhOps Γ fgPosTy) :
    (liftGdhAtomic gl (ddhEqC p1 p2)).cost = (mapExpr p1).cost + (mapExpr p2).cost + 305 := by
  rw [StdGdhLift.cost_eq_twoKey]
  simp only [liftGdhAtomic, gdhLift2Key, ddhEqC, orE, letV, caseSumV, eqB, ddhQ, v,
    mapComp, mapExpr, mapOpExpr, tlGapDhKeyInd, aop,
    Comp.cost, Expr.cost, aiGapDh, aiOfIface,
    _root_.SignalPqxdh.Costed.pqGapDhIface, _root_.SignalPqxdh.Costed.pqChalIface,
    _root_.SignalPqxdh.Costed.gapDhDdhOracle,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat]
  omega

theorem ddhEqOptC_atomic_cost_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT}
    (p1? p2? : Expr pqxdhOps Γ (.opt fgPosTy)) :
    (liftGdhAtomic gl (ddhEqOptC p1? p2?)).cost =
      (mapExpr p1?).cost + (mapExpr p2?).cost + 316 := by
  rw [StdGdhLift.cost_eq_twoKey]
  have hDdh := fun {Δ : List PT} (x y : Expr pqxdhOps Δ fgPosTy) =>
    ddhEqC_atomic_cost_eq gdhLift2Key x y
  simp only [liftGdhAtomic, gdhLift2Key] at hDdh ⊢
  simp only [ddhEqOptC, letV, caseOptV, v, mapComp, mapExpr, Comp.cost, Expr.cost, hDdh]
  omega

theorem entryMatchesC_atomic_cost_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32)) (e : Var Δ fgPatchEntryTy) :
    (liftGdhAtomic gl (entryMatchesC pos1 pos2 pos3 pos4? ss e)).cost = 1335 := by
  rw [StdGdhLift.cost_eq_twoKey]
  have hDdh := fun {Δ' : List PT} (x y : Expr pqxdhOps Δ' fgPosTy) =>
    ddhEqC_atomic_cost_eq gdhLift2Key x y
  have hDdhOpt := fun {Δ' : List PT} (x y : Expr pqxdhOps Δ' (.opt fgPosTy)) =>
    ddhEqOptC_atomic_cost_eq gdhLift2Key x y
  simp only [liftGdhAtomic, gdhLift2Key] at hDdh hDdhOpt ⊢
  simp only [entryMatchesC, bindV, fePos1, fePos2, fePos3, fePos4, feSs, eqB,
    mapComp, mapExpr, mapOpExpr, aop, hDdh, hDdhOpt, mapExpr_v_cost,
    Comp.cost, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat]
  omega

theorem sessScanMinPredC_atomic_cost_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₀ Δ] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (minIdx : Var Γ₀ .nat) (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32)) (se : Var Δ seqFgEntryTy) :
    (liftGdhAtomic gl (sessScanMinPredC minIdx pos1 pos2 pos3 pos4? ss se)).cost = 1344 := by
  rw [StdGdhLift.cost_eq_twoKey]
  have hEm := entryMatchesC_atomic_cost_eq gdhLift2Key pos1 pos2 pos3 pos4? ss
    (Δ := fgPatchEntryTy :: Δ) .zero
  simp only [liftGdhAtomic, gdhLift2Key] at hEm ⊢
  simp only [sessScanMinPredC, letV, mapComp, mapExpr, mapExpr_v_cost, Comp.cost, Expr.cost, hEm]
  omega

theorem keyInd_gpair_sum_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₀ Δ] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (minIdx : Var Γ₀ .nat) (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32)) (se : Var Δ seqFgEntryTy)
    (e : Var Δ fgPatchEntryTy) :
    ((liftGdhAtomic gl (sessScanMinPredC minIdx pos1 pos2 pos3 pos4? ss se)).cost + 1) +
    ((liftGdhAtomic gl (entryMatchesC pos1 pos2 pos3 pos4? ss e)).cost + 1) = 2681 := by
  rw [sessScanMinPredC_atomic_cost_eq, entryMatchesC_atomic_cost_eq]

theorem fgSessScanPackC_atomic_cost_eq {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (kOn : ℕ) :
    (liftGdhAtomic gl (fgSessScanPackC kOn)).cost = 1345 * kOn + 31 := by
  rw [StdGdhLift.cost_eq_twoKey]
  have hPred := fun {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
      [Ext Γ₀ Δ] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
      (m : Var Γ₀ .nat) (p1 : Var Γ₁ fgPosTy) (p2 : Var Γ₂ fgPosTy) (p3 : Var Γ₃ fgPosTy)
      (p4 : Var Γ₄ (.opt fgPosTy)) (s : Var Γ₅ (B 32)) (se : Var Δ seqFgEntryTy) =>
    sessScanMinPredC_atomic_cost_eq gdhLift2Key m p1 p2 p3 p4 s se
  simp only [liftGdhAtomic, gdhLift2Key] at hPred ⊢
  simp only [fgSessScanPackC, fgSessScanC, letV, findMV,
    mapComp, mapExpr, mapExpr_v_cost, Comp.cost, Expr.cost, hPred]
  omega

theorem sessScanMinPredAtomic_per_entry_cost_le
    {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₀ Δ] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (minIdx : Var Γ₀ .nat)
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (se : Var Δ seqFgEntryTy) :
    (mapComp tlSigDdhKeyInd (liftGdhComp (sessScanMinPredC minIdx pos1 pos2 pos3 pos4? ss se))).cost + 1 ≤
      3811 := by
  have h := sessScanMinPredC_atomic_cost_eq gdhLift1Key minIdx pos1 pos2 pos3 pos4? ss se
  simp only [liftGdhAtomic, gdhLift1Key] at h
  omega

theorem fgPatchShadowAtomic_per_entry_cost_le
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (e : Var Δ fgPatchEntryTy) :
    (mapComp tlSigDdhKeyInd (liftGdhComp (entryMatchesC pos1 pos2 pos3 pos4? ss e))).cost + 1 ≤
      3796 := by
  have h := entryMatchesC_atomic_cost_eq gdhLift1Key pos1 pos2 pos3 pos4? ss e
  simp only [liftGdhAtomic, gdhLift1Key] at h
  omega

/-- Bounds the combined per-entry scan cost of `sessScanMinPredC` and `entryMatchesC` by `2 ^ 13`. -/
theorem keyInd_gpair_sum_le_8192
    {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₀ Δ] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (minIdx : Var Γ₀ .nat)
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (se : Var Δ seqFgEntryTy) (e : Var Δ fgPatchEntryTy) :
    ((mapComp tlSigDdhKeyInd (liftGdhComp (sessScanMinPredC minIdx pos1 pos2 pos3 pos4? ss se))).cost + 1) +
    ((mapComp tlSigDdhKeyInd (liftGdhComp (entryMatchesC pos1 pos2 pos3 pos4? ss e))).cost + 1) ≤
      2 ^ 13 := by
  have ha := sessScanMinPredAtomic_per_entry_cost_le minIdx pos1 pos2 pos3 pos4? ss se
  have hb := fgPatchShadowAtomic_per_entry_cost_le pos1 pos2 pos3 pos4? ss e
  omega

/-- `CryptoVerification.E2E.ofU8` preserves `BEq` on byte lists, preventing cross-length collisions
    in `B 192` AVL keys. -/
theorem avlKey_ofU8_beq_eq (sec sec' : Bytes) :
    (CryptoVerification.E2E.ofU8 sec == CryptoVerification.E2E.ofU8 sec') = (sec == sec') :=
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec.ofU8_beq_eq sec sec'

theorem sampleDrKey96LiftC_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List (Ty pqAtomicSig)} :
    (sampleDrKey96LiftC gl (Γ := Γ)).cost ≤ 200 := by
  rw [sampleDrKey96LiftC, compRename_cost, StdGdhLift.cost_eq_twoKey]
  decide

theorem roParsedPrePos160C_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] :
    (liftGdhAtomic gl (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero)).cost ≤ 5000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem roParsedPrePos192C_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] :
    (liftGdhAtomic gl (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero)).cost ≤ 6000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem roRawFallbackShadowAtomicC_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (f : KeyIndKFuels) :
    (roRawFallbackShadowAtomicC gl f).cost ≤ 4420 * bits f.kAvl + 1600 := by
  have hSmp := sampleDrKey96LiftC_cost_le gl
    (Γ := avlSearchResTy rawRoValAtomicTy :: [simShadowAtomicTy, PB 192])
  have hSrch := avlSearchB192C_cost_le (I := A.toIface) f.kAvl
    (Γ := [simShadowAtomicTy, PB 192]) (V := rawRoValAtomicTy)
    (.snd (.snd (.snd (.snd .v0)))) (aop (.pbytesToBytes 192) .v1)
  have hIns := avlInsertAtPathC_cost_le (I := A.toIface) f.kAvl
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) :: avlSearchResTy rawRoValAtomicTy ::
      [simShadowAtomicTy, PB 192])
    (.snd (.snd (.snd (.snd .v2)))) (.snd .v1) (aop (.pbytesToBytes 192) .v3) .v0
  simp only [roRawFallbackShadowAtomicC, rawMissRespSimE, roHitRespSimE,
    smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, rDrKey, v,
    mapExpr, runAt3_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    aop, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat] at hSrch hIns ⊢
  omega

theorem roParsedPostPosShadowAtomicC_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (f : KeyIndKFuels) :
    (roParsedPostPosShadowAtomicC gl f).cost ≤ 4420 * bits f.kAvl + 1345 * f.kOn + 2100 := by
  have hScan := fgSessScanPackC_atomic_cost_eq gl f.kOn
  have hSmp := sampleDrKey96LiftC_cost_le gl
    (Γ := .opt (embedTy seqFgEntryTy) :: avlSearchResTy fgRoValAtomicTy ::
      [embedTy roPosPackTy, simShadowAtomicTy, PB 192])
  have hSrch := avlSearchB192C_cost_le (I := A.toIface) f.kAvl
    (Γ := [embedTy roPosPackTy, simShadowAtomicTy, PB 192]) (V := fgRoValAtomicTy)
    (.fst (.snd (.snd (.snd .v1)))) (aop (.pbytesToBytes 192) .v2)
  have hIns := avlInsertAtPathC_cost_le (I := A.toIface) f.kAvl
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) :: .opt (embedTy seqFgEntryTy) ::
      avlSearchResTy fgRoValAtomicTy :: [embedTy roPosPackTy, simShadowAtomicTy, PB 192])
    (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd .v2)
    (aop (.pbytesToBytes 192) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.pair .v0 (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
  have hB0 : bits 0 = 1 := rfl
  have hB1 : bits 1 = 1 := rfl
  simp only [roParsedPostPosShadowAtomicC, parsedMissRespSimE, roHitRespSimE, seqFgEntryDkE,
    feMk, feDk, smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, rDrKey, v,
    mapExpr, exprRename_cost, runAt3_cost, runAt4_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    aop, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat, hB0, hB1,
    hScan] at hSrch hIns ⊢
  omega

theorem roParsedShadowAtomicC_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gl f).cost ≤ 4420 * bits f.kAvl + 1345 * f.kOn + 8600 := by
  have hRaw := roRawFallbackShadowAtomicC_cost_le gl f
  have hPost := roParsedPostPosShadowAtomicC_cost_le gl f
  have h160 := roParsedPrePos160C_atomic_cost_le gl
  have h192 := roParsedPrePos192C_atomic_cost_le gl
  have hF : F_X25519.length = 32 := rfl
  have hB160 : bits 160 = 8 := by decide
  have hB192 : bits 192 = 8 := by decide
  simp only [roParsedShadowAtomicC, roNotPrefixE, roLenEqE, eqB, takeKB, litB, lenB, natEq, v,
    mapExpr, mapOpExpr, exprRename_cost, runAt1_cost, runAt3_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    aop, pqAtomicOps, atomicPureOps, AtomicPureOp.cost, PNat.val_ofNat, hF, hB160, hB192]
  omega

theorem liftKind1RoArm_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) {paTy : PT} :
    (liftKind1RoArm gl S f (paTy := paTy)).cost ≤
      4420 * bits f.kAvl + 1345 * f.kOn + 8630 := by
  have hRo := roParsedShadowAtomicC_cost_le gl f
  simp only [liftKind1RoArm, runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

/-- Bounds `roParsedShadowAtomicC` cost by `roTableStepCost roTableKappa f.kAvl + 1345 * f.kOn`. -/
theorem roParsedShadowAtomicC_cost_le_budget {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gl f).cost ≤
      roTableStepCost roTableKappa f.kAvl + 1345 * f.kOn := by
  have h := roParsedShadowAtomicC_cost_le gl f
  simp only [roTableStepCost, roTableKappa]
  omega

/-! ## Section 3: Online Session Legs via `atomicLiftCostSpec` + `auto_ast` -/

theorem fgPatchShadowC_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (liftGdhAtomic gl (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr)).cost ≤
      1336 * kFg + (mapExpr fgL).cost + (mapExpr fgSess).cost + (mapExpr ctr).cost + 350 := by
  have _hG := @astW_atomicLift_liftBase
  rw [mapExpr_cost_eq_gdhAstW fgL, mapExpr_cost_eq_gdhAstW fgSess, mapExpr_cost_eq_gdhAstW ctr]
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem genSpkGdhActiveKB_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (kOn : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) :
    (liftGdhAtomic gl (genSpkGdhActiveKB (Δ := Δ) kOn pa sm bSt x)).cost ≤ 200 * kOn + 30000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem initiateGdh2ShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdh2ShadowB S f (Δ := Δ) pa sm bSt fgSh hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem initiateGdhShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdhShadowB S f (Δ := Δ) pa sm bSt fgSh hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        27000 * min f.kOn S.N_sess_tot + 10 * bits S.N_dh + 55000 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hs : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have _hB : bits S.N_dh = Nat.log 2 S.N_dh + 1 := rfl
  have _c3 := Nat.log_mono_right (b := 2) (show S.N_send_opk.min S.N_send_opk_tot ≤ S.N_dh from
    le_trans (Nat.min_le_right _ _) (by omega))
  have _c4 := Nat.log_mono_right (b := 2) (show S.N_send_opk_tot ≤ S.N_dh by omega)
  have _c5 := Nat.log_mono_right (b := 2) (show S.N_send_no_opk.min S.N_send_no_opk_tot ≤ S.N_dh from
    le_trans (Nat.min_le_right _ _) (by omega))
  have _c6 := Nat.log_mono_right (b := 2) (show S.N_send_tot ≤ S.N_dh by omega)
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem initiateGdhActiveShadowInnerB_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdhActiveShadowInnerB S f (Δ := Δ)
        pa sm bSt fgSh sendOpkCnt hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptOpkGdhCoreShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdhCoreShadowB S f (Δ := Δ) opkModeB sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptOpkGdhShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdhShadowB S f (Δ := Δ) pa sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptOpkGdh2ShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdh2ShadowB S f (Δ := Δ) pa sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptNoOpkGdhShadowB_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptNoOpkGdhShadowB S f (Δ := Δ) sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

/-! ## Section 4: 14-Way Shadow-Indexed Handlers (`gdhShadowHandle{2,}Atomic`) -/

private theorem liftKind0NoFgArm_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup)
    {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps pqGapDhIface [stTy, qPayTy] (.prod keyIndRespTy stTy))
    {Bp Ba B : ℕ} (hPay : payE.cost ≤ Bp) (hArm : astCompW gdhAtomicSpec arm ≤ Ba)
    (hB : Bp + Ba + 20 ≤ B) :
    (liftKind0NoFgArm gl S payE arm).cost ≤ B := by
  have hL := (liftGdhAtomic_cost_le_astW gl arm).trans hArm
  simp only [liftKind0NoFgArm, runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem liftKind0SessArm_wrap_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup)
    {paTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy (.prod paTy simTy)) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (body : Var [paTy, .prod paTy simTy, .prod (.prod paTy simTy) fgSessCtrTy, qPayTy] paTy →
      Var [simTy, paTy, .prod paTy simTy, .prod (.prod paTy simTy) fgSessCtrTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, paTy, .prod paTy simTy,
        .prod (.prod paTy simTy) fgSessCtrTy, qPayTy] keyIndStateTy →
      Var [fgSessCtrTy, keyIndStateTy, simTy, paTy, .prod paTy simTy,
        .prod (.prod paTy simTy) fgSessCtrTy, qPayTy] fgSessCtrTy →
      Var [.prod (.prod paTy simTy) fgSessCtrTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [fgSessCtrTy, keyIndStateTy, simTy, paTy, .prod paTy simTy,
          .prod (.prod paTy simTy) fgSessCtrTy, qPayTy]
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    {Bp Bb B : ℕ} (hPay : payE.cost ≤ Bp)
    (hb : (liftGdhAtomic gl (body .zero .zero .zero .zero (.succ .zero))).cost ≤ Bb)
    (hB : Bp + Bb + 130 ≤ B) :
    (liftKind0SessArm gl S payE (wrapSimSessArm body)).cost ≤ B := by
  have hWrap : (liftGdhAtomic gl (wrapSimSessArm body)).cost ≤ Bb + 85 := by
    rw [StdGdhLift.cost_eq_twoKey] at hb ⊢
    simp only [wrapSimSessArm, liftGdhAtomic, gdhLift2Key, letV, bindV, smBase,
      mapComp, mapExpr, v, Comp.cost, Expr.cost] at hb ⊢
    omega
  simp only [liftKind0SessArm, runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem retAtomicRNone_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (S : Setup) {St : Ty pqAtomicSig} {B : ℕ} (hB : 10 ≤ B) :
    (Comp.ret (.pair (atomicRNoneE (S := S)) .v1) :
      Comp pqAtomicOps A.toIface [.unit, St, (pqKeyIndCodec S).Q]
        (.prod (pqKeyIndCodec S).R St)).cost ≤ B := by
  simp only [atomicRNoneE, Comp.cost, Expr.cost, Expr.v1]
  omega

private theorem gdhNoFgArms2_astW_le (kOn : ℕ) :
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt u => wrapSim2 pa (initPrinGdh2B kOn pa sm bSt u)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt u => wrapBase2 pa sm (corruptB kOn bSt u)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapSim2 pa (genSpkGdh2B kOn pa sm bSt x)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B kOn pa sm bSt x)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sid => wrapBase2 pa sm (testB kOn bSt sid)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sid => wrapBase2 pa sm (revealB kOn bSt sid)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)) ≤
      12000 * kOn + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapBase2 pa sm (revealSpkB kOn bSt x)) ≤
      12000 * kOn + 54000 := by
  have _hG := @astW_atomicLift_liftBase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals auto_ast

private theorem gdhNoFgArms_astW_le (S : Setup) (kOn : ℕ) :
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt u => wrapSim pa (initPrinGdhB kOn pa sm bSt u)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt u => wrapBase pa sm (corruptB kOn bSt u)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapSim pa (genSpkGdhB S kOn pa sm bSt x)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapSim pa (genOpkGdhB S kOn pa sm bSt x)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sid => wrapBase pa sm (testB kOn bSt sid)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sid => wrapBase pa sm (revealB kOn bSt sid)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt sk => wrapSim pa (registerGdhB sm bSt sk)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 ∧
    astCompW gdhAtomicSpec (wrapNoFgArm fun pa sm bSt x => wrapBase pa sm (revealSpkB kOn bSt x)) ≤
      12000 * kOn + 9 * bits S.N_dh + 54000 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have _hB : bits S.N_dh = Nat.log 2 S.N_dh + 1 := rfl
  have _cSpk := Nat.log_mono_right (b := 2) (show S.N_recv.min S.N_spk_tot ≤ S.N_dh from
    le_trans (Nat.min_le_right _ _) (by omega))
  have _cOpk := Nat.log_mono_right (b := 2) (show S.N_opk.min S.N_opk_tot ≤ S.N_dh from
    le_trans (Nat.min_le_right _ _) (by omega))
  have _hG := @astW_atomicLift_liftBase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals auto_ast

/-- Random-oracle `costAt` bound for tuple-keyed `gdhShadowHandle2Atomic`. -/
theorem gdhShadowHandle2Atomic_costAt_ro_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    (st : gdhShadowState2AtomicTy.denote) (sec : List UInt8) :
    (gdhShadowHandle2Atomic gl S f).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤
      4420 * bits f.kAvl + 1345 * f.kOn + 8650 := by
  have hRo := liftKind1RoArm_cost_le gl S f (paTy := params2Ty)
  dsimp only [gdhShadowHandle2Atomic]
  refine Nat.le_trans (dispatchKeyIndQ_ro_costAt_le S st sec
    _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  omega

/-- Random-oracle `costAt` bound for stage-1 `gdhShadowHandleAtomic`. -/
theorem gdhShadowHandleAtomic_costAt_ro_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    (st : gdhShadowStateAtomicTy.denote) (sec : List UInt8) :
    (gdhShadowHandleAtomic gl S f).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤
      4420 * bits f.kAvl + 1345 * f.kOn + 8650 := by
  have hRo := liftKind1RoArm_cost_le gl S f (paTy := paramsTy)
  dsimp only [gdhShadowHandleAtomic]
  refine Nat.le_trans (dispatchKeyIndQ_ro_costAt_le S st sec
    _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  omega

/-- Online-query `costAt` bound for tuple-keyed `gdhShadowHandle2Atomic`. -/
theorem gdhShadowHandle2Atomic_costAt_online_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    (st : gdhShadowState2AtomicTy.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩) :
    (gdhShadowHandle2Atomic gl S f).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
        23500 * min f.kOn S.N_sess_tot + 56000 := by
  let B := 1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
    23500 * min f.kOn S.N_sess_tot + 55900
  have ⟨hBNoFg, hBInit, hBAcc, hBAccN, hBNone, hBFin⟩ :
      40 + (12000 * f.kOn + 54000) + 20 ≤ B ∧
      40 + (1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000) + 130 ≤ B ∧
      40 + (1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050) + 130 ≤ B ∧
      40 + (1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000) + 130 ≤ B ∧
      10 ≤ B ∧
      B + 26 + 64 ≤ 1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
        23500 * min f.kOn S.N_sess_tot + 56000 := by
    dsimp only [B]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases gdhNoFgArms2_astW_le f.kOn with ⟨hA1, hA2, hA3, hA4, hA9, hA12, hA13, hA14⟩
  rcases keyIndPayExprs_cost_le S (A := gdhShadowState2AtomicTy) S.N_send_opk S.N_opk with
    ⟨hP1, hPP, hPT, hPS, hPI1, hPA1, _, hPV0⟩
  rcases keyIndPayExprs_cost_le S (A := gdhShadowState2AtomicTy) S.N_send_no_opk S.N_no_opk with
    ⟨_, _, _, _, hPI2, hPA2, _, _⟩
  dsimp only [gdhShadowHandle2Atomic]
  refine Nat.le_trans (Nat.add_le_add_right
    (dispatchKeyIndQ_online_costAt_le S B st q hq _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (liftKind0NoFgArm_cost_le gl S _ _ hP1 hA1 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hP1 hA2 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPP hA3 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPT hA4 hBNoFg)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPI1
        (initiateGdh2ShadowB_atomic_cost_le gl S f .zero .zero .zero .zero true (.succ .zero)) hBInit)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPI2
        (initiateGdh2ShadowB_atomic_cost_le gl S f .zero .zero .zero .zero false (.succ .zero)) hBInit)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPA1
        (acceptOpkGdh2ShadowB_atomic_cost_le gl S f .zero .zero .zero .zero (.succ .zero)) hBAcc)
      (liftKind0SessArm_wrap_cost_le gl S (paTy := params2Ty) _ _ hPA2
        (acceptNoOpkGdhShadowB_atomic_cost_le gl S f .zero .zero .zero (.succ .zero)) hBAccN)
      (liftKind0NoFgArm_cost_le gl S _ _ hPS hA9 hBNoFg)
      (retAtomicRNone_cost_le S hBNone)
      (liftKind0NoFgArm_cost_le gl S _ _ hPS hA12 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPV0 hA13 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPP hA14 hBNoFg)) _) hBFin

/-- Online-query `costAt` bound for stage-1 `gdhShadowHandleAtomic`. -/
theorem gdhShadowHandleAtomic_costAt_online_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    (st : gdhShadowStateAtomicTy.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩) :
    (gdhShadowHandleAtomic gl S f).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
        27500 * min f.kOn S.N_sess_tot + 10 * bits S.N_dh + 56000 := by
  let B := 1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
    27500 * min f.kOn S.N_sess_tot + 10 * bits S.N_dh + 55900
  have ⟨hBNoFg, hBInit, hBAcc, hBAccN, hBNone, hBFin⟩ :
      40 + (12000 * f.kOn + 9 * bits S.N_dh + 54000) + 20 ≤ B ∧
      40 + (1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        27000 * min f.kOn S.N_sess_tot + 10 * bits S.N_dh + 55000) + 130 ≤ B ∧
      40 + (1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050) + 130 ≤ B ∧
      40 + (1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000) + 130 ≤ B ∧
      10 ≤ B ∧
      B + 26 + 64 ≤ 1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
        27500 * min f.kOn S.N_sess_tot + 10 * bits S.N_dh + 56000 := by
    dsimp only [B]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases gdhNoFgArms_astW_le S f.kOn with ⟨hA1, hA2, hA3, hA4, hA9, hA12, hA13, hA14⟩
  rcases keyIndPayExprs_cost_le S (A := gdhShadowStateAtomicTy) S.N_send_opk S.N_opk with
    ⟨hP1, hPP, hPT, hPS, hPI1, hPA1, _, hPV0⟩
  rcases keyIndPayExprs_cost_le S (A := gdhShadowStateAtomicTy) S.N_send_no_opk S.N_no_opk with
    ⟨_, _, _, _, hPI2, hPA2, _, _⟩
  dsimp only [gdhShadowHandleAtomic]
  refine Nat.le_trans (Nat.add_le_add_right
    (dispatchKeyIndQ_online_costAt_le S B st q hq _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (liftKind0NoFgArm_cost_le gl S _ _ hP1 hA1 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hP1 hA2 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPP hA3 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPT hA4 hBNoFg)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPI1
        (initiateGdhShadowB_atomic_cost_le gl S f .zero .zero .zero .zero true (.succ .zero)) hBInit)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPI2
        (initiateGdhShadowB_atomic_cost_le gl S f .zero .zero .zero .zero false (.succ .zero)) hBInit)
      (liftKind0SessArm_wrap_cost_le gl S _ _ hPA1
        (acceptOpkGdhShadowB_atomic_cost_le gl S f .zero .zero .zero .zero (.succ .zero)) hBAcc)
      (liftKind0SessArm_wrap_cost_le gl S (paTy := paramsTy) _ _ hPA2
        (acceptNoOpkGdhShadowB_atomic_cost_le gl S f .zero .zero .zero (.succ .zero)) hBAccN)
      (liftKind0NoFgArm_cost_le gl S _ _ hPS hA9 hBNoFg)
      (retAtomicRNone_cost_le S hBNone)
      (liftKind0NoFgArm_cost_le gl S _ _ hPS hA12 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPV0 hA13 hBNoFg)
      (liftKind0NoFgArm_cost_le gl S _ _ hPP hA14 hBNoFg)) _) hBFin

/-! ## Section 5: Clamped CDH Finishers (Shared with `KeyIndGapDhKHCost`) -/

/-- Distributes a squared quadratic `foldMV` bound `n * (c₁ * n + c₂ * b + c₀)` into expanded form
    for `auto_ast` (`localPolyBounds`). -/
theorem astW_foldMV_none_sq_le {Γ : List PT} {A B : PT}
    (n b c₁ c₂ c₀ : ℕ) (l : Expr pqxdhOps Γ (.list A))
    (body : Var (A :: .opt B :: Γ) A → Var (A :: .opt B :: Γ) (.opt B) →
      Comp pqxdhOps pqGapDhIface (A :: .opt B :: Γ) (.opt B))
    (hBody : astCompW gdhAtomicSpec (body .zero (.succ .zero)) ≤ c₁ * n + c₂ * b + c₀) :
    astCompW gdhAtomicSpec (foldMV n l .none body) ≤
      astExprW gdhAtomicSpec l + (c₁ * n ^ 2 + c₂ * b * n + (c₀ + 1) * n + 2) := by
  change (n + 1) + astExprW gdhAtomicSpec l + 1 +
      n * astCompW gdhAtomicSpec (body .zero (.succ .zero)) ≤ _
  have hMul := Nat.mul_le_mul_left n hBody
  have hRing : n * (c₁ * n + c₂ * b + c₀) + n =
      c₁ * n ^ 2 + c₂ * b * n + (c₀ + 1) * n := by ring
  omega

/-- Distributes a bilinear `foldMV` bound `n * (c₁ * a + c₀)` into expanded form
    for `auto_ast` (`localPolyBounds`). -/
theorem astW_foldMV_none_prod_le {Γ : List PT} {A B : PT}
    (n a c₁ c₀ : ℕ) (l : Expr pqxdhOps Γ (.list A))
    (body : Var (A :: .opt B :: Γ) A → Var (A :: .opt B :: Γ) (.opt B) →
      Comp pqxdhOps pqGapDhIface (A :: .opt B :: Γ) (.opt B))
    (hBody : astCompW gdhAtomicSpec (body .zero (.succ .zero)) ≤ c₁ * a + c₀) :
    astCompW gdhAtomicSpec (foldMV n l .none body) ≤
      astExprW gdhAtomicSpec l + (c₁ * a * n + (c₀ + 1) * n + 2) := by
  change (n + 1) + astExprW gdhAtomicSpec l + 1 +
      n * astCompW gdhAtomicSpec (body .zero (.succ .zero)) ≤ _
  have hMul := Nat.mul_le_mul_left n hBody
  have hRing : n * (c₁ * a + c₀) + n = c₁ * a * n + (c₀ + 1) * n := by ring
  omega

/-- Shared quadratic `astCompW` bound for the responder `foldMV` loop in `gdhFinishK` and
    `KeyIndGapDhKH.gdhFinishKH`. -/
theorem respDh1Fold_astW_le (S : Setup) (f : KeyIndKFuels) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ (keyIndRespEntryTy :: .opt (B 32) :: Δ)]
    [Ext Γ₂ (keyIndRespEntryTy :: .opt (B 32) :: Δ)]
    (pa : Var Γ₁ paramsTy) (spks : Var Γ₂ (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))
    (l : Expr pqxdhOps Δ (.list keyIndRespEntryTy)) :
    astCompW gdhAtomicSpec
      (foldMV (min f.kOn S.N_sess_tot) l .none fun r acc =>
        findMapStepC pa acc (respDh1CandC S f.kOn spks r)) ≤
      astExprW gdhAtomicSpec l +
        (198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot + 780 * min f.kOn S.N_sess_tot + 2) := by
  have _hG := @astW_atomicLift_liftBase
  exact astW_foldMV_none_prod_le (min f.kOn S.N_sess_tot) (min f.kOn S.N_dh) 198 779 l
    (fun r acc => findMapStepC pa acc (respDh1CandC S f.kOn spks r)) (by auto_ast)

theorem gdhFinishK_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (liftGdhAtomic gl (gdhFinishK S f)).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1230 := by
  have _hG := @astW_atomicLift_liftBase
  have _hF1 := fun {Γ₁ Γ₂ Γ₃ Δ : List PT}
      [Ext Γ₁ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₂ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₃ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      (pa : Var Γ₁ paramsTy) (sp : Var Γ₂ (.list (.prod (B 32) (B 32))))
      (ap : Var Γ₃ (.list (.prod (B 32) (B 32))))
      (l : Expr pqxdhOps Δ (.list keyIndSessionEntryTy)) =>
    astW_foldMV_none_sq_le (min f.kOn S.N_dh) f.kOn 207 207 800 l
      (fun s acc => findMapStepC pa acc (initDh1CandC S f.kOn sp ap s)) (by auto_ast)
  have _hF2 := @respDh1Fold_astW_le S f
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem gdhFinish2K_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (liftGdhAtomic gl (gdhFinish2K S f)).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1230 := by
  have _hG := @astW_atomicLift_liftBase
  have _hF1 := fun {Γ₁ Γ₂ Γ₃ Δ : List PT}
      [Ext Γ₁ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₂ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₃ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      (pa : Var Γ₁ params2Ty) (sp : Var Γ₂ (.list (.prod (B 32) (B 32))))
      (ap : Var Γ₃ (.list (.prod (B 32) (B 32))))
      (l : Expr pqxdhOps Δ (.list keyIndSessionEntryTy)) =>
    astW_foldMV_none_sq_le (min f.kOn S.N_dh) f.kOn 207 207 800 l
      (fun s acc => findMapStep2C pa acc (initDh1CandC S f.kOn sp ap s)) (by auto_ast)
  have _hF2 := fun {Γ₁ Γ₂ Δ : List PT}
      [Ext Γ₁ (keyIndRespEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₂ (keyIndRespEntryTy :: .opt (B 32) :: Δ)]
      (pa : Var Γ₁ params2Ty) (spks : Var Γ₂ (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))
      (l : Expr pqxdhOps Δ (.list keyIndRespEntryTy)) =>
    astW_foldMV_none_prod_le (min f.kOn S.N_sess_tot) (min f.kOn S.N_dh) 198 779 l
      (fun r acc => findMapStep2C pa acc (respDh1CandC S f.kOn spks r)) (by auto_ast)
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

/-- Syntactic `Comp.cost` bound for stage-1 `gdhShadowFinishAtomic`. -/
theorem gdhShadowFinishAtomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (gdhShadowFinishAtomic gl S f).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1245 := by
  have hF := gdhFinishK_atomic_cost_le gl S f
  simp only [gdhShadowFinishAtomic, runAt2_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

/-- Syntactic `Comp.cost` bound for tuple-keyed `gdhShadowFinish2Atomic`. -/
theorem gdhShadowFinish2Atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (gdhShadowFinish2Atomic gl S f).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1245 := by
  have hF := gdhFinish2K_atomic_cost_le gl S f
  simp only [gdhShadowFinish2Atomic, runAt2_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
