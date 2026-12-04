/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Guarded 2-Stage Prefix Reduction Query-Bound Preservation (`HaltedPrefixGuardedQb`, #67)

Untrusted, proofs only (`Computational/Proofs/`). `modelCls` (`![0, c]` / `![qTot, c]`) and
per-instance `SessG` (`qs k`) `IsQueryBoundP` preservation for `haltedPurePrefixRed2Guarded`,
split verbatim from `HaltedPrefixGuardedSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty
  atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT runFuel
  sidT sidV smQT smQenc)
open CryptoVerification.E2E (bhClassifyTarget bhClassifyTargetOnly bhE2ECostBudgetMin
  e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelCls)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_queries_le prefixHandlePreHalted prefixKiStepHaltedC
  prefixKiStepHaltedC_queries prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (promoteSlotKC)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl
  SampQTbl TEmbed guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampI reSampR2
  totalCost_reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface red2Ops_isPure_liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl_eval
  compUnInl_queries pureifyRed2)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE)

/-! ## §2b. Query-Bound Preservation (`![0, c]`, `![qTot, c]`, `qs k`), `BaseKeysInv`, & Joint Coupling -/

section GuardedQueryBoundsAndSim

private theorem guardPure_pureify_queries_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R_lift : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hPure : Red2Ops IsPureE2EOp R_lift)
    (wT : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ) :
    let Rp' := guardPurePrefixRed2 S ℓ w (pureifyRed2 R_lift hPure)
    Rp'.init.queries wT (fun _ => 0) = R_lift.init.queries wT (fun _ => 0) ∧
    Rp'.handlePre.queries wT (fun _ => 0) = R_lift.handlePre.queries wT (fun _ => 0) ∧
    Rp'.chDone.queries wT (fun _ => 0) = R_lift.chDone.queries wT (fun _ => 0) ∧
    Rp'.resume.queries wT (fun _ => 0) = R_lift.resume.queries wT (fun _ => 0) ∧
    Rp'.handlePost.queries wT (fun _ => 0) = R_lift.handlePost.queries wT (fun _ => 0) ∧
    Rp'.finish.queries wT (fun _ => 0) = R_lift.finish.queries wT (fun _ => 0) :=
  ⟨(compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _),
   (Nat.max_zero _).trans
     ((compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _)),
   (compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _),
   (compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _),
   (Nat.max_zero _).trans
     ((compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _)),
   (compUnInl_queries wT (fun _ => 0) _ _).trans (compUnInl_queries wT (fun _ => 0) _ _)⟩

private theorem isQueryBoundP_false_zero {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
    (X : OracleComp spec₀ α) : X.IsQueryBoundP (fun _ => False) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simp [ih u]⟩

private theorem modelCls1_modelE_eq_false {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    (i : ℕ ⊕ ιW) : modelCls ℓ Pt ιW 1 ((modelE ℓ Pt W).emb i) = false := by
  cases i <;> rfl

private theorem modelCls0_modelE_iff_wQ_loc {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    (i : ℕ ⊕ ιW) : modelCls ℓ Pt ιW 0 ((modelE ℓ Pt W).emb i) = true ↔ wQ ιW i := by
  cases i <;> simp [modelE, TEmbed.mid, modelCls, wQ]

private theorem comp_inlR_queries {S₀ : Sig} {O : Ops S₀} {ι₁ : Type}
    {T₁ : OracleSpec ι₁}
    (I₁ : Iface S₀ T₁) (Rest : Computational.Proofs.ReductionDsl.OpQuery.RestQ S₀ T₁)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c0 : Comp O I₁ Γ t)
    (wBase : I₁.Tag → ℕ) (wRest : Rest.R → ℕ) :
    (Comp.inlR I₁ Rest c0).queries (Sum.elim wBase wRest) (fun _ => 0) =
      c0.queries wBase (fun _ => 0) := by
  induction c0 with
  | ret _ => rfl
  | sample _ _ => rfl
  | query _ _ => rfl
  | bind _ _ ih1 ih2 => dsimp only [Comp.inlR, Comp.queries]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 => dsimp only [Comp.inlR, Comp.queries]; rw [ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => dsimp only [Comp.inlR, Comp.queries]; rw [ih1, ih2]
  | caseSum _ _ _ ih1 ih2 => dsimp only [Comp.inlR, Comp.queries]; rw [ih1, ih2]
  | iter _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]
  | findM _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]
  | anyM _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]
  | mapM _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]
  | consumeFirstM _ _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]
  | foldM _ _ _ _ ih => dsimp only [Comp.inlR, Comp.queries]; rw [ih]

/-- Abstract Stage-1 (`![0, c]`) and Stage-2 (`![qTot, c]`) syntactic `modelCls` bounds over an
opaque `R_orig` so `eval1_queryBound` / `eval2_queryBound` never unfold `redsHalted`. -/
private theorem guardPure_liftPureRed2_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hq1 : R_orig.init.queries (fun _ => 1) (fun _ => 0) +
      R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (hq2 : R_orig.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot)
    (hc : R_orig.totalCost qTot ≤ c) :
    let Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    (∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  intro Rp'
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let R_lift := liftRestRed2 I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) R_sat
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have h0_i : R_orig.init.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have h0_p : R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have h0_d : R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have hqi : R_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.init).trans
      h0_i
  have hqp : R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0)
      R_orig.handlePre).trans h0_p
  have hqd : R_sat.chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.chDone).trans
      h0_d
  have hq1' : R_sat.init.queries (fun _ => 1) (fun _ => 0) +
      qTot * R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_sat.chDone.queries (fun _ => 1) (fun _ => 0) ≤ 0 := by
    rw [hqi, hqp, hqd]; simp
  have hq2' : R_sat.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot :=
    (totalQueries_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig (fun _ => 1) (fun _ => 0)
      qTot).trans_le hq2
  have hc' : R_sat.totalCost qTot ≤ c :=
    (totalCost_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig qTot).trans_le hc
  have hQEq : ∀ (wT : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ),
      Rp'.init.queries wT (fun _ => 0) = R_lift.init.queries wT (fun _ => 0) ∧
      Rp'.handlePre.queries wT (fun _ => 0) = R_lift.handlePre.queries wT (fun _ => 0) ∧
      Rp'.chDone.queries wT (fun _ => 0) = R_lift.chDone.queries wT (fun _ => 0) ∧
      Rp'.resume.queries wT (fun _ => 0) = R_lift.resume.queries wT (fun _ => 0) ∧
      Rp'.handlePost.queries wT (fun _ => 0) = R_lift.handlePost.queries wT (fun _ => 0) ∧
      Rp'.finish.queries wT (fun _ => 0) = R_lift.finish.queries wT (fun _ => 0) :=
    fun wT => guardPure_pureify_queries_eq S ℓ MP w hw0 R_lift (red2Ops_isPure_liftRestRed2 MP R_sat) wT
  let wT0 : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ :=
    Sum.elim
      (Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOrig I (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
      (fun _ => 0)
  let wT1 : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ :=
    Sum.elim
      (Computational.Proofs.WordRAM.Form1.LiftModelCaps.wOp I (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I))
      (fun _ => 1)
  have hU : ∀ (j : Fin 2) n,
      ((prefixLiftIface ℓ Pt MP w hw0).fwdU n).IsQueryBoundP
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) 0 := by
    intro j n
    fin_cases j
    · exact fwdU_withOpQ_isQueryBoundP_zero (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
        (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true)
        (fun m' => IsQueryBoundP.of_imp
          (fun i hi => (modelCls0_modelE_iff_wQ_loc i).1 hi)
          (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 m')) n
    · exact fwdU_withOpQ_isQueryBoundP_zero (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
        (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true)
        (fun m' => by simp [modelCls1_modelE_eq_false, isQueryBoundP_false_zero (I.fwdU m')]) n
  have hwTag0 : ∀ g z,
      modelCls ℓ Pt (SessG ℓ).Domain 0 ((prefixLiftIface ℓ Pt MP w hw0).enc g z) = true →
      1 ≤ wT0 g := by
    rintro ((⟨o, ho⟩ | (⟨s, hs⟩ | g)) | r) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      change modelCls ℓ Pt (SessG ℓ).Domain 0
        ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc
          (.inl ⟨o, ho⟩) z) = true at hp
      simp only [withOpQ, hio, Option.get_some] at hp
      exact absurd hp (by simp [hf])
    · cases hs
    · exact le_rfl
    · rcases r with r1 | (r2 | r3)
      · cases r1 <;> cases hp
      · cases r2 <;> cases hp
      · cases r3; cases hp
  have hwTag1 : ∀ g z,
      modelCls ℓ Pt (SessG ℓ).Domain 1 ((prefixLiftIface ℓ Pt MP w hw0).enc g z) = true →
      1 ≤ wT1 g := by
    rintro ((⟨o, ho⟩ | (⟨s, hs⟩ | g)) | r) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1
        ((modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [modelCls1_modelE_eq_false])
    · exact le_rfl
  refine ⟨fun Adv x dflt j => ?_, fun m y dflt j => ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine (Rp'.eval1_queryBound _ wT0 (fun _ => 0) hwTag0 (hU 0) Adv x qTot dflt).mono ?_
      obtain ⟨h1, h2, h3, -, -, -⟩ := hQEq wT0
      rw [h1, h2, h3]
      dsimp only [R_lift, liftRestRed2, inlRed2, liftRed2]
      rw [comp_inlR_queries, comp_inlR_queries, comp_inlR_queries,
        Computational.Proofs.WordRAM.Form1.LiftModelCaps.liftRed2_stage1_queries_wOrig
          (I := I) (Emb := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
          (stbl := noStbl I) (fun _ => 1) R_sat qTot]
      exact hq1'
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (Rp'.eval1_queryBound _ wT1 (fun _ => 0) hwTag1 (hU 1) Adv x qTot dflt).mono ?_
      obtain ⟨h1, h2, h3, -, -, -⟩ := hQEq wT1
      rw [h1, h2, h3]
      dsimp only [R_lift, liftRestRed2, inlRed2, liftRed2]
      rw [comp_inlR_queries, comp_inlR_queries, comp_inlR_queries]
      exact (Computational.Proofs.WordRAM.Form1.LiftModelCaps.liftRed2_stage1_queries_wOp_le_totalCost
        (I := I) (Emb := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
        (stbl := noStbl I) (fun o io h => (htbl o io h).1) R_sat qTot).trans hc'
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine (Rp'.eval2_queryBound _ wT0 (fun _ => 0) hwTag0 (hU 0) m y qTot dflt).mono ?_
      obtain ⟨-, -, -, h4, h5, h6⟩ := hQEq wT0
      rw [h4, h5, h6]
      dsimp only [R_lift, liftRestRed2, inlRed2, liftRed2]
      rw [comp_inlR_queries, comp_inlR_queries, comp_inlR_queries]
      exact (Computational.Proofs.WordRAM.Form1.LiftModelCaps.liftRed2_stage2_queries_wOrig_le_totalQueries
        (I := I) (Emb := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
        (stbl := noStbl I) (fun _ => 1) R_sat qTot).trans hq2'
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (Rp'.eval2_queryBound _ wT1 (fun _ => 0) hwTag1 (hU 1) m y qTot dflt).mono ?_
      obtain ⟨-, -, -, h4, h5, h6⟩ := hQEq wT1
      rw [h4, h5, h6]
      dsimp only [R_lift, liftRestRed2, inlRed2, liftRed2]
      rw [comp_inlR_queries, comp_inlR_queries, comp_inlR_queries]
      exact (Computational.Proofs.WordRAM.Form1.LiftModelCaps.liftRed2_stage2_queries_wOp_le_totalCost
        (I := I) (Emb := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
        (stbl := noStbl I) (fun o io h => (htbl o io h).1) R_sat qTot).trans hc'

/-- Stage-1 (`![0, c]`) and Stage-2 (`![qTot, c]`) syntactic `modelCls` bounds on
`haltedPurePrefixRed2Guarded` (preserving `1×` `c = bhE2ECostBudget`, since `qEncBundle32OkPureE`
emits zero oracle queries). -/
theorem haltedPurePrefixRed2Guarded_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    (∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  intro qDR qInst qTot c Rp'
  have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qs).1.2 k hk
  have hCostSplit := redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qs k
  exact guardPure_liftPureRed2_modelCls_bounds S ℓ MP w qTot c hw0
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
      MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hFam.2.2.1 hFam.2.2.2.1 hCostSplit

private theorem paused_qb_of_mem_support_run1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : R.σ.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
        (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (R.run1 dflt oa fuel s) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q _ fuel s t c p s' cont hmem
    simp [TwoStageCostedReduction.run1] at hmem
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := by
      intro u
      by_cases hp : P_src q_oa
      · simp only [hp, ↓reduceIte] at hq
        exact (hq.2 u).mono (by omega)
      · simp only [hp, ↓reduceIte] at hq
        exact hq.2 u
    rcases q_oa with n | g
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
      obtain ⟨u, -, hmem⟩ := hmem
      exact ih u (hmx u) fuel s t c p s' cont hmem
    · cases fuel with
      | zero =>
        simp [TwoStageCostedReduction.run1] at hmem
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
        obtain ⟨res, -, hmem⟩ := hmem
        rcases res with ⟨v, s₁⟩ | ⟨c₁, p₁, s₁⟩
        · exact ih (Cd.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
          obtain ⟨rfl, -, -, -, hcont⟩ := hmem
          cases hcont
          exact hmx

private theorem paused_qb_of_mem_support_eval1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) (q : ℕ)
    (hAdv : ∀ a, (Adv a).IsQueryBoundP P_src q)
    (c0 : ch.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
    (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) aOut.denote)
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (R.eval1 Adv x fuel dflt)) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  dsimp only [TwoStageCostedReduction.eval1] at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨a0, s0⟩, -, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨m0, hm0, hmem⟩ := hmem
  cases m0 with
  | done b_out s_out =>
    dsimp only at hmem
    rw [mem_support_bind_iff] at hmem
    obtain ⟨_, -, hmem⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    cases Prod.mk.inj hmem |>.2
  | paused t' c' p' s'' cont' =>
    dsimp only at hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem
    have hInj := Prod.mk.inj hmem |>.2
    rw [← hInj] at hm0
    exact paused_qb_of_mem_support_run1 R dflt (hAdv a0) fuel s0 t c p s' cont hm0

private theorem not_paused_of_handlePre_inl_any {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hInl : ∀ (s : R.σ.denote) (q : Cd.Q.denote)
      (res : (Ty.sum (.prod Cd.R R.σ) (.prod ch (.prod R.π R.σ))).denote),
      res ∈ support (R.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v)
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote)
    (fuel : ℕ) (s : R.σ.denote)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : m ∈ support (R.run1 dflt oa fuel s)) :
    ∃ b_out s_out, m = .done b_out s_out := by
  induction oa using OracleComp.inductionOn generalizing fuel s m with
  | pure b =>
    simp only [TwoStageCostedReduction.run1, construct_pure, support_pure, Set.mem_singleton_iff] at hm
    exact ⟨b, s, hm⟩
  | query_bind q k ih =>
    rcases q with u | t
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
      obtain ⟨v, -, hm'⟩ := hm
      exact ih v fuel s m hm'
    · cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, support_pure,
          Set.mem_singleton_iff] at hm
        exact ⟨dflt, s, hm⟩
      | succ fuel' =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
        obtain ⟨res, hres, hm'⟩ := hm
        obtain ⟨⟨v, s'⟩, rfl⟩ := hInl s (Cd.qenc t) res hres
        exact ih (Cd.rdec t v) fuel' s' m hm'

private theorem support_simulateQ_mem {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (mx : OracleComp spec₁ α) {a : α} (ha : a ∈ support (simulateQ impl mx)) :
    a ∈ support mx := by
  revert a
  induction mx using OracleComp.inductionOn with
  | pure x =>
    intro a ha
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha
    subst ha; simp
  | query_bind q k ih =>
    intro a ha
    rw [simulateQ_query_bind, mem_support_bind_iff] at ha
    obtain ⟨u, -, hau⟩ := ha
    rw [mem_support_bind_iff]
    exact ⟨u, by simp; trivial, ih u hau⟩

namespace Internal

theorem isQueryBoundP_single_query {ι : Type} {spec₀ : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] (q : ι) (n : ℕ) (h : P q → 0 < n) :
    IsQueryBoundP (OracleSpec.query (spec := spec₀) q : OracleComp spec₀ (spec₀.Range q)) P n :=
  (isQueryBoundP_query_iff (spec := spec₀) P q n).2 h

theorem isQueryBoundP_simulateQ_of_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Prop) [DecidablePred P₂]
    (hImpl0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) P₂ 0)
    (hImpl1 : ∀ q, P₁ q → IsQueryBoundP (impl q) P₂ 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ}
    (hX : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) P₂ m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a =>
    simp only [simulateQ_pure]
    exact (isQueryBoundP_pure P₂ a 0).mono (Nat.zero_le m)
  | query_bind q kX ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    by_cases hq : P₁ q
    · have hmpos : 0 < m := hX.1.resolve_left (not_not.mpr hq)
      exact (isQueryBoundP_bind (hImpl1 q hq) fun u _ =>
        ih u (by simpa [hq] using hX.2 u)).mono (by omega)
    · exact (isQueryBoundP_bind (hImpl0 q hq) fun u _ =>
        ih u (by simpa [hq] using hX.2 u)).mono (by omega)

end Internal

open Internal

private theorem liftE_qFree_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (hq : qFree tbl e = true) (ρ : Env Γ) :
    (liftE I Emb tbl stbl e).eval ρ = pure (e.eval ρ) := by
  cases e with
  | op o a =>
    dsimp only [liftE]
    rw [dite_eq_right_iff.mpr fun h => by simp [qFree, h] at hq]
    dsimp only [guardQ]
    rw [ite_eq_left_iff.mpr fun h => absurd hq h]
    rfl
  | _ =>
    dsimp only [liftE, guardQ]
    try rw [ite_eq_left_iff.mpr fun h => absurd hq h]
    rfl

private theorem liftC_caseSum_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a b r : Ty S₀}
    (e : Expr O Γ (.sum a b)) (hq : qFree tbl e = true)
    (c1 : Comp O I (a :: Γ) r) (c2 : Comp O I (b :: Γ) r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.caseSum e c1 c2)).eval ρ =
      match e.eval ρ with
      | .inl va => (liftC I Emb tbl stbl c1).eval (.cons va ρ)
      | .inr vb => (liftC I Emb tbl stbl c2).eval (.cons vb ρ) := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem liftC_ite_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {r : Ty S₀}
    (e : Expr O Γ .bool) (hq : qFree tbl e = true)
    (c1 c2 : Comp O I Γ r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.ite e c1 c2)).eval ρ =
      if e.eval ρ then (liftC I Emb tbl stbl c1).eval ρ
      else (liftC I Emb tbl stbl c2).eval ρ := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem liftC_bind_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c1 : Comp O I Γ a) (c2 : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.bind c1 c2)).eval ρ =
      ((liftC I Emb tbl stbl c1).eval ρ >>= fun x =>
        (liftC I Emb tbl stbl c2).eval (.cons x ρ)) := rfl

private theorem liftC_ret_qFree_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (hq : qFree tbl e = true) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.ret e)).eval ρ = pure (e.eval ρ) :=
  liftE_qFree_eval I Emb tbl stbl e hq ρ

private theorem liftPureC_isQueryBoundP_of_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) {qW : ℕ}
    (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ qW) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
    let cL := Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR)
    IsQueryBoundP (cL.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) qW := by
  intro I cR cL
  let P : ℕ ⊕ ((_root_.SignalPqxdh.PrimQuery ⊕ _root_.SessionPrim.SessPrimQuery ℓ Pt) ⊕
      (SessG ℓ).Domain) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  rw [Comp.inlR_eval]
  have hU0 : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P ((modelE ℓ Pt (SessG ℓ)).emb i)) 0 := by
    intro n
    have h0 := fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 n
    refine IsQueryBoundP.of_imp (fun i hi => ?_) h0
    rcases i with _ | _ <;> simp [P, modelE, TEmbed.mid, modelCls, wQ] at hi ⊢
  have hU : ∀ n, ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).fwdU n).IsQueryBoundP P 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P hU0
  have hwTag : ∀ g z, P ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      simp only [withOpQ, hio, Option.get_some, P] at hp
      rw [hf] at hp; cases hp
    · cases hs
    · simp [wOrig]
  have hBnd := Comp.queryBound_eval P
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) hwTag hU
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR) ρ
  refine hBnd.mono ?_
  have h1 := liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR
  have h2 := queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c
  exact (h1.trans h2).le.trans hq

namespace Internal

@[expose] def haltedClampedSubs {Pt SessH : Type} {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) (subs0 : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH) :
    HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH :=
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w' =>
      subs0.promoteSlotKC_queries nInst kE idxOptE σE w' }

end Internal

open Internal

private theorem ite_false_eq_true {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

private theorem promoteSlotK_nInst_support_inl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE0 = true)
    (ρ : Env Γ)
    (vProm0 : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote)
    (hvProm0 : vProm0 ∈ support
      ((liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (.bind (.ret (.pair (.nat nInst) (.pair idxOptE σE0)))
            (.ite (.lt (.fst .v0) (.nat nInst))
              (promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
              (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))))).eval ρ)) :
    ∃ p0, vProm0 = .inl p0 := by
  let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  dsimp only [reSampC] at hvProm0
  have hqPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Expr.pair (.nat nInst) (.pair idxOptE σE0)) = true := by
    dsimp only [qFree]; rw [hqi, hqσ]; rfl
  rw [liftC_bind_eval, liftC_ret_qFree_eval I_rs _ _ _ _ hqPair, pure_bind] at hvProm0
  rw [liftC_ite_eval I_rs _ _ _ (.lt (.fst .v0) (.nat nInst)) rfl] at hvProm0
  have hCond :
      (Expr.lt (.fst .v0) (.nat nInst) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Ty.prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)) :: _) .bool).eval
        (.cons ((Expr.pair (.nat nInst) (.pair idxOptE σE0)).eval ρ) ρ) =
      decide (nInst < nInst) := rfl
  rw [hCond, decide_eq_false (Nat.lt_irrefl nInst), ite_false_eq_true,
    liftC_ret_qFree_eval I_rs _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hvProm0
  exact ⟨(idxOptE.eval ρ, σE0.eval ρ), hvProm0⟩

namespace Internal

theorem of_ite_eq {α : Type} {P : Prop} [inst : Decidable P] {a b c : α} {R : Prop}
    (h : (if P then a else b) = c) (h1 : a = c → R) (h2 : b = c → R) : R := by
  cases inst with
  | isFalse _ => exact h2 h
  | isTrue _ => exact h1 h

theorem of_ite_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {b : Ty S₀}
    {cE : Expr O Γ .bool} {tE eE : Expr O Γ b} {ρ : Env Γ} {c : b.denote} {R : Prop}
    (h : (Expr.ite cE tE eE).eval ρ = c)
    (h1 : tE.eval ρ = c → R) (h2 : eE.eval ρ = c → R) : R := by
  dsimp only [Expr.eval] at h
  exact of_ite_eq h h1 h2

theorem of_caseOpt_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {optE : Expr O Γ (.opt a)} {nE : Expr O Γ b} {sE : Expr O (a :: Γ) b} {ρ : Env Γ}
    {c : b.denote} {R : Prop}
    (h : (Expr.caseOpt optE nE sE).eval ρ = c)
    (h1 : nE.eval ρ = c → R) (h2 : ∀ x, sE.eval (.cons x ρ) = c → R) : R := by
  dsimp only [Expr.eval] at h
  generalize optE.eval ρ = o at h
  cases o with
  | none => exact h1 h
  | some x => exact h2 x h

theorem of_mem_support_ite {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : Prop} [inst : Decidable P] {a b : OracleComp T α} {v : α} {R : Prop}
    (hv : v ∈ support (if P then a else b))
    (h1 : v ∈ support a → R) (h2 : v ∈ support b → R) : R := by
  cases inst with
  | isFalse _ => exact h2 hv
  | isTrue _ => exact h1 hv

theorem of_mem_support_ite_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {b : Ty S₀}
    {cE : Expr O Γ .bool} {tC eC : Comp O I₀ Γ b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.ite cE tC eC).eval ρ))
    (h1 : v ∈ support (tC.eval ρ) → R) (h2 : v ∈ support (eC.eval ρ) → R) : R := by
  dsimp only [Comp.eval] at hv
  exact of_mem_support_ite hv h1 h2

theorem of_mem_support_caseOpt_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {optE : Expr O Γ (.opt a)} {nC : Comp O I₀ Γ b} {sC : Comp O I₀ (a :: Γ) b} {ρ : Env Γ}
    {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.caseOpt optE nC sC).eval ρ))
    (h1 : v ∈ support (nC.eval ρ) → R)
    (h2 : ∀ x, v ∈ support (sC.eval (.cons x ρ)) → R) : R := by
  dsimp only [Comp.eval] at hv
  generalize optE.eval ρ = o at hv
  cases o with
  | none => exact h1 hv
  | some x => exact h2 x hv

theorem of_mem_support_ret_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {b : Ty S₀}
    {e : Expr O Γ b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.ret (I := I₀) e).eval ρ))
    (h : v = e.eval ρ → R) : R := by
  change v ∈ support (pure (e.eval ρ)) at hv
  rw [support_pure, Set.mem_singleton_iff] at hv
  exact h hv

theorem of_mem_support_ret_bind_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {e : Expr O Γ a} {k : Comp O I₀ (a :: Γ) b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.bind (I := I₀) (.ret e) k).eval ρ))
    (h : v ∈ support (k.eval (.cons (e.eval ρ) ρ)) → R) : R := by
  change v ∈ support (pure (e.eval ρ) >>= fun x => k.eval (.cons x ρ)) at hv
  rw [pure_bind] at hv
  exact h hv

theorem of_mem_support_bind_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O I₀ Γ a} {k : Comp O I₀ (a :: Γ) b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.bind c k).eval ρ))
    (h : ∀ x ∈ support (c.eval ρ), v ∈ support (k.eval (.cons x ρ)) → R) : R := by
  change v ∈ support (c.eval ρ >>= fun x => k.eval (.cons x ρ)) at hv
  rw [mem_support_bind_iff] at hv
  obtain ⟨x, hx, hv⟩ := hv
  exact h x hx hv

end Internal

open Internal

private theorem runFuel_qb_aux {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {aOut σ : Ty S₀}
    (cPost : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (P_src : (unifSpec + G).Domain → Prop) [DecidablePred P_src]
    (hSrcL : ∀ u, ¬ P_src (.inl u))
    (P_tgt : T.Domain → Prop) [DecidablePred P_tgt]
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (hStep : ∀ (t' : G.Domain) (s' : σ.denote),
      IsQueryBoundP (cPost.eval (.cons s' (.cons (Cd.qenc t') .nil))) P_tgt
        (if P_src (.inr t') then 1 else 0))
    (dflt : aOut.denote)
    (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {q_k : ℕ}, oa.IsQueryBoundP P_src q_k →
      ∀ (fuel : ℕ) (s : σ.denote),
        IsQueryBoundP (runFuel (C := Cd) cPost dflt oa fuel s) P_tgt q_k := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro q_k _ fuel s
      cases fuel <;> exact (isQueryBoundP_pure P_tgt (a, s) 0).mono (Nat.zero_le q_k)
  | query_bind q mx ih =>
      intro q_k hoa fuel s
      have hoa' := (isQueryBoundP_query_bind_iff P_src q mx q_k).mp hoa
      rcases q with u | t'
      · simp only [runFuel, construct_query_bind]
        simp only [hSrcL u, ↓reduceIte] at hoa'
        exact (isQueryBoundP_bind (hU u) fun v _ => ih v (hoa'.2 v) fuel s).mono (by omega)
      · cases fuel with
        | zero =>
            simp only [runFuel, construct_query_bind]
            exact (isQueryBoundP_pure P_tgt (dflt, s) 0).mono (Nat.zero_le q_k)
        | succ f =>
            simp only [runFuel, construct_query_bind]
            by_cases hpt : P_src (.inr t')
            · have hpos : 0 < q_k := hoa'.1.resolve_left (not_not.mpr hpt)
              simp only [hpt, ↓reduceIte] at hoa'
              have hSt := hStep t' s
              simp only [hpt, ↓reduceIte] at hSt
              exact (isQueryBoundP_bind hSt fun pr _ =>
                ih (Cd.rdec t' pr.1) (hoa'.2 _) f pr.2).mono (by omega)
            · simp only [hpt, ↓reduceIte] at hoa'
              have hSt := hStep t' s
              simp only [hpt, ↓reduceIte] at hSt
              exact (isQueryBoundP_bind hSt fun pr _ =>
                ih (Cd.rdec t' pr.1) (hoa'.2 _) f pr.2).mono (by omega)

private theorem prefixHandlePreHalted_liftC_inl_of_ge {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst nInst : ℕ)
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy)
      (_hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
      (_hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
      (ρ : Env Γ) vProm,
      vProm ∈ support
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
            (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP)
            (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) →
      ∃ p0, vProm = .inl p0)
    (s : (drvHaltedTy subs).denote)
    (q0 : (e2eTargetGameCodec S ℓ Pt).Q.denote)
    (res' : (Ty.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvHaltedTy subs)))).denote)
    (hres' : res' ∈ support
      ((liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
        (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixHandlePreHalted subs b_on qStart qInst qep nInst))).eval
        (.cons (t := drvHaltedTy subs) s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) q0 .nil)))) :
    ∃ v, res' = .inl v := by
  let I := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  rcases q0 with (kq | sid) | ⟨i, sq⟩
  · dsimp only [prefixHandlePreHalted, reSampC] at hres'
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v1 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.caseSum .v0 _ _)).eval
        (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
          (Sum.inl kq) (.cons (t := drvHaltedTy subs) s
            (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
              (Sum.inl (Sum.inl kq)) .nil)))) at hres'
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v0 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.bind _ (.ret (.inl .v0)))).eval _) at hres'
    rw [liftC_bind_eval, mem_support_bind_iff] at hres'
    obtain ⟨v, -, hres'⟩ := hres'
    rw [liftC_ret_qFree_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) (.inl .v0) rfl, support_pure, Set.mem_singleton_iff] at hres'
    exact ⟨v, hres'⟩
  · dsimp only [prefixHandlePreHalted, reSampC] at hres'
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v1 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.caseSum .v0 _ _)).eval
        (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
          (Sum.inr sid) (.cons (t := drvHaltedTy subs) s
            (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
              (Sum.inl (Sum.inr sid)) .nil)))) at hres'
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v0 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.bind _ (.bind _ (.caseSum .v0 _ _)))).eval _) at hres'
    rw [liftC_bind_eval, mem_support_bind_iff] at hres'
    obtain ⟨x, -, hres'⟩ := hres'
    rw [liftC_bind_eval, mem_support_bind_iff] at hres'
    obtain ⟨vProm, hvProm, hres'⟩ := hres'
    have hvPromInl : ∃ p0, vProm = .inl p0 := by
      rw [← Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))] at hvProm
      exact hPromFalse (.fst .v0) (.fst (.snd .v0)) rfl rfl _ vProm hvProm
    obtain ⟨p0, rfl⟩ := hvPromInl
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v0 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.ret (.inl _))).eval (.cons p0 _)) at hres'
    rw [liftC_ret_qFree_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) _ rfl, support_pure, Set.mem_singleton_iff] at hres'
    exact ⟨_, hres'⟩
  · dsimp only [prefixHandlePreHalted, reSampC] at hres'
    rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) .v1 rfl] at hres'
    change res' ∈ support
      ((liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.bind _ (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0)))))).eval
        (.cons (t := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)))
          (i, sq) (.cons (t := drvHaltedTy subs) s
            (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
              (Sum.inr (i, sq)) .nil)))) at hres'
    rw [liftC_bind_eval, mem_support_bind_iff] at hres'
    obtain ⟨v, -, hres'⟩ := hres'
    rw [liftC_ret_qFree_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I) _ rfl, support_pure, Set.mem_singleton_iff] at hres'
    exact ⟨(Sum.inr v.1, v.2), hres'⟩

private theorem guardedPrefixRed_eval2_sess_isQueryBoundP_ge {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst qTot k nInst q_k : ℕ)
    (hkInst : ¬ k < nInst)
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy)
      (_hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
      (_hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
      (ρ : Env Γ) vProm,
      vProm ∈ support
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
            (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP)
            (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) →
      ∃ p0, vProm = .inl p0)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote (Ty.opt .nat).denote
        (drvHaltedTy subs).denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp_raw : p ∈ support
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval1
          (fun _ => oa) () qTot false))
    (flip : Bool) :
    IsQueryBoundP
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval2
          p.2 flip qTot false)
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k := by
  let I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) :=
    reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  let R_orig := prefixRedHalted subs b_on qStart qInst qep (min k nInst)
  let R₀ : TwoStageCostedReduction
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
    reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig
  let R_sat := withCodec2Sat w R₀
  let R_lift := liftRestRed2 I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) R_sat
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  let Rp' := guardPurePrefixRed2 S ℓ w Rp
  have hPreEq : ∀ ρ, Rp.handlePre.eval ρ = R_lift.handlePre.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hFinEq : ∀ ρ, Rp'.finish.eval ρ = R_lift.finish.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hfin : ∀ s_out b_out,
      IsQueryBoundP (Rp'.finish.eval (.cons s_out (.cons b_out (.cons flip .nil))))
        (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := by
    intro s_out b_out
    rw [hFinEq]
    refine liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.finish _ ?_
    exact (subs.finishPrefixC_queries b_on qStart
      (Γ := [drvHaltedTy subs, .bool, .bool]) (.fst .v0) .v1 .v2 (fun _ => 1)).le
  have hkMin : min k nInst = nInst := Nat.min_eq_right (Nat.not_lt.mp hkInst)
  have hInl : ∀ (s : Rp'.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
      (res : (Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R Rp'.σ)
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod Rp'.π Rp'.σ))).denote),
      res ∈ support (Rp'.handlePre.eval (.cons s (.cons q .nil))) →
      ∃ v, res = .inl v := by
    intro s q res hres
    let s0 : (drvHaltedTy subs).denote := s
    let q0 : (e2eTargetGameCodec S ℓ Pt).Q.denote := q
    let res' : (Ty.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvHaltedTy subs)))).denote :=
      res
    refine of_mem_support_ite_eval hres (fun hres => ?_)
      (fun hres => of_mem_support_ret_eval hres fun hres => ⟨_, hres⟩)
    dsimp only [Rp', guardPurePrefixRed2] at s res hres
    rw [hPreEq] at hres
    change res' ∈ support
      ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixHandlePreHalted subs b_on qStart qInst qep (min k nInst))))).eval
        (.cons (t := drvHaltedTy subs) s0
          (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) q0 .nil))) at hres
    rw [Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)), hkMin] at hres
    exact prefixHandlePreHalted_liftC_inl_of_ge S ℓ MP qep w hw0 b_on qStart qInst nInst subs
      hPromFalse s0 q0 res' hres
  let p' : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote Rp'.π.denote Rp'.σ.denote
        (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote := p
  have hp_raw' : p' ∈ support (Rp'.eval1 (fun _ => oa) () qTot false) := hp_raw
  dsimp only [TwoStageCostedReduction.eval1] at hp_raw'
  rw [mem_support_bind_iff] at hp_raw'
  obtain ⟨⟨a0, s0⟩, -, hp_raw'⟩ := hp_raw'
  rw [mem_support_bind_iff] at hp_raw'
  obtain ⟨m0, hm0, hp_raw'⟩ := hp_raw'
  obtain ⟨b_out, s_out, rfl⟩ :=
    not_paused_of_handlePre_inl_any Rp' hInl false oa qTot s0 m0 hm0
  dsimp only at hp_raw'
  rw [mem_support_bind_iff] at hp_raw'
  obtain ⟨c_done, -, hp_raw'⟩ := hp_raw'
  rw [support_pure, Set.mem_singleton_iff] at hp_raw'
  have hp2 : p.2 = .done b_out s_out := congrArg Prod.snd hp_raw'
  rw [hp2]
  dsimp only [TwoStageCostedReduction.eval2]
  rw [pure_bind]
  exact (hfin s_out b_out).mono (Nat.zero_le _)

/-- Abstract all-branch Stage-2 `SessG ℓ` bound over `guardPurePrefixRed2` + `liftPureRed2` and an
opaque `subs : HaltedPrefixSubprograms …`. -/
private theorem guardedPrefixRed_eval2_sess_isQueryBoundP_aux {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst qTot k nInst q_k : ℕ)
    (hnInst : nInst + 1 ≤ 2 ^ (w - 2))
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy)
      (_hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
      (_hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
      (ρ : Env Γ) vProm,
      vProm ∈ support
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
            (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP)
            (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) →
      ∃ p0, vProm = .inl p0)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hInst0 : oa.IsQueryBoundP
      (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true)
      q_k)
    (p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote (Ty.opt .nat).denote
        (drvHaltedTy subs).denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp_raw : p ∈ support
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval1
          (fun _ => oa) () qTot false))
    (flip : Bool) :
    IsQueryBoundP
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval2
          p.2 flip qTot false)
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k := by
  let I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) :=
    reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  let R_orig := prefixRedHalted subs b_on qStart qInst qep (min k nInst)
  let R₀ : TwoStageCostedReduction
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
    reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig
  let R_sat := withCodec2Sat w R₀
  let R_lift := liftRestRed2 I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
    (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) R_sat
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  let Rp' := guardPurePrefixRed2 S ℓ w Rp
  have hPure := red2Ops_isPure_liftRestRed2 (W := SessG ℓ) MP R_sat
  have hPreEq : ∀ ρ, Rp.handlePre.eval ρ = R_lift.handlePre.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hPostEq : ∀ ρ, Rp.handlePost.eval ρ = R_lift.handlePost.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hResEq : ∀ ρ, Rp'.resume.eval ρ = R_lift.resume.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hFinEq : ∀ ρ, Rp'.finish.eval ρ = R_lift.finish.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hfin : ∀ s_out b_out,
      IsQueryBoundP (Rp'.finish.eval (.cons s_out (.cons b_out (.cons flip .nil))))
        (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := by
    intro s_out b_out
    rw [hFinEq]
    refine liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.finish _ ?_
    exact (subs.finishPrefixC_queries b_on qStart
      (Γ := [drvHaltedTy subs, .bool, .bool]) (.fst .v0) .v1 .v2 (fun _ => 1)).le
  by_cases hkInst : k < nInst
  · have hkMin : min k nInst = k := Nat.min_eq_left (Nat.le_of_lt hkInst)
    rcases p with ⟨c0, m⟩
    cases m with
    | done b_out s_out =>
      dsimp only [TwoStageCostedReduction.eval2]
      rw [pure_bind]
      exact (hfin s_out b_out).mono (Nat.zero_le _)
    | paused t c p_idx s_p cont =>
      have hcont : ∀ v, (cont v).IsQueryBoundP
          (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true)
          q_k :=
        paused_qb_of_mem_support_eval1 Rp' (fun _ => oa) () qTot false q_k
          (fun _ => hInst0) c0 t c p_idx s_p cont hp_raw
      have hres0 : IsQueryBoundP (Rp'.resume.eval (.cons s_p (.cons p_idx (.cons flip .nil))))
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := by
        rw [hResEq]
        exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.resume _ (by simp [R_orig, Comp.queries])
      have hU_lift : ∀ m', ((prefixLiftIface ℓ Pt MP w hw0).fwdU m').IsQueryBoundP
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := by
        intro m'
        exact fwdU_withOpQ_isQueryBoundP_zero (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
          (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I)
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true)
          (fun m'' => IsQueryBoundP.of_imp
            (fun i hi => by rcases i with _ | _ <;> simp [modelE, TEmbed.mid, modelCls, wQ] at hi ⊢)
            (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 m'')) m'
      have hStep : ∀ (t' : (BhG S ℓ).Domain) (s' : (drvHaltedTy subs).denote),
          IsQueryBoundP
            (Rp'.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)))
            (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true)
            (if (bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) (.inr t')) =
              true then 1 else 0) := by
        intro t' s'
        change IsQueryBoundP
          (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval
                (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)) = true
           then Rp.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil))
           else pure ((.inl (.inl (.inl ())), s')))
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) _
        by_cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval
            (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)) = true
        · simp only [hg, ↓reduceIte]; rw [hPostEq]
          let s0 : (drvHaltedTy subs).denote := s'
          rcases t' with (kq | cq) | ⟨i, sq⟩
          · rw [e2eTargetGameCodecSat_qenc_inl]
            simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
            have hEvalBranch :
                R_lift.handlePost.eval
                  (.cons s' (.cons (t := (e2eTargetGameCodecSat S ℓ Pt w).Q)
                    ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) =
                (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
                  (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                    (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
                      (prefixKiStepHaltedC subs b_on .v2 .v0)))).eval
                  (.cons (keyIndQenc kq)
                    (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
                      (Sum.inl (keyIndQenc kq))
                      (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                        ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)))) := by
              dsimp only [R_lift, liftRestRed2, inlRed2]
              rw [Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)),
                Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))]
              change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                  (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
                    (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
                (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                  ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) = _
              dsimp only [prefixHandlePostHalted, reSampC]
              rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                (noStbl I) .v1 rfl]
              change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                (.caseSum .v0 _ _)).eval
                (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
                  (Sum.inl (keyIndQenc kq))
                  (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                    ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil))) = _
              rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                (noStbl I) .v0 rfl]
              rfl
            exact hEvalBranch.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0
              (prefixKiStepHaltedC subs b_on .v2 .v0) _
              (prefixKiStepHaltedC_queries subs b_on .v2 .v0 (fun _ => 1)).le
          · rcases cq with ⟨sid⟩
            rw [e2eTargetGameCodecSat_qenc_inl]
            simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
            let cCtl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (e2eSessionTargetIface ℓ Pt)
                [sidT (ℓ := ℓ) (Pt := Pt) S,
                  Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
                  drvHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
                (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs)) :=
              .bind (subs.localStartHaltedC b_on qStart false .v2 .v0)
                (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))
            have hEvalBranch :
                R_lift.handlePost.eval
                  (.cons s' (.cons (t := (e2eTargetGameCodecSat S ℓ Pt w).Q)
                    ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr ⟨sid⟩))) .nil)) =
                (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
                  (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cCtl))).eval
                  (.cons (sidV sid)
                    (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
                      (Sum.inr (sidV sid))
                      (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                        ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr ⟨sid⟩))) .nil)))) := by
              dsimp only [R_lift, liftRestRed2, inlRed2]
              rw [Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)),
                Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))]
              change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                  (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
                    (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
                (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                  ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr ⟨sid⟩))) .nil)) =
                (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                  (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cCtl)).eval _
              dsimp only [prefixHandlePostHalted, cCtl, reSampC]
              rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                (noStbl I) .v1 rfl]
              change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                (.caseSum .v0 _ _)).eval
                (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S))
                  (Sum.inr (sidV sid))
                  (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                    ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr ⟨sid⟩))) .nil))) = _
              rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                (noStbl I) .v0 rfl]
              rfl
            exact hEvalBranch.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0 cCtl _
              (by simp [cCtl, Comp.queries, subs.localStartHaltedC_queries])
          · rw [e2eTargetGameCodecSat_qenc_inr]
            by_cases hik : (i == k) = true
            · simp only [bhClassifyTarget, bhClassifyTargetOnly, hik, ↓reduceIte]
              exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.handlePost _
                (prefixHandlePostHalted_queries_le subs b_on qStart qInst qep (min k nInst))
            · have hikf : (i == k) = false := Bool.eq_false_iff.mpr hik
              simp only [bhClassifyTarget, bhClassifyTargetOnly, hikf, Bool.false_eq_true, ↓reduceIte]
              have hne : min i (2 ^ (w - 2)) ≠ min k nInst := by
                rw [hkMin]
                have hne0 : i ≠ k := fun hEq => hik (beq_iff_eq.mpr hEq)
                by_cases hi : i ≤ 2 ^ (w - 2)
                · rw [Nat.min_eq_left hi]; exact hne0
                · rw [Nat.min_eq_right (by omega)]; omega
              have hdec : decide (min i (2 ^ (w - 2)) = min k nInst) = false := decide_eq_false hne
              let cLoc : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                  (e2eSessionTargetIface ℓ Pt)
                  [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs,
                    (e2eTargetGameCodec S ℓ Pt).Q]
                  (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs)) :=
                .bind (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
                  (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))
              have hEvalBranch :
                  R_lift.handlePost.eval
                    (.cons s' (.cons (t := (e2eTargetGameCodecSat S ℓ Pt w).Q)
                      ((e2eTargetGameCodec S ℓ Pt).qenc
                        (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil)) =
                  (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
                    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cLoc))).eval
                    (.cons (min i (2 ^ (w - 2)), smQenc sq)
                      (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                        ((e2eTargetGameCodec S ℓ Pt).qenc
                          (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) := by
                dsimp only [R_lift, liftRestRed2, inlRed2]
                rw [Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)),
                  Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))]
                change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                    (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
                      (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
                  (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                    ((e2eTargetGameCodec S ℓ Pt).qenc
                      (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil)) =
                  (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cLoc)).eval _
                dsimp only [prefixHandlePostHalted, cLoc, reSampC]
                rw [liftC_caseSum_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                  (noStbl I) .v1 rfl]
                change (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
                  (.ite (.eqN (.fst .v0) (.nat (min k nInst))) _ _)).eval
                  (.cons (min i (2 ^ (w - 2)), smQenc sq)
                    (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                      ((e2eTargetGameCodec S ℓ Pt).qenc
                        (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) = _
                rw [liftC_ite_eval I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
                  (noStbl I) (.eqN (.fst .v0) (.nat (min k nInst))) rfl]
                have hCond :
                    (Expr.eqN (.fst .v0) (.nat (min k nInst)) :
                      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                        [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs,
                          (e2eTargetGameCodec S ℓ Pt).Q] .bool).eval
                      (.cons (min i (2 ^ (w - 2)), smQenc sq)
                        (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
                          ((e2eTargetGameCodec S ℓ Pt).qenc
                            (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) =
                    decide (min i (2 ^ (w - 2)) = min k nInst) := rfl
                rw [hCond, hdec]
                rfl
              exact hEvalBranch.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0 cLoc _
                (by simp [cLoc, Comp.queries, subs.haltedStepLocalSmC_queries])
        · simp only [Bool.not_eq_true _ |>.mp hg, Bool.false_eq_true, ↓reduceIte]
          exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      dsimp only [TwoStageCostedReduction.eval2]
      refine (isQueryBoundP_bind hres0 ?_).mono (by show 0 + (q_k + 0) ≤ q_k; omega)
      intro rs _
      have hGoal : ∀ (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [drvHaltedTy subs, (e2eTargetGameCodecSat S ℓ Pt w).Q]
          (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (drvHaltedTy subs))),
          (∀ (t' : (BhG S ℓ).Domain) (s' : (drvHaltedTy subs).denote),
            IsQueryBoundP
              (cPost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)))
              (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true)
              (if (bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) (.inr t')) =
                true then 1 else 0)) →
          IsQueryBoundP
            (runFuel (I := prefixLiftIface ℓ Pt MP w hw0) (C := e2eTargetGameCodecSat S ℓ Pt w)
              cPost false (cont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1)) qTot rs.2)
            (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k :=
        fun cPost hSt => runFuel_qb_aux (aOut := .bool) cPost
          (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true)
          (fun _ h => Bool.false_ne_true h)
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true)
          hU_lift hSt false
          (cont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1))
          (hcont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1)) qTot rs.2
      exact isQueryBoundP_bind (hGoal Rp'.handlePost hStep) fun pOut _ => hfin pOut.2 pOut.1
  · exact guardedPrefixRed_eval2_sess_isQueryBoundP_ge S ℓ MP qep w hw0 b_on qStart qInst qTot k
      nInst q_k hkInst subs hPromFalse oa p hp_raw flip

/-- All-branch per-instance `SessG ℓ` bound `![qs k, c] 0 = qs k` on
`haltedPurePrefixRed2Guarded.eval2`. -/
theorem haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S oa b qStart qs)
    {ιo : Type} {spec' : OracleSpec ιo}
    (impl : QueryImpl (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (OracleComp spec'))
    (P_sess : ιo → Prop) [DecidablePred P_sess]
    (hImpl0 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = false →
      IsQueryBoundP (impl q) P_sess 0)
    (hImpl1 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = true →
      IsQueryBoundP (impl q) P_sess 1)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    ∀ p ∈ support (simulateQ impl
        (Rp'.eval1 (fun _ => oa) () (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false)),
      ∀ flip : Bool,
        IsQueryBoundP
          (simulateQ impl
            (Rp'.eval2 p.2 flip (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false))
          P_sess (qs k) := by
  intro p hp flip
  apply isQueryBoundP_simulateQ_of_imp impl
    (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) P_sess
    (fun q hqf => hImpl0 q (Bool.eq_false_iff.mpr hqf)) hImpl1
  have hp_raw0 := support_simulateQ_mem impl _ hp
  subst hRp'
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs := haltedClampedSubs nInst
    (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
  exact guardedPrefixRed_eval2_sess_isQueryBoundP_aux S ℓ MP qep w hw0 b_on qStart
    (Finset.sup (Finset.range qStart) qs)
    (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    k nInst (qs k) hwInst subs
    (fun idxOptE σE hqi hqσ ρ vProm hvProm =>
      promoteSlotK_nInst_support_inl S ℓ MP w hw0 nInst idxOptE σE hqi hqσ ρ vProm
        (by rw [Comp.inlR_eval] at hvProm; exact hvProm))
    oa (hBh.inst k hk) p hp_raw0 flip

end GuardedQueryBoundsAndSim

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
