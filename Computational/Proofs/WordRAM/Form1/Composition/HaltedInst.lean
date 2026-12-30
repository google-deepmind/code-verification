/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.E2EStateRepr -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps

/-!
# Saturating Game Codec & `redsHalted` Pure-Reduction Instantiation (`HaltedInst`, SC5)

Untrusted, proofs only (`Computational/Proofs/`). Defines saturating `e2eTargetGameCodecSat`,
`withCodecSat`/`withCodec2Sat`, proves the unconditional `InstsLenLe` invariant and exact
`reSampR`/`reSampR2` DSL invariance on `redsHalted`, and instantiates `haltedPureKindRedSat` /
`haltedPurePrefixRed2Sat` with cost, size, active-tag, and `MP.sim` evaluation bridges.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedInst

open scoped BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var anyML atomicE2EOps atomicPureOps atomicSig consumeFirstML
  e2eKeyIndTargetIface e2eSessionTargetIface findML foldML handlerImpl iterM mapML prefixCtxT
  runFuel smQenc)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhTargetGameSpec
  e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhE2EMirrorE e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmCost
  haltedStepLocalSmCost_le haltedStepLocalSmGenC haltedStepLocalSmGenC_cost
  haltedStepLocalSmGenC_eval haltedStepLocalSmGenC_queries haltedStepLocalSmGenC_size
  haltedStepLocalSmSize haltedStepLocalSmSize_le)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE emptyDrvStateHaltedE
  extSmStepHaltedC kiStepBodyClampedC kiStepHaltedClampedC localStartBodyClampedC
  localStartHaltedClampedC promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp_eval lift1Expr_eval)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE initKindC liftE2EExpr_eval
  liftLet1E mirrorClampedBodyE mirrorClampedE sessHTy wk1E)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.E2E.Dsl.KindRedHalted (HaltedKindSubprograms drvKindHaltedTy
  kindHandleHalted kindHandleHalted_eval_ctl kindHandleHalted_eval_ki kindHandleHalted_eval_sm
  kindRedHalted kindStartStepHaltedC)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV e2eKeyIndStateTy eCaseOpt eLet
  env_get_succ env_get_zero letV v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_eval_ctl prefixHandlePostHalted_eval_ki
  prefixHandlePostHalted_eval_sm prefixHandlePreHalted prefixHandlePreHalted_eval_ctl
  prefixHandlePreHalted_eval_ki prefixHandlePreHalted_eval_sm prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvInsts drvSetInstsAndMetaE
  drvSetInstsAndPausedE finishStartSpkGenE)
open Computational.Proofs.ReductionDsl.OpQuery (inlRed_eval liftRed simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl sim_ansOK_raw)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  size_reSampR2 totalCost_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps (redsHalted_kindRed_nonHmac
  redsHalted_reSampR2_prefixRed_nonHmac)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos pureKindRedOf
  pureKindRedOf_opSize_le_cap pureKindRedOf_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag e2eSessionReSampFn
  liftPureRed liftPureRed2 liftPureRed2_totalCost_le122 prefixLiftIface
  red2Ops_liftPureRed2_opSize_le redOps_isPure_liftRestRed redQueriesIn2_liftPureRed2
  simulateQ_liftPureRed2_eval1 simulateQ_liftPureRed2_eval2)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap pureifyRed_eval
  size_le_compOpSizeCap_of_ramWidthOK_sq)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)

/-! ## §1. Saturating Game Codec `e2eTargetGameCodecSat`, `withCodecSat`, & `withCodec2Sat` -/

section SatCodec

@[expose] def e2eTargetGameCodecSat (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty) (w : ℕ) :
    GameCodec (atomicSig ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) where
  Q := (e2eTargetGameCodec S ℓ Pt).Q
  R := (e2eTargetGameCodec S ℓ Pt).R
  qenc
    | .inl a => (e2eTargetGameCodec S ℓ Pt).qenc (.inl a)
    | .inr ⟨i, sq⟩ => (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩)
  rdec := (e2eTargetGameCodec S ℓ Pt).rdec
  codecCost := (e2eTargetGameCodec S ℓ Pt).codecCost

@[simp] theorem e2eTargetGameCodecSat_Q (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).Q = (e2eTargetGameCodec S ℓ Pt).Q := rfl

@[simp] theorem e2eTargetGameCodecSat_R (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).R = (e2eTargetGameCodec S ℓ Pt).R := rfl

@[simp] theorem e2eTargetGameCodecSat_rdec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).rdec = (e2eTargetGameCodec S ℓ Pt).rdec := rfl

@[simp] theorem e2eTargetGameCodecSat_codecCost (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).codecCost = (e2eTargetGameCodec S ℓ Pt).codecCost := rfl

theorem e2eTargetGameCodecSat_qenc_inl (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (a : SignalPqxdh.KeyIndQuery S ⊕ CryptoVerification.E2E.BHDRCtlQuery S) :
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl a) = (e2eTargetGameCodec S ℓ Pt).qenc (.inl a) := rfl

theorem e2eTargetGameCodecSat_qenc_inr (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (i : ℕ) (sq : (SessG ℓ).Domain) :
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
      (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) := rfl

theorem e2eTargetGameCodecSat_qenc_inr_eq_of_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    {i : ℕ} (hi : i ≤ 2 ^ (w - 2)) (sq : (SessG ℓ).Domain) :
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
      (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨i, sq⟩) := by
  rw [e2eTargetGameCodecSat_qenc_inr, Nat.min_eq_left hi]

@[expose] def withCodecSat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodecSat S ℓ Pt w) rIn aIn aOut out where
  σ := R.σ; init := R.init; handle := R.handle; finish := R.finish

@[expose] def withCodec2Sat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodecSat S ℓ Pt w) rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := R.init; handlePre := R.handlePre
  chDone := R.chDone; resume := R.resume; handlePost := R.handlePost; finish := R.finish

@[simp] theorem withCodecSat_totalCost {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) (q : ℕ) :
    (withCodecSat w R).totalCost q = R.totalCost q := rfl

@[simp] theorem withCodecSat_size {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    (withCodecSat w R).size = R.size := rfl

@[simp] theorem redOps_withCodecSat_iff {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (P : O.Op → Prop) (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    RedOps P (withCodecSat w R) ↔ RedOps P R := Iff.rfl

@[simp] theorem redQueriesIn_withCodecSat_iff {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (U : I.Tag → Prop) (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    RedQueriesIn U (withCodecSat w R) ↔ RedQueriesIn U R :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

@[simp] theorem liftPureRed_withCodecSat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    liftPureRed MP (withCodecSat w R) = withCodecSat w (liftPureRed MP R) := rfl

@[simp] theorem withCodec2Sat_totalCost {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (withCodec2Sat w R).totalCost q = R.totalCost q := rfl

@[simp] theorem withCodec2Sat_size {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    (withCodec2Sat w R).size = R.size := rfl

@[simp] theorem liftPureRed2_withCodec2Sat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    liftPureRed2 MP (withCodec2Sat w R) = withCodec2Sat w (liftPureRed2 MP R) := rfl

end SatCodec

/-! ## §2. Unconditional Syntactic `InstsLenLe` Invariant & Exact `redsHalted` DSL Equivalence -/

section SyntacticInvariance

@[expose] def InstsLenLe {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {H : Type} (nInst : ℕ)
    (s : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote × H) : Prop :=
  s.1.2.2.2.1.length ≤ nInst + 1

private theorem withCodecSat_eval_eq_of_inv {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out)
    (Inv : R.σ.denote → Prop) (x : rIn.denote)
    (hInit : ∀ p ∈ support (R.init.eval (.cons x .nil)), Inv p.2)
    (hEq : ∀ s t, Inv s →
      R.handle.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        R.handle.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)))
    (hPres : ∀ s t p, Inv s →
      p ∈ support (R.handle.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) → Inv p.2)
    (Adv : aIn.denote → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) aOut.denote) :
    (withCodecSat w R).eval Adv x = R.eval Adv x := by
  have hLoop : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) s, Inv s →
      (simulateQ (handlerImpl (C := e2eTargetGameCodecSat S ℓ Pt w) R.handle) oa).run s =
        (simulateQ (handlerImpl (C := e2eTargetGameCodec S ℓ Pt) R.handle) oa).run s := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; rfl
    | query_bind q _ ih =>
        intro s hs; rcases q with _ | t
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, handlerImpl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          exact bind_congr fun v => ih v s hs
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, handlerImpl, StateT.run_bind, StateT.run_mk, e2eTargetGameCodecSat_rdec, bind_assoc]
          refine (congrArg (· >>= _) (hEq s t hs)).trans (OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_)
          simp only [pure_bind]; exact ih ((e2eTargetGameCodec S ℓ Pt).rdec t p.1) p.2 (hPres s t p hs hp)
  unfold CostedReduction.eval CostedReduction.impl withCodecSat; dsimp only
  exact OracleComp.bind_congr_of_forall_mem_support _ fun p hp => congrArg (· >>= _) (hLoop (Adv p.1) p.2 (hInit p hp))

theorem withCodec2Sat_eval1_and_eval2_eq_of_inv {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out)
    (Inv : R.σ.denote → Prop) (x : rIn.denote) (fuel₁ fuel₂ : ℕ) (dflt : aOut.denote)
    (hInit : ∀ p ∈ support (R.init.eval (.cons x .nil)), Inv p.2)
    (hEqPre : ∀ s t, Inv s →
      R.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        R.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)))
    (hPresPre : ∀ s t res, Inv s →
      res ∈ support (R.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with | .inl (_, s') => Inv s' | .inr (_, _, s') => Inv s')
    (hPresRes : ∀ s p y q, Inv s → q ∈ support (R.resume.eval (.cons s (.cons p (.cons y .nil)))) → Inv q.2)
    (hEqPost : ∀ s t, Inv s →
      R.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        R.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)))
    (hPresPost : ∀ s t p, Inv s →
      p ∈ support (R.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) → Inv p.2)
    (Adv : aIn.denote → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) aOut.denote) :
    (withCodec2Sat w R).eval1 Adv x fuel₁ dflt = R.eval1 Adv x fuel₁ dflt ∧
    ∀ o ∈ support (R.eval1 Adv x fuel₁ dflt), ∀ y : rIn2.denote,
      (withCodec2Sat w R).eval2 o.2 y fuel₂ dflt = R.eval2 o.2 y fuel₂ dflt := by
  have hRun1 : ∀ {α : Type} (d : α) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (fuel : ℕ) (s : R.σ.denote), Inv s →
      (withCodec2Sat w R).run1 d oa fuel s = R.run1 d oa fuel s ∧
      ∀ m ∈ support (R.run1 d oa fuel s), match m with | .done _ s' => Inv s' | .paused _ _ _ s' _ => Inv s' := by
    intro α d oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro _ s hs; refine ⟨rfl, fun m hm => ?_⟩
        simp only [TwoStageCostedReduction.run1, construct_pure, support_pure, Set.mem_singleton_iff] at hm
        subst hm; exact hs
    | query_bind q _ ih =>
        intro fuel s hs; rcases q with _ | t
        · simp only [TwoStageCostedReduction.run1, construct_query_bind, withCodec2Sat]
          refine ⟨bind_congr fun v => (ih v fuel s hs).1, fun m hm => ?_⟩
          rw [mem_support_bind_iff] at hm; obtain ⟨v, _, hm'⟩ := hm; exact (ih v fuel s hs).2 m hm'
        · cases fuel with
          | zero =>
              simp only [TwoStageCostedReduction.run1, construct_query_bind, support_pure, Set.mem_singleton_iff]
              exact ⟨rfl, fun m hm => by subst hm; exact hs⟩
          | succ f =>
              simp only [TwoStageCostedReduction.run1, construct_query_bind, withCodec2Sat, e2eTargetGameCodecSat_rdec]
              refine ⟨(congrArg (· >>= _) (hEqPre s t hs)).trans (OracleComp.bind_congr_of_forall_mem_support _ fun res hres => ?_),
                fun m hm => ?_⟩
              · rcases res with ⟨v, s'⟩ | ⟨_, _, _⟩
                · exact (ih ((e2eTargetGameCodec S ℓ Pt).rdec t v) f s' (hPresPre s t (.inl (v, s')) hs hres)).1
                · rfl
              · rw [mem_support_bind_iff] at hm; obtain ⟨res, hres, hm'⟩ := hm
                rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
                · exact (ih ((e2eTargetGameCodec S ℓ Pt).rdec t v) f s' (hPresPre s t (.inl (v, s')) hs hres)).2 m hm'
                · rw [support_pure, Set.mem_singleton_iff] at hm'; subst hm'
                  exact hPresPre s t (.inr (c, p, s')) hs hres
  have hFuel : ∀ {α : Type} (d : α) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (fuel : ℕ) (s : R.σ.denote), Inv s →
      runFuel (C := e2eTargetGameCodecSat S ℓ Pt w) R.handlePost d oa fuel s =
        runFuel (C := e2eTargetGameCodec S ℓ Pt) R.handlePost d oa fuel s := by
    intro α d oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; rfl
    | query_bind q _ ih =>
        intro fuel s hs; rcases q with _ | t
        · simp only [runFuel, construct_query_bind]; exact bind_congr fun v => ih v fuel s hs
        · cases fuel with
          | zero => rfl
          | succ f =>
              simp only [runFuel, construct_query_bind, e2eTargetGameCodecSat_rdec]
              exact (congrArg (· >>= _) (hEqPost s t hs)).trans
                (OracleComp.bind_congr_of_forall_mem_support _ fun p hp =>
                  ih ((e2eTargetGameCodec S ℓ Pt).rdec t p.1) f p.2 (hPresPost s t p hs hp))
  refine ⟨?_, ?_⟩
  · unfold TwoStageCostedReduction.eval1
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a, s⟩ hp => ?_
    dsimp only; rw [(hRun1 dflt (Adv a) fuel₁ s (hInit (a, s) hp)).1]
    exact bind_congr fun m => by cases m <;> rfl
  · intro o ho y; unfold TwoStageCostedReduction.eval1 at ho
    rw [mem_support_bind_iff] at ho; obtain ⟨⟨a, s₀⟩, hp₀, ho⟩ := ho
    rw [mem_support_bind_iff] at ho; obtain ⟨m, hm, ho⟩ := ho
    have hmInv := (hRun1 dflt (Adv a) fuel₁ s₀ (hInit (a, s₀) hp₀)).2 m hm
    rcases m with ⟨_, _⟩ | ⟨t, _, p, s', k⟩
    · rw [mem_support_bind_iff] at ho; obtain ⟨_, _, ho⟩ := ho
      rw [support_pure, Set.mem_singleton_iff] at ho; subst ho; rfl
    · rw [support_pure, Set.mem_singleton_iff] at ho; subst ho
      dsimp only [TwoStageCostedReduction.eval2, withCodec2Sat, e2eTargetGameCodecSat_rdec]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun q hq => ?_
      exact congrArg (fun z => z >>= fun x' => R.finish.eval (.cons x'.2 (.cons x'.1 (.cons y .nil))))
        (hFuel dflt (k ((e2eTargetGameCodec S ℓ Pt).rdec t q.1)) fuel₂ q.2 (hPresRes s' p y q hmInv hq))

private theorem support_reSampC_subset {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I)
    (hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support (I.fwdU n))
    (hf : ∀ s x, support (f s x) ⊆ support (I.smp.samp s x)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ),
      support ((reSampC f c).eval ρ) ⊆ support (c.eval ρ) := by
  have hCoin : ∀ {α : Type} (p : ProbComp α),
      support (simulateQ (QueryImpl.mk I.fwdU) p) = support p := by
    intro α p; induction p using OracleComp.inductionOn with
    | pure _ => simp only [simulateQ_pure, support_pure]
    | query_bind n _ ih =>
        ext x; simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
        exact ⟨fun ⟨u, _, hx⟩ => ⟨u, mem_support_query n u, ih u ▸ hx⟩,
          fun ⟨u, _, hx⟩ => ⟨u, hcSupp n u, (ih u).symm ▸ hx⟩⟩
  have hBind : ∀ {α β : Type} {a a' : OracleComp T α} {k k' : α → OracleComp T β},
      support a ⊆ support a' → (∀ x, support (k x) ⊆ support (k' x)) →
      support (a >>= k) ⊆ support (a' >>= k') := fun ha hk _ hv => by
    rw [mem_support_bind_iff] at hv ⊢; obtain ⟨x, hx, hv⟩ := hv; exact ⟨x, ha hx, hk x hv⟩
  intro Γ t c; induction c with
  | ret _ | query _ _ => intro _; exact Set.Subset.rfl
  | sample s e =>
      intro ρ; dsimp only [reSampC, Comp.eval, reSampI, Iface.liftP]
      rw [hCoin, hCoin]; exact hf s (e.eval ρ)
  | bind _ _ ihc ihk => intro ρ; exact hBind (ihc ρ) fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd => intro ρ; dsimp only [reSampC, Comp.eval]; split; exact ihc ρ; exact ihd ρ
  | caseOpt e _ _ ihn ihs =>
      intro ρ; dsimp only [reSampC, Comp.eval]; cases e.eval ρ with
      | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
      intro ρ; dsimp only [reSampC, Comp.eval]; cases e.eval ρ with
      | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | iter n e body ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go1 : ∀ m acc, support (iterM (fun a => (reSampC f body).eval (.cons a ρ)) m acc) ⊆
          support (iterM (fun a => body.eval (.cons a ρ)) m acc)
        | 0, _ => Set.Subset.rfl
        | _ + 1, acc => hBind (ih (.cons acc ρ)) (go1 _)
      exact go1 n (e.eval ρ)
  | findM _ _ p ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go2 : ∀ xs, support (findML (fun x => (reSampC f p).eval (.cons x ρ)) xs) ⊆
          support (findML (fun x => p.eval (.cons x ρ)) xs)
        | [] => Set.Subset.rfl
        | x :: xs => hBind (ih (.cons x ρ)) fun b => by cases b; exact go2 xs; exact Set.Subset.rfl
      exact go2 _
  | anyM _ _ p ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go3 : ∀ xs, support (anyML (fun x => (reSampC f p).eval (.cons x ρ)) xs) ⊆
          support (anyML (fun x => p.eval (.cons x ρ)) xs)
        | [] => Set.Subset.rfl
        | x :: xs => hBind (ih (.cons x ρ)) fun b => by cases b; exact go3 xs; exact Set.Subset.rfl
      exact go3 _
  | mapM _ _ f₀ ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go4 : ∀ xs, support (mapML (fun x => (reSampC f f₀).eval (.cons x ρ)) xs) ⊆
          support (mapML (fun x => f₀.eval (.cons x ρ)) xs)
        | [] => Set.Subset.rfl
        | x :: xs => hBind (ih (.cons x ρ)) fun _ => hBind (go4 xs) fun _ => Set.Subset.rfl
      exact go4 _
  | consumeFirstM _ _ p mk ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go5 : ∀ xs, support (consumeFirstML (fun x => (reSampC f p).eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs) ⊆
          support (consumeFirstML (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs)
        | [] => Set.Subset.rfl
        | x :: xs => hBind (ih (.cons x ρ)) fun b => by cases b; exact hBind (go5 xs) fun _ => Set.Subset.rfl; exact Set.Subset.rfl
      exact go5 _
  | foldM _ _ z g ih =>
      intro ρ; dsimp only [reSampC, Comp.eval]
      let rec go6 : ∀ xs acc, support (foldML (fun x a => (reSampC f g).eval (.cons x (.cons a ρ))) acc xs) ⊆
          support (foldML (fun x a => g.eval (.cons x (.cons a ρ))) acc xs)
        | [], _ => Set.Subset.rfl
        | x :: xs, acc => hBind (ih (.cons x (.cons acc ρ))) (go6 xs)
      exact go6 _ (z.eval ρ)

section InstsHelpers

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem unliftVal_liftVal {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

private theorem unliftVal_prod_fst {a b : Ty (e2eSig ℓ)} (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).1 = unliftVal (Pt := Pt) (t := a) p.1 := by
  have h := congrArg Prod.fst (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h; have h2 := congrArg (unliftVal (Pt := Pt) (t := a)) h; rwa [unliftVal_liftVal] at h2

private theorem unliftVal_prod_snd {a b : Ty (e2eSig ℓ)} (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).2 = unliftVal (Pt := Pt) (t := b) p.2 := by
  have h := congrArg Prod.snd (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h; have h2 := congrArg (unliftVal (Pt := Pt) (t := b)) h; rwa [unliftVal_liftVal] at h2

@[simp] private theorem env_get_zero_any {S₀ : Sig} {Γ : List (Ty S₀)} {τ : Ty S₀} (x : τ.denote) (ρ : Env Γ) :
    Env.get (.cons x ρ) .zero = x := rfl

@[simp] private theorem env_get_succ_any {S₀ : Sig} {Γ : List (Ty S₀)} {σ τ : Ty S₀} (x : σ.denote) (ρ : Env Γ) (i : Var Γ τ) :
    Env.get (.cons x ρ) (.succ i) = Env.get ρ i := rfl

private theorem unliftVal_drvInsts_length (y : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftVal y).2.2.2.1.length = y.2.2.2.1.length := by
  simpa only [liftVal, List.length_map] using
    congrArg (fun z : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote => z.2.2.2.1.length) (liftVal_unliftVal y)

private theorem liftVal_drvInsts_length (d : (e2eDrvStateTy S ℓ).denote) :
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.1.length = d.2.2.2.1.length := by
  simp only [liftVal, List.length_map]

private theorem liftLet1E_eval_eq {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) argTy))
    (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) (ρ : Env Γ) (x : argTy.denote) (hx : argE.eval ρ = liftVal (Pt := Pt) x) :
    (liftLet1E (P := P) (C := C) (K := K) (decT := decT) (encT := encT) argE bodyE).eval ρ =
      liftVal (Pt := Pt) (bodyE.eval (.cons x .nil)) := by
  simp only [liftLet1E, Expr.eval, hx, Expr.wkTop1_eval]; exact liftE2EExpr_eval bodyE (.cons x .nil)

private theorem foldr_get_none_of_le {α : Type} (L i : ℕ) (h : L ≤ i) :
    ∀ (ys : List α), (ys.foldr (fun x (acc : ℕ × Option α) => (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2)) (0, none)).2 = none
  | [] => rfl
  | _ :: ys => by dsimp only [List.foldr]; rw [decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact foldr_get_none_of_le L i h ys

private theorem foldr_cons_snd_length {α β : Type} (step : α → ℕ × List β → β) :
    ∀ (ys : List α), (ys.foldr (fun x (acc : ℕ × List β) => (acc.1 + 1, step x acc :: acc.2)) (0, [])).2.length = ys.length
  | [] => rfl
  | _ :: ys => by simp only [List.foldr, List.length_cons, foldr_cons_snd_length step ys]

private theorem of_ite_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {b : Ty S₀}
    {cE : Expr O Γ .bool} {tE eE : Expr O Γ b} {ρ : Env Γ} {c : b.denote} {R : Prop}
    (h : (Expr.ite cE tE eE).eval ρ = c) (h1 : tE.eval ρ = c → R) (h2 : eE.eval ρ = c → R) : R := by
  dsimp only [Expr.eval] at h; split_ifs at h; exact h1 h; exact h2 h

private theorem of_caseOpt_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {optE : Expr O Γ (.opt a)} {nE : Expr O Γ b} {sE : Expr O (a :: Γ) b} {ρ : Env Γ} {c : b.denote} {R : Prop}
    (h : (Expr.caseOpt optE nE sE).eval ρ = c) (h1 : nE.eval ρ = c → R) (h2 : ∀ x, sE.eval (.cons x ρ) = c → R) : R := by
  dsimp only [Expr.eval] at h; generalize optE.eval ρ = o at h; cases o with | none => exact h1 h | some x => exact h2 x h

private theorem of_mem_support_caseOpt_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {a b : Ty S₀} {optE : Expr O Γ (.opt a)} {nC : Comp O I₀ Γ b} {sC : Comp O I₀ (a :: Γ) b}
    {ρ : Env Γ} {v : b.denote} {R : Prop} (hv : v ∈ support ((Comp.caseOpt optE nC sC).eval ρ))
    (h1 : v ∈ support (nC.eval ρ) → R) (h2 : ∀ x, v ∈ support (sC.eval (.cons x ρ)) → R) : R := by
  dsimp only [Comp.eval] at hv; generalize optE.eval ρ = o at hv; cases o with | none => exact h1 hv | some x => exact h2 x hv

private theorem eval_bind_ret_any {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    {Γ : List (Ty S₀)} {a b : Ty S₀} (e : Expr O Γ a) (k : Comp O I₀ (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => k.eval (.cons x ρ))

private theorem reSampC_bind_ret_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I₀ : Iface S₀ T}
    (f : SampFn I₀) {Γ : List (Ty S₀)} {a b : Ty S₀} (e : Expr O Γ a) (k : Comp O I₀ (a :: Γ) b) (ρ : Env Γ) :
    (reSampC f (.bind (.ret e) k)).eval ρ = (reSampC f k).eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => (reSampC f k).eval (.cons x ρ))

private theorem eval_letE_any {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE e k).eval ρ = k.eval (.cons (e.eval ρ) ρ) := rfl

private theorem eval_ite_any {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a : Ty S₀}
    (c : Expr O Γ .bool) (t e : Expr O Γ a) (ρ : Env Γ) :
    (Expr.ite c t e).eval ρ = if c.eval ρ = true then t.eval ρ else e.eval ρ := rfl

private theorem eval_caseOpt_any {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.caseOpt e n s).eval ρ = match e.eval ρ with | none => n.eval ρ | some x => s.eval (.cons x ρ) := rfl

private theorem eval_pair_fst_any {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e1 : Expr O Γ a) (e2 : Expr O Γ b) (ρ : Env Γ) :
    ((Expr.pair e1 e2).eval ρ).1 = e1.eval ρ := rfl

private theorem eval_pair_snd_any {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e1 : Expr O Γ a) (e2 : Expr O Γ b) (ρ : Env Γ) :
    ((Expr.pair e1 e2).eval ρ).2 = e2.eval ρ := rfl

private theorem eval_inr_ne_inl {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {e : Expr O Γ b} {ρ : Env Γ} {x : a.denote}
    (h : (Expr.inr e : Expr O Γ (.sum a b)).eval ρ = .inl x) : False := by
  cases h

private theorem eval_inl_pair_eq_snd {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b c : Ty S₀}
    {e1 : Expr O Γ a} {e2 : Expr O Γ b} {ρ : Env Γ} {r0 : a.denote} {s' : b.denote}
    (h : (Expr.inl (.pair e1 e2) : Expr O Γ (.sum (.prod a b) c)).eval ρ = .inl (r0, s')) :
    s' = e2.eval ρ := by
  injection h with h'; injection h' with _ hs; exact hs.symm

private theorem drvSetInstsAndMetaE_insts {Γ : List (Ty (e2eSig ℓ))}
    (σ : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (insts metaL) (ρ : Env Γ) :
    ((drvSetInstsAndMetaE σ insts metaL).eval ρ).2.2.2.1 = insts.eval ρ := rfl

private theorem listSnocE_eval_len_le (k : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (xs : Expr (e2eOps ℓ P C K decT encT) Γ (.list t)) (x : Expr (e2eOps ℓ P C K decT encT) Γ t) (ρ : Env Γ) :
    ((Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE k xs x).eval ρ).length ≤ k + 1 :=
  List.length_take_le (k + 1) _

private theorem ite_eq_of_branches {α : Type} {P : Prop} [inst : Decidable P] {a b c : α} (h1 : a = c) (h2 : b = c) :
    (if P then a else b) = c := by cases inst; exact h2; exact h1

private theorem bhE2EMirrorE_insts_eq {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT) (ρ : Env Γ) :
    ((bhE2EMirrorE σE kqE krE).eval ρ).2.2.2.1 = (σE.eval ρ).2.2.2.1 := rfl

private theorem prepLocalSmE2EE_eval_of_ge (qStart nCorr nPrins : ℕ)
    (s0 : (e2eDrvStateTy S ℓ).denote) (ix0 : ℕ) (sq0 : CryptoVerification.E2E.Costed.smQT.denote)
    (hle : s0.2.2.2.1.length ≤ ix0) :
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart nCorr nPrins).eval (.cons (s0, (ix0, sq0)) .nil) =
      .inl ((none, (none, none)), s0) := by
  unfold prepLocalSmE2EE
  rw [eval_ite_any]
  refine ite_eq_of_branches rfl ?_
  rw [eval_caseOpt_any]
  have hNone : (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE (O := e2eOps ℓ P C K decT encT) qStart
      (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))).eval (.cons (s0, (ix0, sq0)) .nil) = none := by
    unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
    exact foldr_get_none_of_le s0.2.2.2.1.length ix0 hle (s0.2.2.2.1.take qStart)
  rw [hNone]; rfl

private theorem prepLocalSmE2EE_inl_insts_eq (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    {r0 : (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT).denote} {s' : (e2eDrvStateTy S ℓ).denote}
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl (r0, s')) :
    s'.2.2.2.1 = x.1.2.2.2.1 := by
  unfold prepLocalSmE2EE at h; dsimp only at h
  refine of_ite_eval_eq h (fun h => congrArg (fun d => d.2.2.2.1) (eval_inl_pair_eq_snd h)) (fun h => ?_)
  refine of_caseOpt_eval_eq h (fun h => congrArg (fun d => d.2.2.2.1) (eval_inl_pair_eq_snd h)) (fun _ h => ?_)
  refine of_caseOpt_eval_eq h (fun h => congrArg (fun d => d.2.2.2.1) (eval_inl_pair_eq_snd h)) (fun _ h => ?_)
  rw [eval_letE_any] at h
  refine of_ite_eval_eq h (fun h => by rw [eval_inl_pair_eq_snd h]; rfl) (fun h => ?_)
  refine of_caseOpt_eval_eq h (fun h => congrArg (fun d => d.2.2.2.1) (eval_inl_pair_eq_snd h)) (fun _ h => ?_)
  exact of_caseOpt_eval_eq h (fun h => congrArg (fun d => d.2.2.2.1) (eval_inl_pair_eq_snd h))
    (fun _ h => (eval_inr_ne_inl h).elim)

private theorem prepLocalSmApp_setup (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    (nInst nCorr nPrins : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sH : (Ty.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))).denote)
    (i : ℕ) (sq : (atomicSmQT ℓ Pt).denote) (ρ : Env Γ) :
    let τIn : Ty (atomicSig ℓ Pt) := .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
    let ρIn : Env (τIn :: Γ) := .cons (t := τIn) (sH, (i, sq)) ρ
    let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
    xIn.1.2.2.2.1.length = sH.1.2.2.2.1.length ∧ xIn.2.1 = i ∧
      liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1 = sH.1 ∧
      (ops.appLiftE (prepLocalSmE2EE (S := S) nInst nCorr nPrins) (.pair (.fst (.fst .v0)) (.snd .v0))).eval ρIn =
        liftVal (Pt := Pt) ((prepLocalSmE2EE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) nInst nCorr nPrins).eval (.cons xIn .nil)) := by
  intro τIn ρIn xIn
  refine ⟨by dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst, unliftVal_drvInsts_length],
    by dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_snd, unliftVal_prod_fst]; exact unliftVal_liftVal (t := (.nat : Ty (e2eSig ℓ))) i,
    by dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst, liftVal_unliftVal],
    ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst nCorr nPrins) (.pair (.fst (.fst .v0)) (.snd .v0)) ρIn xIn
      (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm⟩

private theorem reSampC_haltedStepLocalSmGenC_eval_of_ge (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (f : SampFn I₀) (b : SignalPqxdh.QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat) (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) (hle : (σHE.eval ρ).1.2.2.2.1.length ≤ idxE.eval ρ) :
    (reSampC f (haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE)).eval ρ =
      pure ((none, (none, none)), σHE.eval ρ) := by
  unfold haltedStepLocalSmGenC; dsimp only; rw [reSampC_bind_ret_eval, reSampC_bind_ret_eval]
  let sH := σHE.eval ρ; let i := idxE.eval ρ; let sq := sqE.eval ρ
  let nInst := min qSt (min b.q_total S.N_send_tot)
  let τIn : Ty (atomicSig ℓ Pt) := .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (τIn :: Γ) := .cons (t := τIn) (sH, (i, sq)) ρ
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  obtain ⟨hxLen, hxi, hx1, happ⟩ := prepLocalSmApp_setup ops nInst b.q_total b.q_total sH i sq ρ
  have hprep := prepLocalSmE2EE_eval_of_ge (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    nInst b.q_total b.q_total xIn.1 xIn.2.1 xIn.2.2 (by rw [hxLen, hxi]; exact hle)
  rw [show (xIn.1, (xIn.2.1, xIn.2.2)) = xIn from Prod.ext rfl (Prod.eta xIn.2)] at hprep; rw [hprep] at happ
  change (reSampC f (.caseSum .v0 _ _)).eval (.cons ((ops.appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total) (.pair (.fst (.fst .v0)) (.snd .v0))).eval ρIn) ρIn) = _
  rw [happ, show liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ) (Sum.inl ((none, (none, none)), xIn.1)) =
      Sum.inl ((none, (none, none)), liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1) from rfl]
  dsimp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v2, env_get_zero_any, env_get_succ_any]
  rw [hx1]; exact congrArg (fun p => pure ((none, (none, none)), p)) (Prod.eta sH)

private theorem haltedStepLocalSmGenC_insts_len_le (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (b : SignalPqxdh.QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat) (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) {N : ℕ} (hN : min qSt (min b.q_total S.N_send_tot) ≤ N) (hOld : (σHE.eval ρ).1.2.2.2.1.length ≤ N)
    {v : _} (hv : v ∈ support ((haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE).eval ρ)) :
    v.2.1.2.2.2.1.length ≤ N := by
  let nInst := min qSt (min b.q_total S.N_send_tot)
  unfold haltedStepLocalSmGenC at hv; dsimp only at hv; rw [eval_bind_ret_any, eval_bind_ret_any] at hv
  let sH := σHE.eval ρ; let i := idxE.eval ρ; let sq := sqE.eval ρ
  let τIn : Ty (atomicSig ℓ Pt) := .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (τIn :: Γ) := .cons (t := τIn) (sH, (i, sq)) ρ
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  obtain ⟨hxLen, _, _, happ⟩ := prepLocalSmApp_setup ops nInst b.q_total b.q_total sH i sq ρ
  change v ∈ support ((Comp.caseSum .v0 _ _).eval (.cons ((ops.appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total) (.pair (.fst (.fst .v0)) (.snd .v0))).eval ρIn) ρIn)) at hv
  rcases hprep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) nInst b.q_total b.q_total).eval (.cons xIn .nil) with ⟨r0, d'⟩ | act <;>
    rw [hprep] at happ
  · rw [happ, show liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ) (Sum.inl (r0, d')) =
        Sum.inl (liftVal (Pt := Pt) r0, liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d') from rfl] at hv
    dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, env_get_zero_any, env_get_succ_any] at hv
    rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
    have hd' := prepLocalSmE2EE_inl_insts_eq nInst b.q_total b.q_total xIn hprep
    dsimp only at hd' ⊢; rw [liftVal_drvInsts_length, hd', hxLen]; exact hOld
  · rw [happ, show liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ) (Sum.inr act) = Sum.inr (liftVal (Pt := Pt) act) from rfl] at hv
    dsimp only [Comp.eval, Expr.eval, Expr.v0, env_get_zero_any] at hv
    rw [pure_bind, mem_support_bind_iff] at hv; obtain ⟨_, _, hv⟩ := hv
    rw [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp only [Expr.eval]
    rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) nInst) _ _
        (unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) _) (liftVal_unliftVal (t := finishLocalSmInTy S ℓ) _).symm,
      liftVal_drvInsts_length]
    unfold finishLocalSmE2EE Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
    exact ((foldr_cons_snd_length _ _).trans_le (List.length_take_le nInst _)).trans hN

private theorem finishStartSpkGenE_insts_len_le (nInst nPrins nBundles nOpks nSends : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (bModeE : Expr (e2eOps ℓ P C K decT encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (CryptoVerification.E2E.Costed.sidT S)
      (.prod CryptoVerification.E2E.Costed.keyIndRT (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env Γ) {N : ℕ} (hN : nInst + 1 ≤ N) (hOld : (σE.eval ρ).2.2.2.1.length ≤ N) :
    ((finishStartSpkGenE nInst nPrins nBundles nOpks nSends bModeE σE argsE).eval ρ).2.2.2.2.1.length ≤ N := by
  unfold finishStartSpkGenE eLet eCaseOpt v
  rw [eval_letE_any, eval_caseOpt_any]
  split
  · rw [eval_pair_snd_any]; exact hOld
  · rw [eval_caseOpt_any]
    split
    · rw [eval_pair_snd_any]; exact hOld
    · rw [eval_pair_snd_any, drvSetInstsAndMetaE_insts]
      exact (listSnocE_eval_len_le nInst _ _ _).trans hN

private theorem finishStartSpkHaltedClampedC_insts_len_le (b₀ : SignalPqxdh.QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (bmE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .bool))
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT S))
    (kr1E kr2E : Expr (atomicE2EOps ℓ P C K decT encT) Γ _root_.ReductionDsl.keyIndRT)
    (acE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _root_.ReductionDsl.BV256)
    (ρ : Env Γ) (hOld : InstsLenLe (min qStart (min b₀.q_total S.N_send_tot)) (σHE.eval ρ))
    {vOut : _} (hv : vOut ∈ support ((finishStartSpkHaltedClampedC b₀ qStart bmE σHE sidE kr1E kr2E acE).eval ρ)) :
    InstsLenLe (min qStart (min b₀.q_total S.N_send_tot)) vOut.2 := by
  let nInst := min qStart (min b₀.q_total S.N_send_tot)
  unfold finishStartSpkHaltedClampedC at hv; dsimp only [Comp.eval] at hv; rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
  let τσH : Ty (atomicSig ℓ Pt) := .prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))
  let ρ1 : Env (τσH :: Γ) := .cons (t := τσH) (σHE.eval ρ) ρ
  let spkArgTy : Ty (e2eSig ℓ) := .prod (.opt .bool) (.prod (e2eDrvStateTy S ℓ) (.prod (CryptoVerification.E2E.Costed.sidT S)
    (.prod CryptoVerification.E2E.Costed.keyIndRT (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
  let pairE : Expr (atomicE2EOps ℓ P C K decT encT) (τσH :: Γ) (liftTy (Pt := Pt) spkArgTy) :=
    .pair (wk1E (u := τσH) bmE) (.pair (.fst (.var .zero)) (.pair (wk1E (u := τσH) sidE) (.pair (wk1E (u := τσH) kr1E) (.pair (wk1E (u := τσH) kr2E) (wk1E (u := τσH) acE)))))
  let xArg := unliftVal (Pt := Pt) (t := spkArgTy) (pairE.eval ρ1)
  have hFst : xArg.2.1.2.2.2.1.length = (σHE.eval ρ).1.2.2.2.1.length := by
    dsimp only [xArg, spkArgTy, pairE, ρ1, Expr.eval, env_get_zero_any]; rw [unliftVal_prod_snd, unliftVal_prod_fst, unliftVal_drvInsts_length]
  have hBodyLen : ((finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b₀ qStart).eval (.cons xArg .nil)).1.2.2.2.2.1.length ≤ nInst + 1 := by
    unfold finishSpkWithPqrClampedBodyE
    rw [eval_pair_fst_any]
    exact finishStartSpkGenE_insts_len_le nInst b₀.q_total (min b₀.q_total S.N_spk_tot) (min b₀.q_total S.N_opk_tot) (min b₀.q_total S.N_send_tot)
      _ _ _ (.cons xArg .nil) le_rfl (by dsimp only [Expr.eval, env_get_zero]; rw [hFst]; exact hOld)
  have hLetEval := liftLet1E_eval_eq pairE (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b₀ qStart) ρ1 xArg (liftVal_unliftVal (t := spkArgTy) _).symm
  rcases hOut : (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b₀ qStart).eval (.cons xArg .nil) with ⟨⟨idx?, d'⟩, pqr?⟩
  rw [hOut] at hBodyLen hLetEval
  unfold finishStartSpkHaltedClampedE; dsimp only [InstsLenLe]
  rw [eval_letE_any, eval_letE_any, hLetEval, eval_caseOpt_any]
  have hff0 : ∀ {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)} {a b c : Ty S₀}
      (x : (Ty.prod (.prod a b) c).denote) (ρ' : Env Δ),
      (Expr.fst (.fst (.var .zero)) : Expr O (.prod (.prod a b) c :: Δ) a).eval (.cons x ρ') = x.1.1 := fun _ _ => rfl
  have hs1 : ∀ {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)} {u a b : Ty S₀}
      (y : u.denote) (x : (Ty.prod a b).denote) (ρ' : Env Δ),
      (Expr.snd (.var (.succ .zero)) : Expr O (u :: .prod a b :: Δ) b).eval (.cons y (.cons x ρ')) = x.2 := fun _ _ _ => rfl
  have hfs0 : ∀ {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)} {a b c : Ty S₀}
      (x : (Ty.prod (.prod a b) c).denote) (ρ' : Env Δ),
      (Expr.snd (.fst (.var .zero)) : Expr O (.prod (.prod a b) c :: Δ) b).eval (.cons x ρ') = x.1.2 := fun _ _ => rfl
  have hfs1 : ∀ {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)} {u a b c : Ty S₀}
      (y : u.denote) (x : (Ty.prod (.prod a b) c).denote) (ρ' : Env Δ),
      (Expr.snd (.fst (.var (.succ .zero))) : Expr O (u :: .prod (.prod a b) c :: Δ) b).eval (.cons y (.cons x ρ')) = x.1.2 := fun _ _ _ => rfl
  have hfs2 : ∀ {S₀ : Sig} {O : Ops S₀} {Δ : List (Ty S₀)} {u v a b c : Ty S₀}
      (z : v.denote) (y : u.denote) (x : (Ty.prod (.prod a b) c).denote) (ρ' : Env Δ),
      (Expr.snd (.fst (.var (.succ (.succ .zero)))) : Expr O (v :: u :: .prod (.prod a b) c :: Δ) b).eval (.cons z (.cons y (.cons x ρ'))) = x.1.2 := fun _ _ _ _ => rfl
  set lv := liftVal (Pt := Pt) (t := .prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ((idx?, d'), pqr?)
  have hlv12 : lv.1.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := rfl
  rw [hff0]
  cases lv.1.1 with
  | none =>
    dsimp only
    rw [eval_pair_snd_any, eval_pair_fst_any, hfs0, hlv12, liftVal_drvInsts_length]
    exact hBodyLen
  | some idx =>
    dsimp only
    rw [eval_caseOpt_any, hs1]
    cases lv.2 with
    | none =>
      dsimp only
      rw [eval_pair_snd_any, eval_pair_fst_any, hfs1, hlv12, liftVal_drvInsts_length]
      exact hBodyLen
    | some pqr =>
      dsimp only
      rw [eval_pair_snd_any, eval_pair_fst_any, hfs2, hlv12, liftVal_drvInsts_length]
      exact hBodyLen

private theorem reSampC_haltedStepLocalSm_sat_eq {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (fI : SampFn I₀)
    (b_on : SignalPqxdh.QueryBudget) (qStart qInst qep w nInst i : ℕ)
    (hnInst : nInst + 1 ≤ 2 ^ (w - 2)) (hgt : ¬ i ≤ 2 ^ (w - 2))
    (s : (Ty.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))).denote)
    (hs : s.1.2.2.2.1.length ≤ nInst + 1) (sq : (SessG ℓ).Domain) :
    (reSampC fI (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b_on qStart qInst qep
        (Γ := [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
          .prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q])
        .v1 (.fst .v0) (.snd .v0))).eval
      (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (min i (2 ^ (w - 2)), sq))) .nil))) =
    (reSampC fI (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b_on qStart qInst qep
        (Γ := [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
          .prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q])
        .v1 (.fst .v0) (.snd .v0))).eval
      (.cons (i, smQenc sq) (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil))) := by
  let ρ1 : Env [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
      .prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (min i (2 ^ (w - 2)), sq))) .nil))
  let ρ2 : Env [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
      .prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (i, smQenc sq) (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil))
  have hi1 : s.1.2.2.2.1.length ≤ min i (2 ^ (w - 2)) := by rw [Nat.min_eq_right (by omega)]; exact hs.trans hnInst
  exact (reSampC_haltedStepLocalSmGenC_eval_of_ge (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp fI b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0) ρ1 (by exact hi1)).trans
    (reSampC_haltedStepLocalSmGenC_eval_of_ge (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp fI b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0) ρ2 (by exact hi1.trans (Nat.min_le_left _ _))).symm

private theorem reSampC_kindHandleHalted_eval_sm {SessH : Type}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt)) (subs : HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep : ℕ) (s : (drvKindHaltedTy subs).denote) (i : ℕ) (sq : (SessG ℓ).Domain) :
    (reSampC f (kindHandleHalted subs b qStart qDR qep)).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) =
      ((reSampC f (subs.haltedStepLocalSmC b qStart qDR qep
          (Γ := [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)), drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q])
          .v1 (.fst .v0) (.snd .v0))).eval
        (.cons (i, smQenc sq) (.cons s (.cons (Sum.inr (i, smQenc sq)) .nil))) >>=
        fun v => pure ((.inr v.1 : (e2eTargetGameCodec S ℓ Pt).R.denote), v.2)) := rfl

private abbrev haltedKindSubs (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b_on : SignalPqxdh.QueryBudget) :
    HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT (KemFailSessionTrack C.F CryptoVerification.E2E.Bytes) :=
  mkKindSubprogramsHaltedClamped (TrackInv := Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.KemBridgeTrackInvLocal C.F K)
    { stepC := fun b' qSt qI qep' {_} σHE idxE sqE => haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepCost := haltedStepLocalSmCost ℓ
      stepSize := haltedStepLocalSmSize
      stepC_cost := fun b' qSt qI qep' {_} σHE idxE sqE => haltedStepLocalSmGenC_cost (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepC_size := fun b' qSt qI qep' {_} σHE idxE sqE => haltedStepLocalSmGenC_size (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepC_queries := fun b' qSt qI qep' {_} σHE idxE sqE w' => haltedStepLocalSmGenC_queries (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE w'
      stepCost_bound := fun b' qSt qI qep' => haltedStepLocalSmCost_le ℓ b' qSt qI qep'
      stepSize_bound := fun b' qSt qDR' qI qep' => haltedStepLocalSmSize_le S ℓ b' qSt qDR' qI qep'
      stepC_eval := fun b' qSt qI qep' {_} hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen hTrInv {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
        haltedStepLocalSmGenC_eval (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE ρ _ i sq
          hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen (fun st hst => ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩) }
    b_on

private theorem mirrorClampedE_insts_len_eq (b₀ : SignalPqxdh.QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT S))
    (krE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _root_.ReductionDsl.keyIndRT) (ρ : Env Γ) :
    ((mirrorClampedE (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b₀ σE kqE krE).eval ρ).2.2.2.1.length = (σE.eval ρ).2.2.2.1.length := by
  unfold mirrorClampedE
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (.prod (CryptoVerification.E2E.Costed.keyIndQT S) CryptoVerification.E2E.Costed.keyIndRT)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, (kqE.eval ρ, krE.eval ρ))
  rw [liftLet1E_eval_eq _ _ ρ _ (liftVal_unliftVal (t := argTy) _).symm, liftVal_drvInsts_length]
  unfold mirrorClampedBodyE; rw [eval_letE_any]; dsimp only [Expr.eval, env_get_zero]
  rw [bhE2EMirrorE_insts_eq]; dsimp only [Expr.eval, env_get_zero, xArg, argTy]
  rw [unliftVal_prod_fst, unliftVal_drvInsts_length]

private theorem kindRedHalted_pres_len {SessH : Type}
    (subs : HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH) (b_on : SignalPqxdh.QueryBudget) (qStart qInst qep N : ℕ)
    (len : subs.drvTy.denote → ℕ)
    (hInit0 : ∀ s0 ∈ support (subs.initKindC.eval (Env.cons (t := .unit) () .nil)), len s0 ≤ N)
    (hMir : ∀ {Γ} (σE : Expr _ Γ subs.drvTy) kqE krE ρ, len ((subs.mirrorE σE kqE krE).eval ρ) = len (σE.eval ρ))
    (hSpk : ∀ {Γ} bmE (σHE : Expr _ Γ (drvKindHaltedTy subs)) sidE kr1E kr2E acE ρ vOut,
      len (σHE.eval ρ).1 ≤ N → vOut ∈ support ((subs.finishStartSpkHaltedC b_on qStart bmE σHE sidE kr1E kr2E acE).eval ρ) → len vOut.2.1 ≤ N)
    (hSm : ∀ {Γ} (σHE : Expr _ Γ (drvKindHaltedTy subs)) idxE sqE ρ v,
      len (σHE.eval ρ).1 ≤ N → v ∈ support ((subs.haltedStepLocalSmC b_on qStart qInst qep σHE idxE sqE).eval ρ) → len v.2.1 ≤ N) :
    (∀ p ∈ support ((kindRedHalted subs b_on qStart qInst qep).init.eval (Env.cons (t := .unit) () .nil)), len p.2.1 ≤ N) ∧
    (∀ (s : (drvKindHaltedTy subs).denote) t p, len s.1 ≤ N →
      p ∈ support ((kindHandleHalted subs b_on qStart qInst qep).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) → len p.2.1 ≤ N) := by
  refine ⟨fun p hp => ?_, fun s t p hs hp => ?_⟩
  · dsimp only [kindRedHalted, Comp.eval, Expr.eval, Expr.v0, env_get_zero_any] at hp
    rw [mem_support_bind_iff] at hp; obtain ⟨s0, hs0, hp⟩ := hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hInit0 s0 hs0
  · rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
    · rw [kindHandleHalted_eval_ki subs] at hp; dsimp only at hp; split_ifs at hp
      · rw [mem_support_bind_iff] at hp; obtain ⟨_, _, hp⟩ := hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
        dsimp only [Expr.eval, Expr.v3, env_get_zero_any, env_get_succ_any]; rw [hMir]; exact hs
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hs
    · rw [kindHandleHalted_eval_ctl subs] at hp; dsimp only at hp; rw [mem_support_bind_iff] at hp
      obtain ⟨rSt, hrSt, hp⟩ := hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      unfold kindStartStepHaltedC at hrSt; dsimp only at hrSt; rw [eval_bind_ret_any] at hrSt
      refine of_mem_support_caseOpt_eval hrSt (fun hrSt => by dsimp only [Comp.eval] at hrSt; rw [support_pure, Set.mem_singleton_iff] at hrSt; subst hrSt; exact hs)
        (fun _ hrSt => by
          dsimp only [Comp.eval] at hrSt; rw [mem_support_bind_iff] at hrSt; obtain ⟨_, _, hrSt⟩ := hrSt; split_ifs at hrSt
          · rw [mem_support_bind_iff] at hrSt; obtain ⟨_, _, hrSt⟩ := hrSt
            rw [mem_support_bind_iff] at hrSt; obtain ⟨_, _, hrSt⟩ := hrSt
            refine hSpk _ _ _ _ _ _ _ _ ?_ hrSt; exact hs
          · rw [support_pure, Set.mem_singleton_iff] at hrSt; subst hrSt; exact hs)
    · rw [kindHandleHalted_eval_sm subs] at hp; dsimp only at hp; rw [mem_support_bind_iff] at hp
      obtain ⟨_, hrSm, hp⟩ := hp; rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact hSm _ _ _ _ _ (by dsimp only [Expr.eval, Expr.v1, env_get_zero_any, env_get_succ_any]; exact hs) hrSm

private theorem redsHalted_reSampR_kindRed_withCodecSat_eval [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst w : ℕ) (hw0 : 0 < w)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let f := atomicSampFn ℓ Pt w hw0
    (withCodecSat w (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) f Re.kindRed)).eval Adv () =
      (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) f Re.kindRed).eval Adv () := by
  intro Re f
  let fI : SampFn (e2eKeyIndTargetIface S ℓ Pt) := f
  let b_on : SignalPqxdh.QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support ((e2eKeyIndTargetIface S ℓ Pt).fwdU n) :=
    fun n u => mem_support_query (spec := unifSpec + SignalPqxdh.keyIndSpec S) (.inl n) u
  have hfSupp : ∀ s x, support (fI s x) ⊆ support ((e2eKeyIndTargetIface S ℓ Pt).smp.samp s x) :=
    fun s x _ hv => by rwa [OracleComp.support_eq_of_evalDistEq (atomicSampFn_deq ℓ Pt w hw0 s x)] at hv
  let subsK := haltedKindSubs S ℓ Pt P C K decT encT b_on
  obtain ⟨hInit, hPres⟩ := kindRedHalted_pres_len subsK b_on qStart qInst qep (nInst + 1)
    (fun (d : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) => d.2.2.2.1.length)
    (fun s0 hs0 => by
      let s0' : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote := s0
      have hs0' : s0' ∈ support ((initKindC (S := S) (ℓ := ℓ) (Pt := Pt)).eval (Env.cons (t := .unit) () .nil)) := hs0
      dsimp only [initKindC, Comp.eval, Expr.eval] at hs0'; rw [mem_support_bind_iff] at hs0'; obtain ⟨_, _, hs0'⟩ := hs0'
      rw [support_pure, Set.mem_singleton_iff] at hs0'; change s0'.2.2.2.1.length ≤ nInst + 1; rw [hs0']; exact Nat.zero_le _)
    (fun σE kqE krE ρ => mirrorClampedE_insts_len_eq b_on σE kqE krE ρ)
    (fun bmE σHE sidE kr1E kr2E acE ρ _ hOld hv => finishStartSpkHaltedClampedC_insts_len_le b_on qStart bmE σHE sidE kr1E kr2E acE ρ hOld hv)
    (fun σHE idxE sqE ρ _ hOld hv => haltedStepLocalSmGenC_insts_len_le (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b_on qStart qInst qep σHE idxE sqE ρ (Nat.le_succ _) hOld hv)
  refine withCodecSat_eval_eq_of_inv w (reSampR fI Re.kindRed) (InstsLenLe nInst) ()
    (fun p hp => hInit p (support_reSampC_subset fI hcSupp hfSupp Re.kindRed.init (.cons () .nil) hp))
    (fun s t hs => ?_)
    (fun s t p hs hp => hPres s t p hs (support_reSampC_subset fI hcSupp hfSupp Re.kindRed.handle (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) hp)) Adv
  rcases t with (_ | _) | ⟨i, sq⟩
  · rfl
  · rfl
  · by_cases hi : i ≤ 2 ^ (w - 2)
    · rw [e2eTargetGameCodecSat_qenc_inr_eq_of_le S ℓ Pt w hi sq]
    · rw [e2eTargetGameCodecSat_qenc_inr]
      let sK : (drvKindHaltedTy subsK).denote := s
      change (reSampC fI (kindHandleHalted subsK b_on qStart qInst qep)).eval (.cons sK (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (min i (2 ^ (w - 2)), sq))) .nil)) =
        (reSampC fI (kindHandleHalted subsK b_on qStart qInst qep)).eval (.cons sK (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil))
      rw [reSampC_kindHandleHalted_eval_sm, reSampC_kindHandleHalted_eval_sm]
      exact congrArg (fun z => z >>= fun v => pure ((.inr v.1 : (e2eTargetGameCodec S ℓ Pt).R.denote), v.2))
        (reSampC_haltedStepLocalSm_sat_eq (e2eKeyIndTargetIface S ℓ Pt) rfl fI b_on qStart qInst qep w nInst i hwInst hi s hs sq)

end InstsHelpers

theorem nInst_succ_le_two_pow_of_ramWidthOK {S : SignalPqxdh.Setup} {ℓ qep : ℕ}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {w n : ℕ} (hw : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n) :
    min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) := by
  have hw64 : 64 ≤ w := hw.1
  let T := 2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)
  have hlt : (T + n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp (Nat.lt_of_succ_le hW)
  have hpow : 2 ^ w = 2 ^ (w - 2) * 4 := by conv_lhs => rw [show w = (w - 2) + 2 by omega, Nat.pow_add]
  have hqStart_le : qStart + 1 ≤ modelRAMTime S ℓ qep b qStart qs n := by
    dsimp only [modelRAMTime, ramTime, _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    have h2 : qStart + 1 ≤ (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (n + 1) :=
      (show qStart + 1 ≤ (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 1 by omega).trans (Nat.mul_le_mul_left _ (by omega))
    omega
  have hmul4 : (qStart + 1) * 4 ≤ (T + n + 1) * (w + 1) := Nat.mul_le_mul (by dsimp only [T]; omega) (by omega)
  have hmin : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤ qStart := Nat.min_le_left _ _
  omega

end SyntacticInvariance

/-! ## §3. Lifted `atomicPureOps` Reductions (`haltedPureKindRedSat`, `haltedPurePrefixRed2Sat`) & Caps -/

section LiftedPureReds

@[expose] def haltedPureKindRedSat {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hw))
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool :=
  withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hw)
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).kindRed)

@[expose] def haltedPurePrefixRed2Sat {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)))

private theorem bhE2ECostBudget_le_sq_min (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    bhE2ECostBudget S b qStart qDR qInst qep ℓ ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ *
        bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]; exact Nat.le_mul_self _
  · rw [Nat.min_eq_right hle]
    let Q := b.q_total + qStart + qDR + 1
    let B := bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ
    let R := qInst + Nat.log 2 qep + _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1
    have hB_ge_R : 2 ^ 11 * Q * R ≤ B := by
      dsimp only [B, bhE2ECostBudgetSplit, Q, R]
      exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)
    have hR_ge : 25001 ≤ R := by
      dsimp only [R]; rw [show _root_.CryptoGames.LibsignalSession.maxForwardJumps = 25000 from rfl]
      clear hle hB_ge_R B; omega
    have hB_ge_Q : 76800 * Q ≤ B :=
      ((Nat.mul_le_mul_right Q (by decide : 76800 ≤ 51202048)).trans_eq
        (show 51202048 * Q = 2 ^ 11 * Q * 25001 by ring)).trans
        ((Nat.mul_le_mul_left (2 ^ 11 * Q) hR_ge).trans hB_ge_R)
    have hInner : b.q_total + min b.q_total S.N_opk_tot + min qStart (min b.q_total S.N_send_tot) +
        qInst + Nat.log 2 qep +
        10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot + min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
        _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 ≤ 43 * Q + R := by
      have hm1 : min b.q_total S.N_opk_tot ≤ b.q_total := Nat.min_le_left _ _
      have hm2 : min qStart (min b.q_total S.N_send_tot) ≤ qStart := Nat.min_le_left _ _
      have hm3 : min b.q_total S.N_id ≤ b.q_total := Nat.min_le_left _ _
      have hm4 : min b.q_total S.N_spk_tot ≤ b.q_total := Nat.min_le_left _ _
      have hm5 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
      have hm6 : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
      have hQ1 : b.q_total ≤ Q := by dsimp only [Q]; omega
      have hQ2 : qStart ≤ Q := by dsimp only [Q]; omega
      clear hle hB_ge_R hR_ge hB_ge_Q B
      generalize min b.q_total S.N_opk_tot = a1 at hm1 ⊢
      generalize min qStart (min b.q_total S.N_send_tot) = a2 at hm2 ⊢
      generalize min b.q_total S.N_id = a3 at hm3 ⊢
      generalize min b.q_total S.N_spk_tot = a4 at hm4 ⊢
      generalize min b.q_total S.N_send_tot = a5 at hm5 ⊢
      generalize min b.q_total S.N_recv_tot = a6 at hm6 ⊢
      dsimp only [R]; omega
    have hT1 : 2 ^ 10 * Q * (43 * Q + R) ≤ 44032 * Q * Q + B :=
      (show 2 ^ 10 * Q * (43 * Q + R) = 44032 * Q * Q + 2 ^ 10 * Q * R by ring).trans_le
        (Nat.add_le_add_left ((Nat.mul_le_mul_right R (Nat.mul_le_mul_right Q (by decide))).trans hB_ge_R) _)
    have hT2 : 2 ^ 13 * min qStart (min b.q_total S.N_send_tot) *
        (min b.q_total S.N_id + min b.q_total S.N_spk_tot + min b.q_total S.N_recv_tot + 1) ≤ 32768 * Q * Q :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13)
          ((Nat.min_le_left _ _).trans (by dsimp only [Q]; omega) : _ ≤ Q))
        (by
          have h1 : min b.q_total S.N_id ≤ Q := (Nat.min_le_left _ _).trans (by dsimp only [Q]; omega)
          have h2 : min b.q_total S.N_spk_tot ≤ Q := (Nat.min_le_left _ _).trans (by dsimp only [Q]; omega)
          have h3 : min b.q_total S.N_recv_tot ≤ Q := (Nat.min_le_left _ _).trans (by dsimp only [Q]; omega)
          have h4 : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
          clear hle hB_ge_R hR_ge hB_ge_Q hInner hT1 B R
          generalize min b.q_total S.N_id = a1 at h1 ⊢
          generalize min b.q_total S.N_spk_tot = a2 at h2 ⊢
          generalize min b.q_total S.N_recv_tot = a3 at h3 ⊢
          omega : _ ≤ 4 * Q)).trans_eq
        (show 2 ^ 13 * Q * (4 * Q) = 32768 * Q * Q by ring)
    have hUnif : bhE2ECostBudget S b qStart qDR qInst qep ℓ ≤ 76800 * Q * Q + B := by
      dsimp only [bhE2ECostBudget]
      exact (Nat.add_le_add ((Nat.mul_le_mul_left (2 ^ 10 * Q) hInner).trans hT1) hT2).trans_eq
        (show 44032 * Q * Q + B + 32768 * Q * Q = 76800 * Q * Q + B by ring)
    have hQ1 : Q + 1 ≤ B := by
      have hQpos : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
      have : Q + 1 ≤ 76800 * Q := by omega
      exact this.trans hB_ge_Q
    exact hUnif.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right Q hB_ge_Q) B).trans
      ((show B * Q + B = B * (Q + 1) by ring).trans_le (Nat.mul_le_mul_left B hQ1)))

theorem haltedPureKindRedSat_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst) := by
  intro qDR qInst; rw [haltedPureKindRedSat, redOps_withCodecSat_iff]
  exact pureKindRedOf_opSize_le_cap S ℓ Pt MP w (hwPos hw) _
    (size_le_compOpSizeCap_of_ramWidthOK_sq (q := b.q_total + qStart + qDR) hw.2 hW
      (show modelRAMTime S ℓ qep b qStart qs n ≤ _ by omega)
      (bhE2ECostBudget_le_sq_min S b qStart qDR qInst qep ℓ)
      (redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs).1.1.2.1)

theorem haltedPureKindRedSat_queriesIn_active {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    RedQueriesIn e2eActiveTag (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst) := by
  rw [haltedPureKindRedSat, redQueriesIn_withCodecSat_iff]
  exact pureKindRedOf_queriesIn_active S ℓ Pt MP w (hwPos hw) _
    (redsHalted_kindRed_nonHmac S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst)

theorem simulateQ_haltedPureKindRedSat_eval {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ)
    (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst
    simulateQ (MP.sim (SignalPqxdh.keyIndSpec S)) ((haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).eval Adv ()) =
      (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw)) Re.kindRed).eval Adv () := by
  intro Re
  have hEq : pureKindRedOf S ℓ Pt MP w (hwPos hw) Re.kindRed =
      liftPureRed MP (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw)) Re.kindRed) := rfl
  rw [haltedPureKindRedSat, hEq, ← liftPureRed_withCodecSat]
  let R₀ := withCodecSat w (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw)) Re.kindRed)
  have hSim : simulateQ (MP.sim (SignalPqxdh.keyIndSpec S)) ((liftPureRed MP R₀).eval Adv ()) = R₀.eval Adv () :=
    (congrArg (simulateQ (MP.sim _)) (pureifyRed_eval _ (redOps_isPure_liftRestRed MP R₀) Adv ())).trans
      ((congrArg (simulateQ (MP.sim _)) (inlRed_eval (Rt := e2eRest ℓ Pt _) (liftRed _ (modelE ℓ Pt _) (modelRawTbl ℓ Pt _ MP) (noStbl _) R₀) Adv ())).trans
        (simulateQ_liftRed_eval (sim_ansOK_raw _ MP _) R₀ Adv ()))
  exact hSim.trans (redsHalted_reSampR_kindRed_withCodecSat_eval S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst w (hwPos hw) hwInst Adv)

theorem haltedPurePrefixRed2Sat_totalCost_le {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (_hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).totalCost qTot ≤ 122 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  intro qDR qInst qTot; rw [haltedPurePrefixRed2Sat]
  exact (liftPureRed2_totalCost_le122 MP _ _).trans (Nat.mul_le_mul_left 122
    ((totalCost_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) _ _).trans_le
      (redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs k)))

theorem haltedPurePrefixRed2Sat_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hw) b qStart qDR qInst k) := by
  intro qDR qInst; rw [haltedPurePrefixRed2Sat]
  have hcap : (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hw))
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))).size ≤ compOpSizeCap := by
    rw [withCodec2Sat_size, size_reSampR2]
    exact size_le_compOpSizeCap_of_ramWidthOK_sq (q := b.q_total + qStart + qDR) hw.2 hW
      (show modelRAMTime S ℓ qep b qStart qs n ≤ _ by omega)
      (bhE2ECostBudget_le_sq_min S b qStart qDR qInst qep ℓ)
      ((redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs).1.2 k hk).2.1
  exact red2Ops_liftPureRed2_opSize_le MP _ hcap

theorem haltedPurePrefixRed2Sat_queriesIn_active {Pt : Type} [BitCodec Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) :
    RedQueriesIn2 e2eActiveTag (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k) := by
  rw [haltedPurePrefixRed2Sat]
  exact redQueriesIn2_liftPureRed2 MP _ (redsHalted_reSampR2_prefixRed_nonHmac S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k (e2eSessionReSampFn ℓ Pt w hw0))

end LiftedPureReds

end Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
