/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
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
# Guarded 2-Stage Prefix Reduction Definitions & Cost/Size Bounds (`HaltedPrefixGuardedDefs`, #67)

Untrusted, proofs only (`Computational/Proofs/`). §1 (`Bundle32OkProp`, `bundle32OkPureE`,
`qEncBundle32OkPureE`) and §2a (`guardPurePrefixRed2`, `haltedPurePrefixRed2Guarded` and syntactic
size/node/cost bounds), split verbatim from `HaltedPrefixGuardedSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Env Expr Iface Ops TwoStageCostedReduction Ty
  atomicPureOps atomicSig bits bundleT bundleV keyIndQenc prefixCtxT)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhE2ECostBudgetByKindN bhKindCounts
  e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (exprCostAtL
  haltedPurePrefixRed2Cd_perKind_cost_le haltedPurePrefixRed2Cd_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (haltedPurePrefixRed2Sat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_opSize_le_cap haltedPurePrefixRed2Sat_queriesIn_active
  haltedPurePrefixRed2Sat_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixQueryShp
  sat_prefixQueryShp_of_qIn uniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

/-! ## §1. Pure 32-Byte Bundle-Key Length Guard (`Bundle32OkProp`, `qEncBundle32OkPureE`) -/

/-- Exact shallow predicate characterizing when a `BhG S ℓ` query `t` passes the 32-byte bundle
public-key length check on `.initiateOPK` / `.initiateNoOPK` (and `True` on all other branches). -/
@[expose] def Bundle32OkProp {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) : Prop :=
  match t with
  | .inl (.inl (.initiateOPK _ _ b)) =>
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32
  | .inl (.inl (.initiateNoOPK _ _ b)) =>
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32
  | _ => True

instance instDecidableBundle32OkProp {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    Decidable (Bundle32OkProp t) := by
  unfold Bundle32OkProp
  rcases t with (kq | _) | _
  · cases kq with
    | initiateOPK _ _ b =>
        rcases hb : b.opkB? with _ | o
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32)
            (by simp [hb, Option.mem_def])
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ o.2.length = 32)
            (by simp [hb, Option.mem_def])
    | initiateNoOPK _ _ b =>
        rcases hb : b.opkB? with _ | o
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32)
            (by simp [hb, Option.mem_def])
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ o.2.length = 32)
            (by simp [hb, Option.mem_def])
    | _ => exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial

abbrev pbytesLen32PureOp {ℓ : ℕ} {Pt : Type} : (atomicPureOps ℓ Pt).Op :=
  AtomicPureOp.pbytesLen 32

/-- Pure `atomicPureOps` expression checking `ikB.length = 32 ∧ spkB.length = 32 ∧
(∀ o ∈ opkB?, o.2.length = 32)` on `bE : Expr (atomicPureOps ℓ Pt) Γ bundleT`. -/
@[expose] def bundle32OkPureE (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) :
    Expr (atomicPureOps ℓ Pt) Γ .bool :=
  .letE bE
    (.and
      (.and
        (.eqN (.op pbytesLen32PureOp (.fst (.var .zero))) (.nat 32))
        (.eqN (.op pbytesLen32PureOp (.fst (.snd (.snd (.var .zero))))) (.nat 32)))
      (.caseOpt (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
        (.bool true)
        (.eqN (.op pbytesLen32PureOp (.snd (.var .zero))) (.nat 32))))

/-- Pure `atomicPureOps` guard expression over `[σ, (e2eTargetGameCodec S ℓ Pt).Q]` (which has the
exact same context type as `[σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]`). -/
@[expose] def qEncBundle32OkPureE (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero)
        (.bool true)
        (.caseSum (.var .zero)
          (.bool true)
          (.caseSum (.var .zero)
            (.bool true)
            (.caseSum (.var .zero)
              (.bool true)
              (.caseSum (.var .zero)
                (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero))))
                (.caseSum (.var .zero)
                  (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero))))
                  (.bool true)))))))
      (.bool true))
    (.bool true)

set_option linter.unusedSimpArgs false in
theorem bundle32OkPureE_eval (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (b : PreKeyBundleInput) (hb : bE.eval ρ = _root_.ReductionDsl.bundleV b) :
    (bundle32OkPureE ℓ Pt bE).eval ρ =
      decide (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32) := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, _ | ⟨oid, opkB⟩, pqspkId, pqspkB, pqspkSig⟩
  · unfold bundle32OkPureE pbytesLen32PureOp
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, Env.get, atomicPureOps, AtomicPureOp.eval, hb, _root_.ReductionDsl.bundleV,
      Option.mem_def, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq, false_implies,
      forall_const, and_true, and_assoc]
  · unfold bundle32OkPureE pbytesLen32PureOp
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, Env.get, atomicPureOps, AtomicPureOp.eval, hb, _root_.ReductionDsl.bundleV,
      Option.mem_def, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, forall_eq',
      and_assoc]

theorem qEncBundle32OkPureE_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp t) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)]
    cases kq with
    | initPrin u => rfl
    | corruptIK u => rfl
    | genSPK u j => rfl
    | genOPK u j o => rfl
    | initiateOPK u i b =>
        change (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero)))).eval _ = _
        rw [bundle32OkPureE_eval ℓ Pt (.snd (.snd (.var .zero))) _ b rfl]
        simp only [Bundle32OkProp, decide_eq_decide]
    | initiateNoOPK u i b =>
        change (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero)))).eval _ = _
        rw [bundle32OkPureE_eval ℓ Pt (.snd (.snd (.var .zero))) _ b rfl]
        simp only [Bundle32OkProp, decide_eq_decide]
    | acceptOPK _ _ _ _ => rfl
    | acceptNoOPK _ _ _ _ => rfl
    | testSession _ => rfl
    | roQuery _ => rfl
    | revealDhSecrets => rfl
    | revealSessionKey _ => rfl
    | registerKey _ => rfl
    | revealSpkSk _ _ => rfl
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]; rfl
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]; rfl

theorem qEncBundle32OkPureE_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).cost ≤ 90 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, Expr.cost, atomicPureOps,
    AtomicPureOp.cost]
  decide

theorem qEncBundle32OkPureE_size_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).size ≤ 180 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, Expr.size, atomicPureOps,
    AtomicPureOp.opSize, bits]
  decide

theorem qEncBundle32OkPureE_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    exprNodes (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 110 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprNodes]
  decide

theorem qEncBundle32OkPureE_exprOps_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    ExprOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)) := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, ExprOps, atomicPureOps,
    AtomicPureOp.opSize, compOpSizeCap]
  decide

theorem qEncBundle32OkPureE_roQuery_costAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      20 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]
  have hEq : exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) = 17 :=
    rfl
  omega

theorem qEncBundle32OkPureE_exprExtra_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprExtra (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ρ ≤ 39 := by
  have hop : ∀ xs : List UInt8,
      (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))).opX
        pbytesLen32PureOp xs = 13 := fun _ => rfl
  match ρ with
  | .cons s (.cons q .nil) =>
    rcases q with (kq | _) | _
    · rcases kq with _ | (_ | (_ | (_ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | _)))))
      · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
      · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
      · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
      · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
      · rcases bnd with ⟨_, _, _, _, _ | o, _, _, _⟩ <;>
          simp only [qEncBundle32OkPureE, bundle32OkPureE, exprExtra, Expr.eval, Env.get,
            Sum.elim, Option.elim, hop] <;> omega
      · rcases bnd with ⟨_, _, _, _, _ | o, _, _, _⟩ <;>
          simp only [qEncBundle32OkPureE, bundle32OkPureE, exprExtra, Expr.eval, Env.get,
            Sum.elim, Option.elim, hop] <;> omega
      · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
    · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega
    · simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega

theorem qEncBundle32OkPureE_roQuery_exprExtra_eq_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprExtra (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      0 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]
  rfl

private theorem bundle_pbytes32_fitsW_of_sat {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO) (h16 : 16 * w * (nIO + 3) < 2 ^ w)
    (xs : SignalPqxdh.Bytes)
    (hsat : Sat (aEnc ℓ Pt) (Ty.base (S := atomicSig ℓ Pt) (AtomicSort.pbytes 32))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO (Ty.base (S := atomicSig ℓ Pt) (AtomicSort.pbytes 32))) xs) :
    Fits w 32 ∧ Fits w xs.length ∧
      Fits w (opFitsK * w * ((xs.length + 31) / 32 + 1 + (bits xs.length / 256 + 1) + 1)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hbits : (aEnc ℓ Pt (AtomicSort.pbytes 32) xs).length = 9 * xs.length + 1 :=
    Computational.Proofs.WordRAM.Native.PqLay.pb_encode_length 32 xs
  have hlen : xs.length ≤ nIO := by
    have h2 := hsat.2
    dsimp only [uniformShp] at h2
    omega
  have hlog : bits xs.length ≤ xs.length + 1 := by
    unfold bits
    exact Nat.add_le_add_right (Nat.log_le_self 2 xs.length) 1
  have hdiv : (xs.length + 31) / 32 + 1 + (bits xs.length / 256 + 1) + 1 ≤ nIO + 3 := by omega
  have hmul : opFitsK * w * ((xs.length + 31) / 32 + 1 + (bits xs.length / 256 + 1) + 1) ≤
      16 * w * (nIO + 3) := by
    dsimp only [opFitsK]
    exact Nat.mul_le_mul_left (16 * w) hdiv
  refine ⟨lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow, ?_, lt_of_le_of_lt hmul h16⟩
  have h1 : xs.length < 16 * w * (nIO + 3) := by nlinarith
  exact lt_of_lt_of_le h1 (le_of_lt h16)

theorem qEncBundle32OkPureE_exprFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (hS : SetupFits32 S) (ℓ w nIO : ℕ) (hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO)
    (h16 : 16 * w * (nIO + 3) < 2 ^ w)
    {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (t : (BhG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ nIO) :
    exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h32 : Fits w 32 := lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow
  have hSatQ := sat_prefixQueryShp_of_qIn (Pt := Pt) hS hw64 hIO512 t ht
  have hBundleFits : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
      (bnd : PreKeyBundleInput),
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) bE ρ →
      bE.eval ρ = _root_.ReductionDsl.bundleV bnd →
      Sat (aEnc ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt))
        (uniformShp (2 ^ (w - 2)) 0 nIO nIO (bundleT (ℓ := ℓ) (Pt := Pt)))
        (_root_.ReductionDsl.bundleV bnd) →
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (bundle32OkPureE ℓ Pt bE) ρ := by
    intro Γ bE ρ bnd hbFits hbEval hbSat
    rcases bnd with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    have hfIk := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 ikB hbSat.1
    have hfSpk := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 spkB hbSat.2.2.1
    dsimp only [bundle32OkPureE, pbytesLen32PureOp, exprFitsW, ValFitsW, Expr.eval, Env.get, sEnc,
      atomicSig, AtomicSort.blocks, AtomicSort.io, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io]
    rw [hbEval]
    dsimp only [_root_.ReductionDsl.bundleV]
    refine ⟨hbFits, ⟨⟨⟨trivial, hfIk.2.1, hfIk.2.2⟩, h32⟩,
      ⟨⟨trivial, hfSpk.2.1, hfSpk.2.2⟩, h32⟩⟩, trivial, ?_⟩
    rcases opkB? with _ | ⟨oid, opkB⟩
    · trivial
    · have hfOpk := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 opkB hbSat.2.2.2.2.1.2
      exact ⟨⟨trivial, hfOpk.2.1, hfOpk.2.2⟩, h32⟩
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)) =
        (e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    change Sat (aEnc ℓ Pt) (e2eTargetGameCodec S ℓ Pt).Q (prefixQueryShp S ℓ w nIO Pt)
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq))) at hSatQ
    rw [hqEq] at hSatQ ⊢
    cases kq with
    | initiateOPK u i bnd =>
        dsimp only [prefixQueryShp, e2eTargetGameCodec, keyIndQenc, uniformShp, Sat] at hSatQ
        dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hBundleFits (.snd (.snd (.var .zero))) _ bnd trivial rfl hSatQ.2.2⟩
    | initiateNoOPK u i bnd =>
        dsimp only [prefixQueryShp, e2eTargetGameCodec, keyIndQenc, uniformShp, Sat] at hSatQ
        dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hBundleFits (.snd (.snd (.var .zero))) _ bnd trivial rfl hSatQ.2.2⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | acceptOPK _ _ _ _
    | acceptNoOPK _ _ _ _ | testSession _ | roQuery _ | revealDhSecrets | revealSessionKey _
    | registerKey _ | revealSpkSk _ _ =>
        dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]
        trivial
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]
    dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, exprFitsW, Expr.eval]
    trivial
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]
    dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, exprFitsW, Expr.eval]
    trivial

/-! ## §2a. Guarded 2-Stage Reduction (`guardPurePrefixRed2`, `haltedPurePrefixRed2Guarded`) -/

/-- Wraps any 2-stage `atomicPureOps` prefix reduction `Rp` with `qEncBundle32OkPureE` on
`handlePre` and `handlePost`, returning `.noneResp` and unchanged state `.var .zero` on malformed
non-32-byte bundle public keys. -/
@[expose] def guardPurePrefixRed2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool where
  σ := Rp.σ
  π := Rp.π
  init := Rp.init
  handlePre := .ite (qEncBundle32OkPureE S ℓ Pt) Rp.handlePre
    (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
  chDone := Rp.chDone
  resume := Rp.resume
  handlePost := .ite (qEncBundle32OkPureE S ℓ Pt) Rp.handlePost
    (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  finish := Rp.finish

/-- Concrete guarded 2-stage `atomicPureOps` reduction for `redsHalted.prefixRed k`. -/
@[expose] def haltedPurePrefixRed2Guarded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  guardPurePrefixRed2 S ℓ w (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem guardPurePrefixRed2_handlePre_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost ≤ Rp.handlePre.cost + 110 := by
  have hc := qEncBundle32OkPureE_cost_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).cost + max Rp.handlePre.cost 8 + 1 ≤
    Rp.handlePre.cost + 110
  omega

theorem guardPurePrefixRed2_handlePost_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤ Rp.handlePost.cost + 110 := by
  have hc := qEncBundle32OkPureE_cost_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).cost + max Rp.handlePost.cost 7 + 1 ≤
    Rp.handlePost.cost + 110
  omega

theorem guardPurePrefixRed2_size_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).size ≤ Rp.size + 400 := by
  have hs := qEncBundle32OkPureE_size_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change Rp.init.size +
      ((qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).size + Rp.handlePre.size + 8 + 1) +
      Rp.chDone.size + Rp.resume.size +
      ((qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).size + Rp.handlePost.size + 7 + 1) +
      Rp.finish.size ≤
    Rp.init.size + Rp.handlePre.size + Rp.chDone.size + Rp.resume.size +
      Rp.handlePost.size + Rp.finish.size + 400
  omega

theorem guardPurePrefixRed2_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
      compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤
    compNodes Rp.init + compNodes Rp.handlePre + compNodes Rp.chDone +
      compNodes Rp.resume + compNodes Rp.handlePost + compNodes Rp.finish + 250 := by
  intro Rp'
  dsimp only [Rp', guardPurePrefixRed2, compNodes, exprNodes, qEncBundle32OkPureE, bundle32OkPureE]
  omega

private theorem guardPurePrefixRed2_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h0 : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp) :
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (guardPurePrefixRed2 S ℓ w Rp) := by
  have hg := qEncBundle32OkPureE_exprOps_cap (Pt := Pt) S ℓ (σ := Rp.σ)
  dsimp only [Red2Ops, guardPurePrefixRed2, CompOps, ExprOps]
  exact ⟨h0.1, ⟨hg, h0.2.1, by decide⟩, h0.2.2.1, h0.2.2.2.1, ⟨hg, h0.2.2.2.2.1, by decide⟩,
    h0.2.2.2.2.2⟩

theorem haltedPurePrefixRed2Guarded_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hw : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hw) b qStart qDR qInst k) :=
  guardPurePrefixRed2_opSize_le_cap S ℓ w _
    (haltedPurePrefixRed2Sat_opSize_le_cap S ℓ MP qep w n hw b qStart qs hk hW)

private theorem guardPurePrefixRed2_queriesIn {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {P_tag : I.Tag → Prop}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h0 : RedQueriesIn2 P_tag Rp) :
    RedQueriesIn2 P_tag (guardPurePrefixRed2 S ℓ w Rp) := by
  dsimp only [RedQueriesIn2, guardPurePrefixRed2, QueriesIn]
  exact ⟨h0.init, ⟨h0.handlePre, trivial⟩, h0.chDone, h0.resume, ⟨h0.handlePost, trivial⟩,
    h0.finish⟩

theorem haltedPurePrefixRed2Guarded_queriesIn_active {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    RedQueriesIn2 e2eActiveTag
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :=
  guardPurePrefixRed2_queriesIn S ℓ w _
    (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem haltedPurePrefixRed2Guarded_size_and_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    Rp'.size ≤ 108001000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108001000 := by
  intro qDR qInst Rp'
  have hRpCd := haltedPurePrefixRed2Sat_eq_cd S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hSzNodes := haltedPurePrefixRed2Cd_size_and_nodes_le S ℓ Pt MP qep w nIO hWin b qStart qs hk
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes
  rw [← hRpCd] at hSzNodes
  have hG := guardPurePrefixRed2_size_le S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
  have hN := guardPurePrefixRed2_nodes_le S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
  dsimp only at hN
  dsimp only [Rp', haltedPurePrefixRed2Guarded]
  exact ⟨hG.trans (by linarith [hSzNodes.1]), hN.trans (by linarith [hSzNodes.2])⟩

theorem bhE2ECostBudgetSplit_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
  dsimp only [bhE2ECostBudgetSplit]
  have hmfj : maxForwardJumps = 25000 := rfl
  rw [hmfj]
  let M_on := min b.q_on b.q_total
  have h1 : 25000 ≤ M_on + min M_on S.N_opk_tot + min qStart (min M_on S.N_send_tot) +
      qInst + Nat.log 2 qep +
      10 * (min M_on S.N_id + min M_on S.N_spk_tot +
        min M_on S.N_send_tot + min M_on S.N_recv_tot) + 25000 + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; omega
  have hpow : 1024 ≤ 2 ^ 11 := by decide
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (b.q_total + qStart + qDR + 1) hpow) h1
  have hmul' : 25600000 * (b.q_total + qStart + qDR + 1) ≤
      2 ^ 11 * (b.q_total + qStart + qDR + 1) *
        (M_on + min M_on S.N_opk_tot + min qStart (min M_on S.N_send_tot) +
          qInst + Nat.log 2 qep +
          10 * (min M_on S.N_id + min M_on S.N_spk_tot +
            min M_on S.N_send_tot + min M_on S.N_recv_tot) + 25000 + ℓ + 1) := by
    calc 25600000 * (b.q_total + qStart + qDR + 1)
        = (1024 * (b.q_total + qStart + qDR + 1)) * 25000 := by ring
      _ ≤ _ := hmul
  exact hmul'.trans (Nat.le_add_right _ _)

theorem bhE2ECostBudget_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  rw [Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.bhE2ECostBudget_eq_factors]
  have h1 : 25000 ≤ Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
      S b qStart qInst qep ℓ := by
    unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
      maxForwardJumps
    omega
  have hpow : 1024 ≤ 2 ^ 10 := by decide
  have hmul : (1024 * (b.q_total + qStart + qDR + 1)) * 25000 ≤
      (2 ^ 10 * (b.q_total + qStart + qDR + 1)) *
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          S b qStart qInst qep ℓ :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow) h1
  have hmul' : 25600000 * (b.q_total + qStart + qDR + 1) ≤
      (2 ^ 10 * (b.q_total + qStart + qDR + 1)) *
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          S b qStart qInst qep ℓ := by
    calc 25600000 * (b.q_total + qStart + qDR + 1)
        = (1024 * (b.q_total + qStart + qDR + 1)) * 25000 := by ring
      _ ≤ _ := hmul
  exact hmul'.trans (Nat.le_add_right _ _)

theorem bhE2ECostBudgetMin_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
  Nat.le_min.mpr
    ⟨bhE2ECostBudget_ge_qTot S b qStart qDR qInst qep ℓ,
      bhE2ECostBudgetSplit_ge_qTot S b qStart qDR qInst qep ℓ⟩

theorem bhE2ECostBudgetByKindN_ge_counts (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    let cnt := bhKindCounts b qStart qDR
    25600000 * (cnt 0 + 1) + 40960 * cnt 1 ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro cnt
  dsimp only [bhE2ECostBudgetByKindN, cnt, bhKindCounts, maxForwardJumps]
  set Q_on := min b.q_on b.q_total + qStart + qDR
  set M_ro := min b.q_ro b.q_total
  have hp10 : 1024 ≤ 2 ^ 10 := by decide
  have hp13 : 8192 ≤ 2 ^ 13 := by decide
  have h1 : (1024 * (Q_on + 1)) * 25000 ≤
      (2 ^ 10 * (Q_on + 1)) *
        (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
          min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
          25000 + ℓ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hp10) (by omega)
  have h2 : (8192 * (M_ro + Q_on)) * 5 ≤
      (2 ^ 13 * (M_ro + Q_on)) * ((Nat.log 2 (M_ro + 2 * Q_on + 1) + 1) + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hp13) (by omega)
  have h1' : 25600000 * (Q_on + 1) ≤
      (2 ^ 10 * (Q_on + 1)) *
        (min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
          min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
          10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
          25000 + ℓ + 1) := by
    calc 25600000 * (Q_on + 1) = (1024 * (Q_on + 1)) * 25000 := by ring
      _ ≤ _ := h1
  have h2' : 40960 * (M_ro + Q_on) ≤
      (2 ^ 13 * (M_ro + Q_on)) * ((Nat.log 2 (M_ro + 2 * Q_on + 1) + 1) + 4) := by
    calc 40960 * (M_ro + Q_on) = (8192 * (M_ro + Q_on)) * 5 := by ring
      _ ≤ _ := h2
  have hcnt1 : cnt 1 ≤ M_ro + Q_on := by dsimp only [cnt, bhKindCounts, M_ro, Q_on]; omega
  have h2'' : 40960 * cnt 1 ≤
      (2 ^ 13 * (M_ro + Q_on)) * ((Nat.log 2 (M_ro + 2 * Q_on + 1) + 1) + 4) :=
    (Nat.mul_le_mul_left 40960 hcnt1).trans h2'
  exact (Nat.add_le_add h1' h2'').trans (Nat.le_add_right _ _)

private theorem guardPurePrefixRed2_totalCost_add_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w qTot : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).totalCost qTot ≤ Rp.totalCost qTot + 220 * qTot := by
  have hPre := guardPurePrefixRed2_handlePre_cost_le S ℓ w Rp
  have hPost := guardPurePrefixRed2_handlePost_cost_le S ℓ w Rp
  have hmax : max I.uCost
      (max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
        (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) ≤
      max I.uCost (max Rp.handlePre.cost Rp.handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) + 110 := by
    omega
  have hmul : qTot * max I.uCost
      (max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
        (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) ≤
      qTot * max I.uCost (max Rp.handlePre.cost Rp.handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) + 110 * qTot := by
    calc qTot * _ ≤ qTot * (_ + 110) := Nat.mul_le_mul_left qTot hmax
      _ = _ := by ring
  dsimp only [TwoStageCostedReduction.totalCost]
  change Rp.init.cost +
      qTot * max I.uCost
        (max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
          (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost +
          (e2eTargetGameCodecSat S ℓ Pt w).codecCost) +
      max Rp.chDone.cost Rp.resume.cost + Rp.finish.cost ≤
    Rp.init.cost +
      qTot * max I.uCost
        (max Rp.handlePre.cost Rp.handlePost.cost +
          (e2eTargetGameCodecSat S ℓ Pt w).codecCost) +
      max Rp.chDone.cost Rp.resume.cost + Rp.finish.cost + 220 * qTot
  omega

theorem haltedPurePrefixRed2Guarded_totalCost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).totalCost qTot ≤
      123 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  intro qDR qInst qTot
  have h0 := haltedPurePrefixRed2Sat_totalCost_le S ℓ MP qep w hw0 b qStart qs hk
  dsimp only at h0
  have hDiff := guardPurePrefixRed2_totalCost_add_le S ℓ w qTot
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
  have hBud := bhE2ECostBudgetMin_ge_qTot S b qStart qDR qInst qep ℓ
  dsimp only [haltedPurePrefixRed2Guarded, qDR, qInst, qTot] at h0 hDiff hBud ⊢
  set Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
  omega

private theorem guardPurePrefixRed2_perKind_add_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (cnt : Fin 2 → ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) :
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
    (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
      cnt 0 * max Rp.handlePre.cost Rp.handlePost.cost + cnt 1 * (122 * 1689) +
      110 * cnt 0 + 122 * cnt 1 := by
  intro Rp'
  have hPre := guardPurePrefixRed2_handlePre_cost_le S ℓ w Rp
  have hPost := guardPurePrefixRed2_handlePost_cost_le S ℓ w Rp
  have hm : max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
      (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤
      max Rp.handlePre.cost Rp.handlePost.cost + 110 := by
    omega
  have hmul0 : cnt 0 * max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
      (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤
      cnt 0 * max Rp.handlePre.cost Rp.handlePost.cost + 110 * cnt 0 := by
    calc cnt 0 * _ ≤ cnt 0 * (_ + 110) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  have hmul1 : cnt 1 * (122 * 1690) = cnt 1 * (122 * 1689) + 122 * cnt 1 := by ring
  change (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
      cnt 0 * max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
        (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost +
      cnt 1 * (122 * 1690) ≤ _
  omega

theorem haltedPurePrefixRed2Guarded_perKind_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
      245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst cnt Rp'
  have hcc64 : (e2eTargetGameCodecSat S ℓ Pt w).codecCost ≤ 64 := by
    simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide
  have hRpCd := haltedPurePrefixRed2Sat_eq_cd S ℓ MP qep w hw0 b qStart qDR qInst k
  have hCostL := haltedPurePrefixRed2Cd_perKind_cost_le S ℓ Pt MP qep w hw0 b qStart qs hk
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hcc64
  dsimp only at hCostL
  rw [← hRpCd] at hCostL
  have hAdd := guardPurePrefixRed2_perKind_add_le S ℓ w cnt
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
  dsimp only at hAdd
  have hBud := bhE2ECostBudgetByKindN_ge_counts S b qStart qDR qInst qep ℓ
  dsimp only at hBud
  dsimp only [Rp', haltedPurePrefixRed2Guarded, cnt, qDR, qInst] at hCostL hAdd hBud ⊢
  set Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
  omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
