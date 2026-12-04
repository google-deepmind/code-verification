/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWitnessPremises
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXStartExt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Online `exactX` Assembly & `PrefixTrackAInv` Reachability Bridge (`HaltedPrefixDynXOnline`, #67)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations `std3`, zero
option raises). Top-level Track-A dynamic `exactX` hub for `#67 COMP-SESS-1` uniting:
1. **`PrefixTrackAInv` + `PrefixStateSem` / `prefixReachShp` Semantic Bridge (§1):**
   * `guardedPrefixReachOK_qcs_trackAInv`: upgrades `PrefixCanonicalInv` walker shape
     `GuardedPrefixWalkShp` to `GuardedPrefixReachOK` at `PrefixTrackAInv S ℓ b qStart` under `hW`.
   * `prefix_XF_reach2_trackAInv_le`: `cXF = 2000` `Rp.finish` `exactX` closer under `PrefixReach2Inv`.
   * `prefixTrackA_reach_tables_short`: bridges `PrefixTrackAInv` + `PrefixStateSem` to all mirrored
     and key-indistinguishability table key/bundle/header/GhostState/tracker bounds.
2. **Online `exactX` Assembly on `Rp.handlePre`, `Rp.handlePost`, & Guarded `Rp'` (§2–§3):**
   * Combines `HaltedPrefixDynXKi` (`.ki`), `HaltedPrefixDynXStartExt` (Stage-1/2 `.ctl` & Stage-2
     external `.sm`), and `HaltedPrefixDynXLocalSm` (Stage-1/2 local `.sm`) to prove
     `max xP xO ≤ 22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1)` on
     `Rp := haltedPurePrefixRed2Sat` under `Bundle32OkProp t` and `+ 486 * (nIO + 1)` unconditionally
     on `Rp' := haltedPurePrefixRed2Guarded` (`2 * 35 * 123 + 2 * 22000 + 2000 = 54610 ≤ 65536`).
   * Proves uniform total online bound
     `qTot * max xP xO ≤ 36000 * bhE2ECostBudget S b qStart qDR qInst qep ℓ + 486 * ((qTot + 1) * (nIO + 1))`
     for all `k < qStart` via `redsHalted_familyBounded`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.E2E (bhE2ECostBudgetMin bhE2ECostBudgetByKindN bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind
  modelWireMin)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_familyBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (PrefixTrackAInv
  dynX_liftPureRed2_handlePost dynX_liftPureRed2_handlePre exactX_le_dynX_tight
  liftE_eq_ret_of_qFree prefix_XF_trackAInv_le tightLiftSiteD0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_exprExtra_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach1Inv
  PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem
  prefixReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  prefixSampCode)

/-! ## §1. `PrefixTrackAInv` Reachability Bridge & `Rp.finish` (`cXF = 2000`) Closer -/

section ReachAndFinishBridge

/-- **Drop-in `hFinX` closer for `PrefixTrackAObligations` (`cXF = 2000`)** on `Rp.finish` under
`PrefixReach2Inv ... (PrefixTrackAInv S ℓ b qStart)`. -/
theorem prefix_XF_reach2_trackAInv_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    ∀ m s bOut (y : Bool), m ≤ qTot →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) m s →
      exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  fun _ s bOut y _ hs =>
    (prefix_XF_trackAInv_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hnMin
      b qStart _ _ k s hs.2 bOut y).1

end ReachAndFinishBridge

/-! ## §2. Generic Dispatch Combinators & Guarded `+ 39` Lift -/

section DispatchHelpers

private theorem dynX_bind_ret_zero_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b : Ty S₀} (cm : Comp O I Γ a) (e : Expr O (a :: Γ) b) (ρ : Env Γ)
    (hwk : ∀ x, exprWork W.f e (.cons x ρ) = 0) :
    dynX A W (.bind cm (.ret e)) ρ ≤ dynX A W cm ρ := by
  dsimp only [dynX]
  rw [← Nat.add_zero (dynX A W cm ρ)]
  refine Nat.add_le_add_left (csSup_le' ?_) _
  rintro _ ⟨x, _, rfl⟩
  exact le_of_eq (hwk x)

private theorem dynX_liftC_reSampC_of_comp_eq {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    {C₁ C₂ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ u}
    (hC : C₁ = C₂) (ρ : Env Γ) {B : ℕ}
    (hB : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C₂)) ρ ≤ B) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C₁)) ρ ≤ B := by
  cases hC; exact hB

private theorem dynX_liftC_reSampC_of_env_eq {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (C : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ u)
    {ρ₁ ρ₂ : Env Γ} (hρ : ρ₁ = ρ₂) {B : ℕ}
    (hB : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C)) ρ₂ ≤ B) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C)) ρ₁ ≤ B := by
  cases hρ; exact hB

private theorem dynX_liftC_reSampC_caseSum_var_inl_le {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ u : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.sum t₁ t₂))
    (L : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₁ :: Γ) u)
    (R : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₂ :: Γ) u)
    (ρ : Env Γ) (x : t₁.denote) (hv : ρ.get v = .inl x) {B : ℕ}
    (hL : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) L)) (.cons x ρ) ≤ B) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.caseSum (.var v) L R))) ρ ≤ B := by
  have hif :
      liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.caseSum (.var v) L R)) =
      .caseSum (.var v)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) L))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R)) := rfl
  rw [hif]
  dsimp only [dynX, exprWork, Expr.eval]
  rw [hv]
  simpa only [Sum.elim_inl, Nat.zero_add] using hL

private theorem dynX_liftC_reSampC_caseSum_var_inr_le {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ u : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.sum t₁ t₂))
    (L : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₁ :: Γ) u)
    (R : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (t₂ :: Γ) u)
    (ρ : Env Γ) (y : t₂.denote) (hv : ρ.get v = .inr y) {B : ℕ}
    (hR : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R)) (.cons y ρ) ≤ B) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.caseSum (.var v) L R))) ρ ≤ B := by
  have hif :
      liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.caseSum (.var v) L R)) =
      .caseSum (.var v)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) L))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R)) := rfl
  rw [hif]
  dsimp only [dynX, exprWork, Expr.eval]
  rw [hv]
  simpa only [Sum.elim_inr, Nat.zero_add] using hR

private theorem dynX_liftC_reSampC_bind_ret_zero {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (C : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ a)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b)
    (ρ : Env Γ)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (hwk : ∀ x, exprWork W0.f e (.cons x ρ) = 0) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.bind C (.ret e)))) ρ ≤
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C)) ρ := by
  have hre : reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.bind C (.ret e)) =
      .bind (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C) (.ret e) := rfl
  rw [hre]
  dsimp only [liftC]
  rw [liftE_eq_ret_of_qFree _ _ _ _ e hqf]
  exact dynX_bind_ret_zero_le A0 W0 _ e ρ hwk

private theorem dynX_liftC_reSampC_ite_eqN_le {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
    {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ u : Ty (atomicSig ℓ Pt)}
    (m : ℕ)
    (T F : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (.prod .nat τ :: Γ) u)
    (ρ : Env (.prod .nat τ :: Γ)) {B : ℕ}
    (hT : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) T)) ρ ≤ B)
    (hF : dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) F)) ρ ≤ B) :
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.ite (.eqN (.fst .v0) (.nat m)) T F))) ρ ≤ B := by
  have hif :
      liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.ite (.eqN (.fst .v0) (.nat m)) T F)) =
      .ite (.eqN (.fst .v0) (.nat m))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) T))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) F)) := rfl
  rw [hif]
  refine (le_of_eq (Nat.zero_add _)).trans ?_
  split_ifs
  · exact hT
  · exact hF

private theorem exactX_ret_noOp_pre {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (σ π : Ty (atomicSig ℓ Pt)) (ρ0 : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exactX A E EC
      (Comp.ret (O := atomicPureOps ℓ Pt) (I := I) (Γ := [σ, (e2eTargetGameCodec S ℓ Pt).Q])
        (t := .sum (.prod (e2eTargetGameCodec S ℓ Pt).R σ) (.prod prefixCtxT (.prod π σ)))
        (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))) ρ0 = 0 := by
  simp only [exactX, exprExtra]

private theorem exactX_ret_noOp_post {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (σ : Ty (atomicSig ℓ Pt)) (ρ0 : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exactX A E EC
      (Comp.ret (O := atomicPureOps ℓ Pt) (I := I) (Γ := [σ, (e2eTargetGameCodec S ℓ Pt).Q])
        (t := .prod (e2eTargetGameCodec S ℓ Pt).R σ)
        (.pair (.inl (.inl (.inl .unit))) (.var .zero))) ρ0 = 0 := by
  simp only [exactX, exprExtra]

private theorem guardPurePrefixRed2_exactX_le_add39 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (s : Rp.σ.denote) (t : (BhG S ℓ).Domain) :
    let E := compFullEMFInst ℓ Pt w hWin
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    exactX A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then
          exactX A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 ∧
      exactX A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then
          exactX A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 := by
  intro E Cd Rp'
  let Cd0 := e2eTargetGameCodec S ℓ Pt
  let ρ : Env [Rp.σ, Cd.Q] := .cons s (.cons (Cd.qenc t) .nil)
  let ρ0 : Env [Rp.σ, Cd0.Q] := .cons s (.cons (Cd.qenc t) .nil)
  let cDefPre : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q]
      (.sum (.prod Cd0.R Rp.σ) (.prod prefixCtxT (.prod Rp.π Rp.σ))) :=
    .ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  let cDefPost : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q] (.prod Cd0.R Rp.σ) :=
    .ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))
  have hgX : exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 ≤ 39 :=
    qEncBundle32OkPureE_exprExtra_le (Pt := Pt) S ℓ w hWin ρ0
  have hev : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 = decide (Bundle32OkProp t) :=
    qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := Rp.σ) s t
  have h1 : exactX A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) =
      exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then exactX A E EC Rp.handlePre ρ
          else exactX A E EC cDefPre ρ0) := rfl
  have h2 : exactX A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) =
      exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then exactX A E EC Rp.handlePost ρ
          else exactX A E EC cDefPost ρ0) := rfl
  have hd1 : exactX A E EC cDefPre ρ0 = 0 := exactX_ret_noOp_pre S ℓ A E EC Rp.σ Rp.π ρ0
  have hd2 : exactX A E EC cDefPost ρ0 = 0 := exactX_ret_noOp_post S ℓ A E EC Rp.σ ρ0
  rw [h1, h2, hev, hd1, hd2]
  have hPreEq : exactX A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) =
      exactX A E EC Rp.handlePre ρ := rfl
  have hPostEq : exactX A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) =
      exactX A E EC Rp.handlePost ρ := rfl
  rw [hPreEq, hPostEq]
  constructor <;>
    (by_cases hb : Bundle32OkProp t <;>
      simp only [hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)

/-- Exact `exactX` lift across `guardPurePrefixRed2` on `handlePre` and `handlePost` (`+ 39`). -/
theorem guarded_handlePre_handlePost_exactX_le_sat_add39 {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then
          exactX qcs.A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 ∧
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then
          exactX qcs.A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 :=
  guardPurePrefixRed2_exactX_le_add39 S ℓ w hWin _ _
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) s t

private theorem slack_485_add_39_le_486 (ℓ qep n : ℕ) :
    485 * (sessionIOBound ℓ qep n + 1) + 39 ≤ 486 * (sessionIOBound ℓ qep n + 1) := by
  have hn := two_pow_28_le_sessionIOBound ℓ qep n
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
  rw [e28] at hn
  omega

private theorem bound_480_le_485 {M₁ M₂ nIO : ℕ} (hM : M₁ ≤ M₂) :
    22000 * M₁ + 480 * (nIO + 1) ≤ 22000 * M₂ + 485 * (nIO + 1) := by
  have h1 := Nat.mul_le_mul_left 22000 hM
  omega

private theorem bound_485_nIO_le {M₁ M₂ nIO : ℕ} (hM : M₁ ≤ M₂) :
    22000 * M₁ + 485 * nIO ≤ 22000 * M₂ + 485 * (nIO + 1) := by
  have h1 := Nat.mul_le_mul_left 22000 hM
  omega

end DispatchHelpers

/-! ## §3. Stage-1 & Stage-2 Online `exactX` Assembly & Uniform `bhE2ECostBudget` Bound -/

section OnlineExactXAssembly

/-- **Stage-1 online `exactX` assembly (`Rp.handlePre`)**, uniting `HaltedPrefixDynXKi` (`.ki`),
`HaltedPrefixDynXStartExt` (`.ctl`), and the local-SM `dynX` bound (`hLocalSm`). -/
theorem prefix_XS1_online_trackA_of_localSm {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hLocalSm :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let b_on := onlineClampedBudget b
      let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT qStart
      let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k
      ∀ m i (sq : (SessG ℓ).Domain) s,
        (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
        m < qTot →
        PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart)
          (PrefixCanonicalPreInv S ℓ b qStart k) (m + 1) s →
        let i_c := min i (2 ^ (w - 2))
        let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
            (e2eTargetGameCodec S ℓ Pt).Q] :=
          .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
        dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
          (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
          22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let R_pre := PrefixCanonicalPreInv S ℓ b qStart k (Pt := Pt)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → Bundle32OkProp t →
      m < qTot → PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) R_pre
        (m + 1) s →
      exactX qcs.A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  let _ := hℓ
  intro hw0 nIO qDR qInst qTot qcs E EC Rp R_orig Cd R_pre m t s ht _ hb32 hm hs
  have hAct := (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst
    k).handlePre
  have hEx := exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr Rp.handlePre hAct
    (.cons s (.cons (Cd.qenc t) .nil))
  have hPh := dynX_liftPureRed2_handlePre S ℓ w MP hw0 qcs R_orig
    (.cons s (.cons (Cd.qenc t) .nil))
  refine hEx.trans (hPh.le.trans ?_)
  have hMinMax : min R_orig.handlePre.cost R_orig.handlePost.cost ≤
      max R_orig.handlePre.cost R_orig.handlePost.cost :=
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
    MP.sp.decT MP.sp.encT qStart
  have hPreDef : R_orig.handlePre =
      .caseSum .v1
        (.caseSum .v0
          (.bind (prefixKiStepHaltedC subs0 b_on .v2 .v0) (.ret (.inl .v0)))
          (.bind (subs0.localStartHaltedC b_on qStart true .v2 .v0)
            (.bind
              (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
              (.caseSum .v0
                (.ret (.inl (.pair (.inl (.inr (.fst .v0)))
                  (.pair (.snd .v0) (.snd (.snd .v2))))))
                (.ret (.inr (.pair (.fst .v0)
                  (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))))
        (.bind
          (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
          (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine dynX_liftC_reSampC_of_comp_eq MP hPreDef _ ?_
  rcases t with (kq | ctl) | ⟨i, sq⟩
  · have hqenc : Cd.qenc (.inl (.inl kq)) = .inl (.inl (keyIndQenc kq)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inl (.inl kq))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP .zero _ _ _ _ rfl ?_
    refine (dynX_liftC_reSampC_bind_ret_zero MP _ _ _ rfl (fun _ => rfl)).trans ?_
    exact (HaltedPrefixDynXKi.dynX_prefixKiStepHaltedC_le S ℓ MP qep w n hS hWin hLaw hPtW hP
      hSpqr b qStart qDR qInst k s hs.2.1 kq ht hb32 _ rfl rfl).trans (bound_480_le_485 hMinMax)
  · rcases ctl with ⟨sid⟩
    have hqenc : Cd.qenc (.inl (.inr (.startDR sid))) = .inl (.inr (sidV sid)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inl (.inr (.startDR sid)))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    refine dynX_liftC_reSampC_caseSum_var_inr_le MP .zero _ _ _ _ rfl ?_
    have hq_eq : (.cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s
        (.cons (Cd.qenc (.inl (.inr (.startDR sid)))) .nil))) :
        Env [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q]) =
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil))) := by
      rw [hqenc]
    refine dynX_liftC_reSampC_of_env_eq MP _ hq_eq ?_
    exact (HaltedPrefixDynXStartExt.dynX_prefixHandlePre_ctl_le S ℓ MP qep w n hWin hLaw hPtW hP
      hSpqr hS b qStart qDR qInst k s hs.2.1 sid).trans (bound_480_le_485 hMinMax)
  · have hqenc : Cd.qenc (.inr (i, sq)) = .inr (min i (2 ^ (w - 2)), smQenc sq) :=
      e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inr (i, sq))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inr_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    refine (dynX_liftC_reSampC_bind_ret_zero MP _ _ _ rfl (fun _ => rfl)).trans ?_
    have hsm_eq : (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s
        (.cons (Cd.qenc (.inr (i, sq))) .nil)) :
        Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q]) =
      .cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s
        (.cons (.inr (min i (2 ^ (w - 2)), smQenc sq)) .nil)) := by
      rw [hqenc]
    refine dynX_liftC_reSampC_of_env_eq MP _ hsm_eq ?_
    exact hLocalSm m i sq s ht hm hs

/-- **Stage-2 online `exactX` assembly (`Rp.handlePost`)**, uniting `HaltedPrefixDynXKi` (`.ki`),
`HaltedPrefixDynXStartExt` (`.ctl` & external promoted-session `.sm`), and the local-SM `dynX`
bound (`hLocalSm`). -/
theorem prefix_XS2_online_trackA_of_localSm {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hLocalSm :
      let hw0 := hwPos hWin
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
      let b_on := onlineClampedBudget b
      let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
        MP.sp.decT MP.sp.encT qStart
      let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k
      ∀ m i (sq : (SessG ℓ).Domain) s,
        (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
        m < qTot →
        PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
        let i_c := min i (2 ^ (w - 2))
        let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
            (e2eTargetGameCodec S ℓ Pt).Q] :=
          .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
        dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
          (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
          22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → Bundle32OkProp t →
      m < qTot → PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      exactX qcs.A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  let _ := hℓ
  intro hw0 nIO qDR qInst qTot qcs E EC Rp R_orig Cd m t s ht _ hb32 hm hs
  have hAct := (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst
    k).handlePost
  have hEx := exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr Rp.handlePost hAct
    (.cons s (.cons (Cd.qenc t) .nil))
  have hPh := dynX_liftPureRed2_handlePost S ℓ w MP hw0 qcs R_orig
    (.cons s (.cons (Cd.qenc t) .nil))
  refine hEx.trans (hPh.le.trans ?_)
  have hMinMax : min R_orig.handlePre.cost R_orig.handlePost.cost ≤
      max R_orig.handlePre.cost R_orig.handlePost.cost :=
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
    MP.sp.decT MP.sp.encT qStart
  have hPostDef : R_orig.handlePost =
      .caseSum .v1
        (.caseSum .v0
          (prefixKiStepHaltedC subs0 b_on .v2 .v0)
          (.bind (subs0.localStartHaltedC b_on qStart false .v2 .v0)
            (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
        (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
          (.bind (subs0.extSmStepC b_on qStart (.nat (min k nInst)) (.fst .v1) (.snd .v0))
            (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
          (.bind (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
            (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine dynX_liftC_reSampC_of_comp_eq MP hPostDef _ ?_
  rcases t with (kq | ctl) | ⟨i, sq⟩
  · have hqenc : Cd.qenc (.inl (.inl kq)) = .inl (.inl (keyIndQenc kq)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inl (.inl kq))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP .zero _ _ _ _ rfl ?_
    exact (HaltedPrefixDynXKi.dynX_prefixKiStepHaltedC_le S ℓ MP qep w n hS hWin hLaw hPtW hP
      hSpqr b qStart qDR qInst k s hs.2 kq ht hb32 _ rfl rfl).trans (bound_480_le_485 hMinMax)
  · rcases ctl with ⟨sid⟩
    have hqenc : Cd.qenc (.inl (.inr (.startDR sid))) = .inl (.inr (sidV sid)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inl (.inr (.startDR sid)))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inl_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    refine dynX_liftC_reSampC_caseSum_var_inr_le MP .zero _ _ _ _ rfl ?_
    have hq_eq : (.cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s
        (.cons (Cd.qenc (.inl (.inr (.startDR sid)))) .nil))) :
        Env [sidT S, .sum (keyIndQT S) (sidT S), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q]) =
      .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s (.cons (.inl (.inr (sidV sid))) .nil))) := by
      rw [hqenc]
    refine dynX_liftC_reSampC_of_env_eq MP _ hq_eq ?_
    exact (HaltedPrefixDynXStartExt.dynX_prefixHandlePost_ctl_le S ℓ MP qep w n hWin hLaw hPtW hP
      hSpqr hS b qStart qDR qInst k s hs.2 sid).trans (bound_480_le_485 hMinMax)
  · have hqenc : Cd.qenc (.inr (i, sq)) = .inr (min i (2 ^ (w - 2)), smQenc sq) :=
      e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq
    let ρ_t : Env [drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons s (.cons (Cd.qenc (.inr (i, sq))) .nil)
    refine dynX_liftC_reSampC_caseSum_var_inr_le MP (.succ .zero) _ _ ρ_t _ hqenc ?_
    have hsm_eq : (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s
        (.cons (Cd.qenc (.inr (i, sq))) .nil)) :
        Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q]) =
      .cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s
        (.cons (.inr (min i (2 ^ (w - 2)), smQenc sq)) .nil)) := by
      rw [hqenc]
    refine dynX_liftC_reSampC_of_env_eq MP _ hsm_eq ?_
    refine dynX_liftC_reSampC_ite_eqN_le MP (min k nInst) _ _ _ ?_ ?_
    · exact (HaltedPrefixDynXStartExt.dynX_prefixHandlePost_extSm_le S ℓ MP qep w n hWin hLaw hPtW
        hP hSpqr hS b qStart qDR qInst k i (min i (2 ^ (w - 2))) s hs.2 sq ht).trans
        (bound_485_nIO_le hMinMax)
    · exact (dynX_liftC_reSampC_bind_ret_zero MP _ _ _ rfl (fun _ => rfl)).trans
        (hLocalSm m i sq s ht hm hs)

end OnlineExactXAssembly

/-! ## §4. Closed Track-A Online `exactX` Closers & Regime A / Regime B Witnesses -/

section ClosedTrackAOnline

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSm (dynX_haltedStepLocalSmC_reach1_le
  dynX_haltedStepLocalSmC_reach2_le)

/-- **Drop-in `hPreOn` closer for `PrefixTrackAObligations` (`B_orig = 22000`)** on `Rp.handlePre`
under `Bundle32OkProp t` and `PrefixReach1Inv ... (PrefixTrackAInv S ℓ b qStart)`. -/
theorem prefix_XS1_online_trackA_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let R_pre := PrefixCanonicalPreInv S ℓ b qStart k (Pt := Pt)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → Bundle32OkProp t →
      m < qTot → PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) R_pre
        (m + 1) s →
      exactX qcs.A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) :=
  prefix_XS1_online_trackA_of_localSm S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (dynX_haltedStepLocalSmC_reach1_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
      hW)

/-- **Drop-in `hPostOn` closer for `PrefixTrackAObligations` (`B_orig = 22000`)** on `Rp.handlePost`
under `Bundle32OkProp t` and `PrefixReach2Inv ... (PrefixTrackAInv S ℓ b qStart)`. -/
theorem prefix_XS2_online_trackA_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → Bundle32OkProp t →
      m < qTot → PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      exactX qcs.A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) :=
  prefix_XS2_online_trackA_of_localSm S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (dynX_haltedStepLocalSmC_reach2_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
      hW)

/-- **Unconditional guarded Stage-1 online `exactX` bound (`+ 486 * (nIO + 1)`)** on
`Rp'.handlePre` (`Rp' := haltedPurePrefixRed2Guarded`) for all queries with `bhQueryKind t = 0`. -/
theorem guarded_XS1_online_trackA_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let R_pre := PrefixCanonicalPreInv S ℓ b qStart k (Pt := Pt)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 →
      m < qTot → PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) R_pre
        (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs E EC Rp' R_orig Cd R_pre m t s ht hk0 hm hs
  have hSlack : 485 * (nIO + 1) + 39 ≤ 486 * (nIO + 1) := slack_485_add_39_le_486 ℓ qep n
  have hLift := (guarded_handlePre_handlePost_exactX_le_sat_add39 S ℓ MP qep w n hWin
    hLaw hPtW hP hSpqr b qStart qDR qInst k s t).1
  refine hLift.trans ?_
  by_cases hb : Bundle32OkProp t
  · simp only [hb, ↓reduceIte]
    have hPre := prefix_XS1_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
      b qStart qs k hW m t s ht hk0 hb hm hs
    exact (Nat.add_le_add_right hPre 39).trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hSlack _)
  · simp only [hb, ↓reduceIte, Nat.zero_add]
    exact (Nat.le_add_left 39 _).trans (hSlack.trans (Nat.le_add_left _ _))

/-- **Unconditional guarded Stage-2 online `exactX` bound (`+ 486 * (nIO + 1)`)** on
`Rp'.handlePost` (`Rp' := haltedPurePrefixRed2Guarded`) for all queries with `bhQueryKind t = 0`. -/
theorem guarded_XS2_online_trackA_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 →
      m < qTot → PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs E EC Rp' R_orig Cd m t s ht hk0 hm hs
  have hSlack : 485 * (nIO + 1) + 39 ≤ 486 * (nIO + 1) := slack_485_add_39_le_486 ℓ qep n
  have hLift := (guarded_handlePre_handlePost_exactX_le_sat_add39 S ℓ MP qep w n hWin
    hLaw hPtW hP hSpqr b qStart qDR qInst k s t).2
  refine hLift.trans ?_
  by_cases hb : Bundle32OkProp t
  · simp only [hb, ↓reduceIte]
    have hPost := prefix_XS2_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
      b qStart qs k hW m t s ht hk0 hb hm hs
    exact (Nat.add_le_add_right hPost 39).trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hSlack _)
  · simp only [hb, ↓reduceIte, Nat.zero_add]
    exact (Nat.le_add_left 39 _).trans (hSlack.trans (Nat.le_add_left _ _))

end ClosedTrackAOnline

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
