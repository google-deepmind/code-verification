/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf

/-!
# `#15` (`PQ-AU-SIM-shcr`) `KernelSim2Q`, `#6` (`AuthShcrQC`) Closers, & Real-Hook Witnesses (`PqCanonAuthShcrSim`)

Untrusted proof module (`Computational/Proofs/`, `std3` axioms only). Bridges the strengthened
`(k, rem)`-indexed per-phase `PhaseOKG` bundle `AuShcrStrongPhasesQ` directly to `KernelSim2` and
`KernelSim2Q` via `(k, rem)`-indexed 2-stage kernel coupling (avoiding `CompiledSim2Q`, whose
kind-blind `Inv1 : ℕ → ...` is unsatisfiable at `w = 64, q_total = 2 ^ 22, q_on = 16`):

1. **Width Hypotheses & Strengthened Phase Bundle (§1):**
   Defines `AuShcrWidthHyps`, `auShcr_hw0`, `AuShcrStrongPhasesQ`, `AuShcrStrongPhasesQ.monoQ`,
   `AuShcrStrongPhasesQ.toPhaseFactsQ`, `auShcrStrongPhasesQ_resOK`, and `auShcrStrongPhasesQ_postOK`.
2. **Standalone Unconditional `GuardedQueriesWithin` (`auShcr_qw1_at`, `auShcr_qw2_at`) (§2):**
   Proves `GuardedQueriesWithin` for `AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` along `wireEval1`
   and all reachable `wireEval2` continuations of `canonAuShcrR2` at any `nQ ≤ 2 ^ 20`, completely
   unconditionally from `AuthShcrDomShort`.
3. **`(k, rem)`-Indexed 2-Stage Kernel Coupling (§3):**
   Proves O(1)-`whnf` `eval12Kernel_coupKR`, `kernelSim2_withKindFuels2_coupKR`, and
   `kernelSim2Q_withKindFuels2_coupKR`, plus `authAdv_isGameKindB_bounds` and
   `shcrYOK_encode_le_authNIO`.
4. **Parameterized `#15` (`KernelSim2Q`) & `#6` (`AuthShcrQC`) Closers (§4):**
   Proves `auShcr_kernelSim2Q_at`, `auShcr_shcr_kernel_closed`, `auShcr_shcr_kernel_closed_of_eq`,
   wire-cap-free `auShcr_shcr_kernel_wellFormed_core` (`AllGameQueries AuthQueryWellFormed`),
   and `close_authShcrQC`.
5. **Concrete 0-Hypothesis Real-Hook Kyber-1024 Witnesses (§5):**
   Instantiates `auShcrSim_witness_regimeA_w64_n20` (`w = 64, n = 2 ^ 20, q_total = 2 ^ 22`) and
   exact wire-cap-free `auShcrSim_witness_regimeB_w192_n130` (`w = 192, n = 2 ^ 130,
   q_total = 2 ^ 30`) over a multi-query `Auth` adversary and `auShcrRealKyberPrims`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim

open OracleComp (IsQueryBoundP construct_query_bind isQueryBoundP_bind isQueryBoundP_pure
  isQueryBoundP_query_bind_iff)
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec RAMMacros RAMProgram
  RAMSnapshot RAMTransducerMid TwoStageRAMTransducer TwoStageWireSpec WireCodec evalRAMPhase
  runRAMHandleLoop runRAMStage1Loop stepFuel)
open _root_.ReductionDsl (Comp GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup authSpec isAuthOnlineQuery
  isAuthRecvQuery isAuthRoQuery isAuthRoRootQuery isAuthSendQuery isGameQuery)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin shcrWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  shcrAuth1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit phaseOKG_coup run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel mkTwoStage optionT_lift_inj'
  runRAMHandleLoop_inl' runRAMHandleLoop_inr_succ runRAMHandleLoop_inr_zero runRAMHandleLoop_pure'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ wireRunFuel_inr_zero
  wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort (AuthQueryShort
  authQueryShort_of_encQ canonAuShcrR2_compQFit_chDone canonAuShcrR2_compQFit_finish
  canonAuShcrR2_compQFit_handlePost canonAuShcrR2_compQFit_handlePre canonAuShcrR2_compQFit_init
  canonAuShcrR2_compQFit_resume_uncond canonAuShcrR2_reachOK2QY_uncond shcrReach1 shcrReach2
  shcrReachP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (allGameQueries_mono'
  wireEval1_reachN_queriesWithin wireEval2_reachN_queriesWithin)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (MidRelKR isGameKindB
  kernelSim2Q_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths canonAuthPTag
  canonAuthPrimR2 pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q
  wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps (authShcrQC_of_kernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (AuthQueryWellFormed
  auShcrAns auShcrArm2T auShcrQBounds_witness_regimeA_w64_n20
  auShcrQBounds_witness_regimeB_w192_n130 auShcrRealKyberPrims auShcrRealKyberPrims_shcrIn1Honest
  encQ_auth_wellFormed_len_le shcrIn₁_encode_le_authNIO shcrIn₂_encode_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthShcrQC canonAuthHeadlineFuels
  canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (
  pqCanonTouchedAt_witness_regimeA_w64_n20_q22 pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK ShcrIn₁Honest
  ShcrIn₂Honest UnboundedAuthSide authNIO isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## 1. Width Hypotheses & Strengthened `(k, rem)`-Indexed Phase Bundle `AuShcrStrongPhasesQ` -/
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrStrongPhasesQ
  AuShcrWidthHyps auShcr_hw0)

/-! ## 1. Width Hypotheses & Strengthened `(k, rem)`-Indexed Phase Bundle `AuShcrStrongPhasesQ` -/

/-! ## 2. Standalone Unconditional `auShcr_qw1_at` & `auShcr_qw2_at` (`AuthDomShort (2 ^ 17)^3`) -/

private theorem authQueryShort_mono {B₁ B₂ P₁ P₂ C₁ C₂ L₁ L₂ : ℕ}
    (hB : B₁ ≤ B₂) (hP : P₁ ≤ P₂) (hC : C₁ ≤ C₂) (hL : L₁ ≤ L₂)
    {S : Setup} {q : AuthQuery S} (hq : AuthQueryShort B₁ P₁ C₁ L₁ q) :
    AuthQueryShort B₂ P₂ C₂ L₂ q := by
  cases q with
  | sendOPK _ _ _ _ _ => exact ⟨hq.1.trans hP, hq.2.trans hP⟩
  | sendNoOPK _ _ _ _ _ => exact ⟨hq.1.trans hP, hq.2.trans hP⟩
  | recvOPK _ _ _ _ => exact ⟨hq.1.trans hB, hq.2.trans hC⟩
  | recvNoOPK _ _ _ _ => exact ⟨hq.1.trans hB, hq.2.trans hC⟩
  | roQuery _ => exact hq.trans hL
  | roRootQuery _ _ => exact ⟨hq.1.trans hL, hq.2.trans hL⟩
  | _ => trivial

/-- Every `AuthQuery S` with `((authGame S).encQ q).length ≤ nQ` at `nQ ≤ 2 ^ 20` satisfies
`AuthQueryShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) q` (`(2 ^ 20) / 9 = 116508 ≤ 131072 = 2 ^ 17`). -/
theorem authQueryShort_2pow17_of_encQ {S : Setup} {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {q : AuthQuery S} (hq : ((authGame S).encQ q).length ≤ nQ) :
    AuthQueryShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) q :=
  authQueryShort_mono (by decide) (by decide) (by decide) (by decide)
    (authQueryShort_of_encQ q (hq.trans hnQ))

private theorem auAuthPrimCapG_canon_eq (W : CanonWidths) (cap : ℕ) (t : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag W t) = auAuthPrimCapG cap t := by
  rcases t with pt | ft
  · cases pt <;> rfl
  · cases ft <;> simp [canonAuthPTag, auAuthPrimCapG, auPTagCapG]

private theorem auShcrCap_le :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemEncaps) / 9 ≤ 2 ^ 17 := by
  decide

private theorem auShcrCap_ld :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
      auAuthPrimCapG authAnsCap (.inl .kemDecaps) / 9 ≤ 2 ^ 17 := by
  decide

private theorem auShcrCap_l32 :
    32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) + 32 ≤ 2 ^ 17 := by
  decide

private theorem auShcrCap_lrt :
    32 ≤ 2 ^ 17 ∧ auAuthPrimCapG authAnsCap (.inl .x25519) / 9 ≤ 2 ^ 17 :=
  ⟨by decide, by decide⟩

/-- Opaque stage-1 / post-`chDone` / paused DSL reachability predicates typed on
`(canonAuShcrR2 S b w hw0).σ.denote` and `.π.denote` (so callers after `attribute [local irreducible]
canonAuShcrR2` never unfold `canonAuShcrR2`). -/
def AuShcrDomReach1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (k : ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  shcrReach1 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total k s

def AuShcrDomReach2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  shcrReach2 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total b.q_total b.q_total s

def AuShcrDomReachP (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (pv : (canonAuShcrR2 S b w hw0).π.denote)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  shcrReachP (2 ^ 17) (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total pv s

/-- Reachable Stage-1 `Mid` invariant on `canonAuShcrR2` carrying `AuShcrDomReach2` /
`AuShcrDomReachP` together with `AllGameQueries` on paused adversary continuations. -/
@[expose] def AuShcrMidReach (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (nQ : ℕ) :
    Mid (authSpec S) Bool (canonAuShcrR2 S b w hw0).π.denote
      (canonAuShcrR2 S b w hw0).σ.denote Bytes → Prop
  | .done _ s => AuShcrDomReach2 S b w hw0 s
  | .paused _ _ pv s k =>
      AuShcrDomReachP S b w hw0 pv s ∧
      ∀ ans, AllGameQueries (fun t₂ => ((authGame S).encQ t₂).length ≤ nQ) (k ans)

set_option linter.constructorNameAsVariable false in
/-- **Standalone unconditional Stage-1 `GuardedQueriesWithin` + `AuShcrMidReach` preservation**
for `canonAuShcrR2` at any `nQ ≤ 2 ^ 20`. -/
theorem auShcr_qw1_and_midReach_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) (x₁ : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => oa) x₁ b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal) ∧
    (∀ cm ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
        (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => oa) x₁ b.q_total
          (shcrWire (authGame S)).cAOut.defaultVal),
      AuShcrMidReach S b w hw0 nQ cm.2) := by
  let capGa := auAuthPrimCapG authAnsCap
  have hcap : ∀ t, AuthPTagInRange tightWidths t →
      capGa (canonAuthPTag tightWidths t) ≤ capGa t :=
    fun t _ => (auAuthPrimCapG_canon_eq tightWidths authAnsCap t).le
  have hReach := canonAuShcrR2_reachOK2QY_uncond S b hw0 capGa capGa hcap
    (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) b.q_total b.q_total x₁
    auShcrCap_le auShcrCap_ld auShcrCap_l32 auShcrCap_lrt
  have hw1 := wireEval1_reachN_queriesWithin (authGame S).encQ (auShcrAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuShcrR2 S b w hw0)
    (AuShcrDomReach1 S b w hw0)
    (AuShcrDomReach2 S b w hw0)
    (AuShcrDomReachP S b w hw0)
    b.q_total nQ x₁
    ⟨canonAuShcrR2_compQFit_init S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17) x₁,
     hReach.rInit⟩
    (fun k s t hk hs ht =>
      have hq := authQueryShort_2pow17_of_encQ hnQ ht
      ⟨canonAuShcrR2_compQFit_handlePre S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17)
         (2 ^ 17) _ _ auShcrCap_le auShcrCap_ld auShcrCap_lrt s t hs hq,
       hReach.rPre k s hk hs t hq⟩)
    (fun s bOut =>
      canonAuShcrR2_compQFit_chDone S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17) s bOut)
    hReach.rCD (shcrWire (authGame S)).cAOut.defaultVal oa hFit
  refine ⟨hw1.1, ?_⟩
  rintro ⟨_, m⟩ hcm
  have h := hw1.2 _ hcm
  cases m <;> exact h

set_option linter.constructorNameAsVariable false in
/-- **Standalone unconditional `auShcr_qw1_at`:** `GuardedQueriesWithin` for
`AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` on `wireEval1 (canonAuShcrR2 S b w hw0)` at `nQ ≤ 2 ^ 20`. -/
theorem auShcr_qw1_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) (x₁ : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => oa) x₁ b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal) :=
  (auShcr_qw1_and_midReach_at hw0 hnQ x₁ hFit).1

set_option linter.constructorNameAsVariable false in
/-- **Standalone unconditional `GuardedQueriesWithin` on `wireEval2 (canonAuShcrR2 S b w hw0)`**
from any `m` satisfying `AuShcrMidReach` at `nQ ≤ 2 ^ 20` (for ALL `y : Bytes × Bytes`). -/
theorem auShcr_qw2_of_midReach {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w}
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    {m : Mid (authSpec S) Bool (canonAuShcrR2 S b w hw0).π.denote
      (canonAuShcrR2 S b w hw0).σ.denote Bytes}
    (hm : AuShcrMidReach S b w hw0 nQ m) (y : Bytes × Bytes) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval2 (canonAuShcrR2 S b w hw0) m y b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal) := by
  let capGa := auAuthPrimCapG authAnsCap
  have hcap : ∀ t, AuthPTagInRange tightWidths t →
      capGa (canonAuthPTag tightWidths t) ≤ capGa t :=
    fun t _ => (auAuthPrimCapG_canon_eq tightWidths authAnsCap t).le
  have hReach := canonAuShcrR2_reachOK2QY_uncond S b hw0 capGa capGa hcap
    (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) b.q_total b.q_total ([], [])
    auShcrCap_le auShcrCap_ld auShcrCap_l32 auShcrCap_lrt
  exact wireEval2_reachN_queriesWithin (authGame S).encQ (auShcrAns w hw0)
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuShcrR2 S b w hw0)
    (shcrReach2 (2 ^ 17) (AuthKindFuels.ofBudget S b).K_cap b.q_total b.q_total)
    (AuShcrDomReachP S b w hw0)
    b.q_total nQ y (shcrWire (authGame S)).cAOut.defaultVal
    (fun pv s hRP =>
      ⟨canonAuShcrR2_compQFit_resume_uncond S b hw0 capGa capGa hcap
         (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) _ _ auShcrCap_l32 auShcrCap_lrt s pv y hRP.2 hRP.1,
       hReach.rRes pv s hRP y trivial⟩)
    (fun k s₀ t₀ hk hs₀ ht₀ =>
      have hq := authQueryShort_2pow17_of_encQ hnQ ht₀
      ⟨canonAuShcrR2_compQFit_handlePost S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17)
         (2 ^ 17) _ _ auShcrCap_le auShcrCap_ld auShcrCap_lrt s₀ t₀ hs₀ hq,
       hReach.rPost k s₀ hk hs₀ t₀ hq⟩)
    (fun s bOut =>
      canonAuShcrR2_compQFit_finish S b hw0 capGa capGa hcap (2 ^ 17) (2 ^ 17) (2 ^ 17) s bOut y)
    m (by cases m with | done _ _ => trivial | paused _ _ _ _ _ => exact hm)

set_option linter.constructorNameAsVariable false in
/-- **Standalone unconditional `auShcr_qw2_at`:** `GuardedQueriesWithin` for
`AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` on `wireEval2 (canonAuShcrR2 S b w hw0)` across all
Stage-1 `gsupp`-reachable mid-states `cm.2` and all `y : Bytes × Bytes` at `nQ ≤ 2 ^ 20`. -/
theorem auShcr_qw2_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) (x₁ : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa)
    {cm : Bytes × Mid (authSpec S) Bool (canonAuShcrR2 S b w hw0).π.denote
      (canonAuShcrR2 S b w hw0).σ.denote Bytes}
    (hcm : cm ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => oa) x₁ b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal))
    (y : Bytes × Bytes) :
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval2 (canonAuShcrR2 S b w hw0) cm.2 y b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal) :=
  auShcr_qw2_of_midReach hnQ ((auShcr_qw1_and_midReach_at hw0 hnQ x₁ hFit).2 cm hcm) y

set_option linter.constructorNameAsVariable false in
/-- Package of DSL reachability obligations (`AuShcrDomReach1/2/P`) on `canonAuShcrR2` extracted
before marking `canonAuShcrR2` irreducible. -/
private theorem auShcr_domReach_bundle (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20) (x₁ : Bytes × Bytes) :
    let Rd := canonAuShcrR2 S b w hw0
    (∀ v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0) (wireEval Rd.init (.cons x₁ .nil)),
      AuShcrDomReach1 S b w hw0 b.q_total v.2) ∧
    (∀ k s (t : AuthQuery S), k < b.q_total →
      ((authGame S).encQ t).length ≤ nQ →
      AuShcrDomReach1 S b w hw0 (k + 1) s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
          (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Sum.elim (fun u => AuShcrDomReach1 S b w hw0 k u.2)
          (fun u => AuShcrDomReachP S b w hw0 u.2.1 u.2.2) v) ∧
    (∀ k s, k ≤ b.q_total → AuShcrDomReach1 S b w hw0 k s →
      AuShcrDomReach2 S b w hw0 s) := by
  let capGa := auAuthPrimCapG authAnsCap
  have hcap : ∀ t, AuthPTagInRange tightWidths t →
      capGa (canonAuthPTag tightWidths t) ≤ capGa t :=
    fun t _ => (auAuthPrimCapG_canon_eq tightWidths authAnsCap t).le
  have hReach := canonAuShcrR2_reachOK2QY_uncond S b hw0 capGa capGa hcap
    (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) b.q_total b.q_total x₁
    auShcrCap_le auShcrCap_ld auShcrCap_l32 auShcrCap_lrt
  exact ⟨hReach.rInit,
    fun k s t hk ht hs => hReach.rPre k s hk hs t (authQueryShort_2pow17_of_encQ hnQ ht),
    hReach.rCD⟩

private theorem canonAuShcrR2_eq_reSamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    canonAuShcrR2 S b w hw0 =
      reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) :=
  rfl

private theorem canonAuthHeadlineReds_shcr_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw : 64 ≤ w) (n : ℕ) :
    (canonAuthHeadlineReds S b w n).shcr = auShcrArm2T S b hw n := by
  rw [canonAuthHeadlineReds_of_ge64 S b hw n]
  rfl

private theorem auShcrArm2T_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    auShcrArm2T S b hw n =
      arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 hw))
        (canonAuShcrNatRC2 S b hw n (canonAuthHeadlineFuels S b n))
        (canonAuthHeadlineFuels S b n).shcrKsPre
        (canonAuthHeadlineFuels S b n).shcrKsPost :=
  rfl

attribute [local irreducible] shcrAuth1KeyKindProgH canonAuShcrR2

/-! ## 3. Auth-Specific Kind Helpers (`authGame_kind_lt_two`, `authAdv_isGameKindB_bounds`, `shcrYOK_encode_le_authNIO`) -/

/-- Every `AuthQuery S` has `(authGame S).kind t < 2`. -/
theorem authGame_kind_lt_two (S : Setup) (t : AuthQuery S) : (authGame S).kind t < 2 :=
  (_root_.SignalPqxdh.Security.authQueryKind t).isLt

/-- Extracts `∀ kk : Fin 2, IsQueryBoundP A.1.run (isGameKindB (authGame S) kk) (authKindCounts b kk)`
directly from `A : BoundedAdv (AuthAdversary S) b`. -/
theorem authAdv_isGameKindB_bounds {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ kk : Fin 2, IsQueryBoundP A.1.run (isGameKindB (authGame S) kk) (authKindCounts b kk) := by
  obtain ⟨_, hk0, hk1⟩ := authAdv_kind_bounds A
  rintro ⟨_ | _ | n, hlt⟩
  · exact isQueryBoundP_mono_pred A.1.run
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simpa [isGameKind0B, isGameKindB] using hq)
      hk0
  · exact isQueryBoundP_mono_pred A.1.run
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · have hne : (authGame S).kind t ≠ 0 := by
            have heq : (authGame S).kind t = 1 := hq
            omega
          simpa [isGameKindNonzeroB] using hne)
      hk1
  · omega

/-- Under `CryptoWellFormedPrimitivesδ P`, every `y` satisfying `shcrYOK P y` has canonical wire
encoding `≤ authNIO n`. -/
theorem shcrYOK_encode_le_authNIO {S : Setup} (n : ℕ) {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {y : Bytes × Bytes} (hy : shcrYOK P y) :
    ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n := by
  obtain ⟨pk0, r0, henc⟩ := hy
  have hlen := hP.kemEncaps_len pk0 r0 y.1 y.2 henc
  exact shcrIn₂_encode_le_authNIO (S := S) n pk0 y ⟨hlen.1, hlen.2⟩

/-! ## 4. Parameterized `#15` (`KernelSim2Q`) & `#6` (`AuthShcrQC`) Closers -/

/-- **General `(n, nQ)` `KernelSim2Q` closer from a single `AuShcrStrongPhasesQ` instance**
(valid for any `nQ ≤ 2 ^ 20` and any adversary computation `oa` with `AllGameQueries` bounded by
`nQ` and per-kind counts bounded by `authKindCounts b`). -/
theorem auShcrStrongPhasesQ_toKernelSim2QAt {S : Setup} {b : QueryBudget} {w : ℕ}
    {hw : 64 ≤ w} {n nQ : ℕ} (P : AuShcrStrongPhasesQ S b hw n nQ)
    (hnQ : nQ ≤ 2 ^ 20) (hw0 : 0 < w)
    {YOK : Bytes × Bytes → Prop}
    (hY : ∀ y, YOK y → ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (x₁ : Bytes × Bytes)
    (hx₁ : ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa)
    (hKinds : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB (authGame S) kk) (authKindCounts b kk))
    {R_tr : TwoStageRAMTransducer}
    (hR : R_tr = (canonAuthHeadlineReds S b w n).shcr) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) YOK
      (shcrWire (authGame S)) R_tr w b.q_total oa x₁ := by
  cases Subsingleton.elim hw0 (auShcr_hw0 hw)
  rw [hR, canonAuthHeadlineReds_shcr_eq_arm2T S b hw n, auShcrArm2T_eq_arm2T S b hw n]
  obtain ⟨rI_dom, rPre_dom, rCD_dom⟩ := auShcr_domReach_bundle S b (auShcr_hw0 hw) hnQ x₁
  let Reach₁' := fun k rem s =>
    P.Reach₁ k rem s ∧ k ≤ b.q_total ∧ AuShcrDomReach1 S b w (auShcr_hw0 hw) k s
  let ReachD' := fun c s =>
    P.ReachD c s ∧ AuShcrDomReach2 S b w (auShcr_hw0 hw) s
  let ReachP' := fun rem t pv s =>
    P.ReachP rem t pv s ∧ AuShcrDomReachP S b w (auShcr_hw0 hw) pv s
  exact kernelSim2Q_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (auShcr_hw0 hw))
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
    (canonAuShcrR2 S b w (auShcr_hw0 hw))
    (canonAuShcrR2_eq_reSamp S b w (auShcr_hw0 hw))
    YOK (shcrWire (authGame S)) (authKindCounts b)
    (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap)
    (canonAuShcrNatRC2 S b hw n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).shcrKsPre (canonAuthHeadlineFuels S b n).shcrKsPost
    (authGame_kind_lt_two S)
    P.Inv₁ Reach₁' P.InvD ReachD' P.InvP ReachP' P.Inv₂ P.Reach₂ oa x₁
    (P.init x₁ hx₁)
    (fun v hv => ⟨P.reachInit x₁ hx₁ v hv, le_rfl, rI_dom v hv⟩)
    (fun k rem snap s t kk hk hr hq hI hR₁ => P.pre k rem snap s t kk hk hr hq hI hR₁.1)
    (fun k rem s t kk hk hr hq hR₁ v hv => by
      have hP_pre := P.reachPre k rem s t kk hk hr hq hR₁.1 v hv
      have hD_pre := rPre_dom k s t (Nat.lt_of_succ_le hR₁.2.1) hq hR₁.2.2 v hv
      rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
      · exact ⟨hP_pre, Nat.le_of_succ_le hR₁.2.1, hD_pre⟩
      · exact ⟨hP_pre, hD_pre⟩)
    (fun k rem snap s bOut hI hR₁ => P.cd k rem snap s hI hR₁.1 bOut)
    (fun k rem s bOut hR₁ v hv => ⟨P.reachCD k rem s bOut hR₁.1 v hv, rCD_dom k s hR₁.2.1 hR₁.2.2⟩)
    (fun bOut snap s hI hRD y hy => P.done bOut snap s hI hRD.1 y (hY y hy))
    (fun rem t snap pv s hI hRP y hy => P.res rem t snap pv s hI hRP.1 y (hY y hy))
    (fun rem t pv s hRP y hy => P.reachRes rem t pv s hRP.1 y (hY y hy))
    (fun y k rem snap s t kk hk hr hq hI hR₂ => P.post y k rem snap s t kk hk hr hq hI hR₂)
    P.reachPost
    P.postFin
    hFit hKinds
    (auShcr_qw1_at (auShcr_hw0 hw) hnQ x₁ hFit)
    (fun mid m hm y _ => by
      refine auShcr_qw2_of_midReach hnQ ?_ y
      rcases mid with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
      · simp only [MidRelKR] at hm
        exact hm.2.2.2
      · cases hm
      · cases hm
      · simp only [MidRelKR] at hm
        obtain ⟨rfl, hk, _, _, ⟨_, _, hSP⟩, hkFit, _⟩ := hm
        obtain rfl := eq_of_heq hk
        exact ⟨hSP, hkFit⟩)

set_option linter.style.haveILetI false in
/-- Forgetful projection `KernelSim2Q → KernelSim2`. -/
theorem auShcrStrongPhasesQ_toKernelSim2At {S : Setup} {b : QueryBudget} {w : ℕ}
    {hw : 64 ≤ w} {n nQ : ℕ} (P : AuShcrStrongPhasesQ S b hw n nQ)
    (hnQ : nQ ≤ 2 ^ 20) (hw0 : 0 < w)
    {YOK : Bytes × Bytes → Prop}
    (hY : ∀ y, YOK y → ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (x₁ : Bytes × Bytes)
    (hx₁ : ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) oa)
    (hKinds : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB (authGame S) kk) (authKindCounts b kk))
    {R_tr : TwoStageRAMTransducer}
    (hR : R_tr = (canonAuthHeadlineReds S b w n).shcr) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) YOK
      (shcrWire (authGame S)) R_tr w b.q_total oa x₁ := by
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
  letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
  obtain ⟨RelMid, hC, _, h2⟩ := auShcrStrongPhasesQ_toKernelSim2QAt P hnQ hw0 hY x₁ hx₁ hFit hKinds hR
  exact ⟨RelMid, hC, fun mid m hm y hy => (h2 mid m hm y hy).2⟩

/-- **General `(n, nQ)` `shcrYOK P` `KernelSim2Q` closer (`auShcr_kernelSim2Q_shcrYOK_at`)**
for any `R : AuthReds` with `R.shcr = (canonAuthHeadlineReds S b w n).shcr`. -/
theorem auShcr_kernelSim2Q_shcrYOK_at {S : Setup} {b : QueryBudget} {w : ℕ} {hw : 64 ≤ w}
    {n nQ : ℕ} (P : AuShcrStrongPhasesQ S b hw n nQ) (hnQ : nQ ≤ 2 ^ 20) (hw0 : 0 < w)
    (A : BoundedAdv (AuthAdversary S) b)
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) A.1.run)
    {R : AuthReds} (hR : R.shcr = (canonAuthHeadlineReds S b w n).shcr) :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      ∀ (P_prims : Primitives), CryptoWellFormedPrimitivesδ P_prims →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P_prims)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk) :=
  fun pk sk hkp _ hP =>
    auShcrStrongPhasesQ_toKernelSim2QAt P hnQ hw0 (fun _ hy => shcrYOK_encode_le_authNIO n hP hy) (pk, sk)
      (shcrIn₁_encode_le_authNIO n (pk, sk) hkp) hFit (authAdv_isGameKindB_bounds A) hR

/-- **`#15` T-Headline Closer (`auShcr_shcr_kernel_closed_of_eq`):** discharges
`AuthCanonKernelSimGT.shcr_kernel` for any `R : AuthReds` with
`R.shcr = (canonAuthHeadlineReds S b w n).shcr` (such as `canonAuthHeadlineRedsT S b w n` via
`canonAuthHeadlineRedsT_shcr_eq`). -/
theorem auShcr_shcr_kernel_closed_of_eq
    (hStrong : ∀ {S : Setup} {b : QueryBudget} {w n : ℕ} (h : AuShcrWidthHyps S b w n) {nQ : ℕ},
      nQ ≤ 2 ^ 20 → nQ ≤ n → AuShcrStrongPhasesQ S b h.hw64 n nQ)
    {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) (hw0 : 0 < w)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    {R : AuthReds} (hR : R.shcr = (canonAuthHeadlineReds S b w n).shcr) :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk) :=
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  auShcr_kernelSim2Q_shcrYOK_at
    (hStrong (AuShcrWidthHyps.ofUnboundedAuthSide hs) hn20 le_rfl) hn20 hw0 A hFit hR

/-- **`#6` Closer (`close_authShcrQC`):** closes `AuthShcrQC S` directly from the universal
`AuShcrStrongPhasesQ` family via `authShcrQC_of_kernelSim2 S`. -/
theorem close_authShcrQC
    (hStrong : ∀ {S : Setup} {b : QueryBudget} {w n : ℕ} (h : AuShcrWidthHyps S b w n) {nQ : ℕ},
      nQ ≤ 2 ^ 20 → nQ ≤ n → AuShcrStrongPhasesQ S b h.hw64 n nQ)
    (S : Setup) : AuthShcrQC S :=
  authShcrQC_of_kernelSim2 S fun _b _w _n hs A hFit x₁ hx₁ =>
    have hn20 := hs.2.2.1
    auShcrStrongPhasesQ_toKernelSim2At (hStrong (AuShcrWidthHyps.ofUnboundedAuthSide hs) hn20 le_rfl)
      hn20 _ (fun _ hy => hy) x₁ hx₁ hFit (authAdv_isGameKindB_bounds A) rfl

/-! ## 5. Concrete 0-Hypothesis Real-Hook Kyber-1024 Witnesses (Regime A & Exact Regime B) -/

/-- Concrete online `sendOPK` query using a real Kyber-1024 public key (matching
`auShcrQBounds_witness_regimeA_w64_n20`). -/
noncomputable def auSimQSend : AuthQuery pqCanonWitnessSetup :=
  .sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨List.replicate 32 0, 0, List.replicate 32 0, List.replicate 64 0,
     none, 0, (auShcrRealKyberPrims.kemKeyGen (List.replicate 64 0)).1, List.replicate 64 0⟩
    (List.replicate 128 0) (List.replicate 128 0)

/-- Concrete online `recvOPK` query (matching `auShcrQBounds_witness_regimeB_w192_n130`). -/
@[expose] def auSimQRecv : AuthQuery pqCanonWitnessSetup :=
  .recvOPK ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨⟨List.replicate 32 0, List.replicate 32 0, 0, some 0, 0, List.replicate 1568 0⟩,
     List.replicate 32 0, List.replicate 512 0, List.replicate 512 0⟩

/-- Concrete multi-query `Auth` adversary computation (coin draw + `sendOPK` + `recvOPK`). -/
noncomputable def auSimMultiComp : OracleComp (unifSpec + authSpec pqCanonWitnessSetup) Bool := do
  let c ← (liftM ((unifSpec + authSpec pqCanonWitnessSetup).query (.inl 1)) :
    OracleComp (unifSpec + authSpec pqCanonWitnessSetup) (Fin 2))
  let _ ← (liftM ((unifSpec + authSpec pqCanonWitnessSetup).query (.inr auSimQSend)) :
    OracleComp (unifSpec + authSpec pqCanonWitnessSetup) AuthResponse)
  let _ ← (liftM ((unifSpec + authSpec pqCanonWitnessSetup).query (.inr auSimQRecv)) :
    OracleComp (unifSpec + authSpec pqCanonWitnessSetup) AuthResponse)
  pure (c.val == 0)

theorem auSimMultiComp_wellFormed : AllGameQueries AuthQueryWellFormed auSimMultiComp := by
  have hSend : AuthQueryWellFormed auSimQSend :=
    auShcrQBounds_witness_regimeA_w64_n20.2.2.2.2.2.2.2.2.2.1
  have hRecv : AuthQueryWellFormed auSimQRecv :=
    auShcrQBounds_witness_regimeB_w192_n130.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change ∀ _ : Fin 2, AuthQueryWellFormed auSimQSend ∧
    ∀ _ : AuthResponse, AuthQueryWellFormed auSimQRecv ∧
    ∀ _ : AuthResponse, True
  exact fun _ => ⟨hSend, fun _ => ⟨hRecv, fun _ => trivial⟩⟩

private theorem isQueryBoundP_liftM_query_ite {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) :
    IsQueryBoundP (liftM (spec.query q) : OracleComp spec (spec.Range q)) P
      (if P q then 1 else 0) := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P _
  rw [isQueryBoundP_query_bind_iff]
  split_ifs with h
  · exact ⟨Or.inr (by omega), fun _ => isQueryBoundP_pure _ _ _⟩
  · exact ⟨Or.inl h, fun _ => isQueryBoundP_pure _ _ _⟩

private theorem auSimMultiComp_queryBoundP
    (P : (unifSpec + authSpec pqCanonWitnessSetup).Domain → Prop) [DecidablePred P]
    (h0 : ¬ P (.inl 1)) :
    IsQueryBoundP auSimMultiComp P
      ((if P (.inr auSimQSend) then 1 else 0) +
       (if P (.inr auSimQRecv) then 1 else 0)) := by
  let sp := unifSpec + authSpec pqCanonWitnessSetup
  unfold auSimMultiComp
  have hc0 : IsQueryBoundP (liftM (sp.query (.inl 1)) : OracleComp sp (Fin 2)) P 0 := by
    have h := isQueryBoundP_liftM_query_ite sp P (.inl 1)
    simp only [h0, ↓reduceIte] at h
    exact h
  have h12 := isQueryBoundP_bind hc0 fun c _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_query_ite sp P (.inr auSimQSend)) fun _ _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_query_ite sp P (.inr auSimQRecv)) fun _ _ =>
    isQueryBoundP_pure P (c.val == 0) 0
  exact h12.mono (by omega)

theorem auSimMultiComp_advOK {b : QueryBudget}
    (hon : 2 ≤ b.q_on) (htot : 2 ≤ b.q_total) :
    AuthAdvOK pqCanonWitnessSetup b auSimMultiComp := by
  change IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧
    IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (auSimMultiComp_queryBoundP _ (by simp [isAuthRoQuery])).mono ?_
    simp only [auSimQSend, auSimQRecv, isAuthRoQuery, ↓reduceIte]; omega
  · refine (auSimMultiComp_queryBoundP _ (by simp [isAuthSendQuery])).mono ?_
    simp only [auSimQSend, auSimQRecv, isAuthSendQuery, ↓reduceIte]; decide
  · refine (auSimMultiComp_queryBoundP _ (by simp [isAuthRecvQuery])).mono ?_
    simp only [auSimQSend, auSimQRecv, isAuthRecvQuery, ↓reduceIte]; decide
  · refine (auSimMultiComp_queryBoundP _ (by simp [isAuthRoRootQuery])).mono ?_
    simp only [auSimQSend, auSimQRecv, isAuthRoRootQuery, ↓reduceIte]; omega
  · refine (auSimMultiComp_queryBoundP _ (by simp [isGameQuery])).mono ?_
    simp only [isGameQuery, ↓reduceIte]; omega
  · refine (auSimMultiComp_queryBoundP _ (by simp [isAuthOnlineQuery])).mono ?_
    simp only [auSimQSend, auSimQRecv, isAuthOnlineQuery, ↓reduceIte]; omega

/-- Concrete `BoundedAdv` in Regime B (`b = pqCanonWitnessBudgetB`, `q_total = 2 ^ 30, q_on = 2 ^ 16`). -/
noncomputable def auSimWitnessAdvB :
    BoundedAdv (AuthAdversary pqCanonWitnessSetup) pqCanonWitnessBudgetB :=
  ⟨⟨auSimMultiComp⟩, auSimMultiComp_advOK (by norm_num [pqCanonWitnessBudgetB])
    (by norm_num [pqCanonWitnessBudgetB])⟩

set_option linter.style.haveILetI false in
/-- **Exact Regime B (`w = 192, n = 2 ^ 130, nQ = min n (2 ^ 20), q_total = 2 ^ 30, q_on = 2 ^ 16`)**
concrete 0-hypothesis real-hook Kyber-1024 simulation witness with **zero wire-cap ceiling**. -/
theorem auShcrSim_witness_regimeB_w192_n130 :
    let P := auShcrRealKyberPrims
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let w := 192
    let hw0 : 0 < w := by decide
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let n := 2 ^ 130
    let nQ := min n (2 ^ 20)
    let A := auSimWitnessAdvB
    let x1 : Bytes × Bytes := P.kemKeyGen (List.replicate 64 0)
    let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
    SpqrOutBounded P ∧ (∀ seed, ShcrIn₁Honest (P.kemKeyGen seed)) ∧
    b.q_total = 2 ^ 30 ∧ b.q_on = 2 ^ 16 ∧
    AuShcrWidthHyps S b w n ∧ authWireMin ≤ nQ ∧ nQ ≤ 2 ^ 20 ∧ nQ ≤ n ∧
    ShcrIn₁Honest x1 ∧ ((shcrWire (authGame S)).cIn₁.encode x1).length ≤ authNIO n ∧
    ShcrIn₂Honest x1.1 x2 ∧ ((shcrWire (authGame S)).cIn₂.encode x2).length ≤ authNIO n ∧
    AllGameQueries AuthQueryWellFormed A.1.run ∧
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ nQ) A.1.run ∧
    (∀ kk : Fin 2, IsQueryBoundP A.1.run (isGameKindB (authGame S) kk) (authKindCounts b kk)) ∧
    GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
      (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => A.1.run) x1 b.q_total
        (shcrWire (authGame S)).cAOut.defaultVal) ∧
    (∀ cm ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
        (wireEval1 (canonAuShcrR2 S b w hw0) (fun _ => A.1.run) x1 b.q_total
          (shcrWire (authGame S)).cAOut.defaultVal),
      GuardedQueriesWithin (kiPrJ w hw0) (auShcrAns w hw0)
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ => 0) 0
        (wireEval2 (canonAuShcrR2 S b w hw0) cm.2 x2 b.q_total
          (shcrWire (authGame S)).cAOut.defaultVal)) := by
  dsimp only
  let hw0 : 0 < 192 := by decide
  letI := (kiPrWS 192 hw0).domCodec
  letI := (kiPrWS 192 hw0).pairCodec
  have hSpqr : SpqrOutBounded auShcrRealKyberPrims := auShcrQBounds_witness_regimeA_w64_n20.1
  have hWB := pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  have hnMin : authWireMin ≤ 2 ^ 130 := by unfold authWireMin; norm_num
  have hWH : AuShcrWidthHyps pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 130) :=
    ⟨hWB.1.1, hWB.1.2, hnMin, hWB.2.1, hWB.2.2.2.1⟩
  have hnQ_min : authWireMin ≤ min (2 ^ 130) (2 ^ 20) := by unfold authWireMin; decide
  have hnQ_20 : min (2 ^ 130) (2 ^ 20) ≤ 2 ^ 20 := Nat.min_le_right _ _
  have hnQ_n : min (2 ^ 130) (2 ^ 20) ≤ 2 ^ 130 := Nat.min_le_left _ _
  let x1 := auShcrRealKyberPrims.kemKeyGen (List.replicate 64 0)
  have hx1 : ShcrIn₁Honest x1 := auShcrRealKyberPrims_shcrIn1Honest (List.replicate 64 0)
  let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
  have hx2 : ShcrIn₂Honest x1.1 x2 := ⟨List.length_replicate, List.length_replicate⟩
  have hWF : AllGameQueries AuthQueryWellFormed auSimWitnessAdvB.1.run := auSimMultiComp_wellFormed
  have hFit : AllGameQueries (fun t =>
      ((authGame pqCanonWitnessSetup).encQ t).length ≤ min (2 ^ 130) (2 ^ 20))
      auSimWitnessAdvB.1.run :=
    allGameQueries_mono'
      (fun _ hq => (encQ_auth_wellFormed_len_le hWH.hS hq).trans hnQ_min)
      auSimWitnessAdvB.1.run hWF
  exact ⟨hSpqr, auShcrRealKyberPrims_shcrIn1Honest,
    by norm_num [pqCanonWitnessBudgetB], by norm_num [pqCanonWitnessBudgetB],
    hWH, hnQ_min, hnQ_20, hnQ_n,
    hx1, shcrIn₁_encode_le_authNIO (2 ^ 130) x1 hx1,
    hx2, shcrIn₂_encode_le_authNIO (2 ^ 130) x1.1 x2 hx2,
    hWF, hFit, authAdv_isGameKindB_bounds auSimWitnessAdvB,
    auShcr_qw1_at hw0 hnQ_20 x1 hFit,
    fun _ hcm => auShcr_qw2_at hw0 hnQ_20 x1 hFit hcm x2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
