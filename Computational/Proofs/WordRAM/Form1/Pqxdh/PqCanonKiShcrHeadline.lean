/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
import Computational.Proofs.SignalPqxdh.CwfPrimitives
import Computational.Proofs.WordRAM.Abstract.NonVacuityWitness
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK

/-!
# `#3` (`PQ-KI-RES-shcr`) & `#13` (`PQ-KI-SIM-shcr`) End-to-End Headlines & Real-Hook Witnesses (`PqCanonKiShcrHeadline`)

Untrusted proof module (`std3` axioms only). Assembles:
1. **`#3` (`PQ-KI-RES-shcr`):** `Arm2RunFactsQ`, `Arm2HonestLeaves`, `Arm2ChainHonest`,
   `Arm2QueryCap`, `CanonArm2PhaseOK`, and `Res2ForAbstract (2 ^ 35)` / `Res2ForAbstract keyIndAdviceBudget`.
2. **`#13` (`PQ-KI-SIM-shcr`):** `kiShcr_kernelSim2_closed` (`{w n : ℕ}` implicit matching
   `CanonKeyIndKernelSimH.shcr_kernel`), `kiShcr_kernelSim2_closedT` (`CanonKeyIndKernelSimHT.shcr_kernel`),
   `kiShcr_shcr_kernel_closed` (`(w n : ℕ)` explicit matching `CanonKiSimCloseT.keyIndSimHoleHypsT_of_shcr_closed`),
   and `kiShcr_shcr_kernel_wellFormed_core` (`0` `AllGameQueriesFit` / `encQ` cap and `0` `n ≤ ramWireMax`).
3. **0-Hypothesis Real-Hook Witnesses:** Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 22, q_on = 16`)
   and Exact Regime B (`w = 192, n = 2 ^ 130, q_total = 2 ^ 30, q_on = 2 ^ 16`) `theorem` witnesses
   instantiated at `realKyberPrims := modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec evalRAMPhase ramRunPhase stepFuel)
open _root_.ReductionDsl (Comp Env GameCodec Iface Sig TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndAdversary
  KeyIndQuery PrimBaseSpec PreKeyBundleInput Primitives QueryBudget Setup SetupFits32 SessionId
  keyIndSpec primQueryBudget primSpec sampleKemKeyGen)
open _root_.SignalPqxdh.Costed (PB pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight keyIndKindCounts
  primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAdviceBudget)
open _root_.SignalPqxdh.Security.RAM (keyIndGame ramWireMin shcrWire)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoVerification.E2E (modelPrims realUnreachedPrims)
open CryptoVerification.SignalSession (realPEParams)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024KemKeyGen_valid)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims
  (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (shcrKindChDoneC shcrKindFinishC shcrKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.WordRAM.Abstract.NonVacuityWitness (evalDist_true_le_one)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length natToBits_length_le)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
  (guardedQueriesWithin_mono phaseOKG_where_halts_and_sub_guarded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
  (CanonWidths canonAuthPTag canonAuthPrimC canonAuthPrimC_queries canonAuthPrimR2
   pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT
  (canonKeyIndHeadlineRedsT canonKeyIndHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link
  (KernelSim2 pqBaseSampFn pqPrimToAuthR2_totalQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (evalRAMPhase_honest_wireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_map_id phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
  (Arm2PhaseFacts Arm2QFit Arm2RunFactsQ PreOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
  (canonKeyIndNatFuels keyIndNIO_ge_n ki_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
  (Arm2ChainHonest Arm2QueryCap canonKeyIndHeadlineFuels canonKeyIndHeadlineReds
   canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
  (Arm2HonestLeaves Arm2PhaseLeaves arm2ChainHonest_of_leaves canonSpace shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (KiShcrStrongPhasesQ isGameKindB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag compQFit_of_queriesIn kiShcr_honestAns_to_nativeAnsA kiShcr_hw0 kiShcr_shortAns_to_nativeAnsA queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
  (KiShcrWidthHyps keyIndRdec_honest_encode_len_le kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal
  (KiHonPull KiPauseHon KiStHon kiShcr_honestStep_at kiShcr_queries_at kiShcr_strongPhasesQ_at
   kiShcr_touched_at)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
  (keyIndNativePrimAns_of_shortAnsAt res2_prim_queryCaps_of_kernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
  (CanonArm2PhaseOK KeyIndBudgetClamped clampBudget clampBudget_idem keyIndAdvOK_clampBudget
   keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqCanonQFix pqCanonQKind
   pqxdhRAMTimeSplit_clampBudget_ki res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO
   unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
  (canonKiShcrHNatRC2Of keyIndAnsCap keyIndPqMFRedsOf_r_le keyIndPqMFRedsOf_shcr_desc_le_35)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (canonSpace_lt_two_pow_w_of_ramWidthOK pqCanonWitnessBudgetA pqCanonWitnessBudgetB
   pqCanonWitnessSetup wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
  (AdvGameBounded KeyIndAdvOK PrimAnsHonest Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest
   UnboundedSide isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO
   pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open SpecTests.SignalPqxdh (cwfPrimitives cwfPrimitives_kem_coll_bound fitBytes_length)

/-! ## 1. `Arm2RunFactsQ`, `Arm2HonestLeaves`, and `Arm2ChainHonest` at General `(n, nQ)` -/

private theorem kiShcr_queriesIn (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).init ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).chDone ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).finish ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).handlePre ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).resume ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).handlePost :=
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  ⟨queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.init,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.chDone,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePre,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.resume,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePost⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] shcrKindStTy clampIn2

attribute [local irreducible] shcr1KeyKindInitC shcr1KeyKindHandlePreCH shcrKindChDoneC
  shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKindFinishC

set_option linter.style.haveILetI false in
private theorem evalRAMPhase_honest_where_ki {w : ℕ} (hw0 : 0 < w)
    (p : RAMProgram numRegs) (T Q : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t)
    (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      p T snap bs _ _ cm ρ _ m Rel)
    (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hRel : ∀ out c v,
      some (out, c) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec
          (kiPrWS w hw0).pairCodec _ w RAMMacros.none p T snap bs) →
      v ∈ supportWhere (KiHonPull hw0) (wireEval cm ρ) →
      v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) →
      Rel (out, ⟨c.data, c.touched⟩) (m v) → post out ⟨c.data, c.touched⟩) :
    ∀ pr ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs),
      post pr.1 pr.2 := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hHA := kiShcr_honestAns_to_nativeAnsA hw0
  have hGQ : GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
      (fun g x y => KiHonPull hw0 ⟨g, x⟩ y ∧ pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
      (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1)
      (Q + cm.queries (fun _ => 1) (fun _ => 0)) (wireEval cm ρ) := by
    have hQfit' : compQFit (I := kiPrJ w hw0)
        (fun g x y => KiHonPull hw0 ⟨g, x⟩ y ∧ pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) cm ρ :=
      compQFit_of_queriesIn _ cm hQin ρ
    exact guardedQueriesWithin_mono _ _ _ _ (Nat.le_add_left _ Q)
      (wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ hQfit')
  refine evalRAMPhase_honest_wireIso (kiPrWS w hw0).wireIso
    (KiHonPull hw0) PrimAnsHonest (fun _ a ha => ⟨a, ha, rfl⟩) ?_
  refine evalRAMPhase_honest_of_where w RAMMacros.none p T snap bs _ _ (fun _ _ h => h) post ?_
  intro o ho
  obtain ⟨hoAns, out, c, hsome, -, -, v, hvw, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
      p T (Q + cm.queries (fun _ => 1) (fun _ => 0)) snap bs cm ρ m Rel hOK (KiHonPull hw0)
      (fun g x y hq ⟨a, ha, he⟩ => he ▸ hHA g x a hq ha) hGQ o ho
  subst hsome
  exact ⟨out, c, rfl, hRel out c v hoAns hvw hvg hrel⟩

set_option linter.style.haveILetI false in
private theorem gq_of_static {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t)
    (ρ : Env Γ) {Q : ℕ}
    (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
      (fun g x y =>
        ShortAnsAt (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
      (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ) := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hQfit' : compQFit (I := kiPrJ w hw0)
      (fun g x y =>
        ShortAnsAt (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
      (fun g _ => KiPrimInlTag tightWidths g) cm ρ :=
    compQFit_of_queriesIn _ cm hQin ρ
  exact guardedQueriesWithin_mono _ _ _ _ hle
    (wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ hQfit')

/-- Direct `Arm2PhaseFacts` projection from `kiShcr_strongPhasesQ_at` at `kiShcr_hw0 h.hw64`
(avoiding any `castHw0` wrapper so `Inv*` and `Reach*` are `rfl`-equal to `kiShcr_strongPhasesQ_at`). -/
@[expose] noncomputable def kiShcr_phaseFactsQ_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    let hw0 : 0 < w := kiShcr_hw0 h.hw64
    @Arm2PhaseFacts _ _ _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      _ _ _ _ _ b w nQ (keyIndNIO n) (keyIndKindCounts b) (shcrWire (keyIndGame S))
      (fun _ => True) 35 sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b h.hw64 n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost :=
  let hw0 : 0 < w := kiShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let Q := kiShcr_strongPhasesQ_at h hnQ hnQ_io
  { Inv₁ := Q.Inv₁
    Reach₁ := Q.Reach₁
    InvD := Q.InvD
    ReachD := Q.ReachD
    InvP := Q.InvP
    ReachP := Q.ReachP
    Inv₂ := Q.Inv₂
    Reach₂ := Q.Reach₂
    init := fun x hx => phaseOKG_rel_mono (fun _ _ hp => hp.2) (Q.init x hx)
    reachInit := Q.reachInit
    cd := fun k rem snap s hI hR c _ => Q.cd k rem snap s hI hR c
    reachCD := fun k rem s c _ hR v hv => ⟨trivial, Q.reachCD k rem s c hR v hv⟩
    done := fun c snap s hI hR x₂ hx₂ =>
      phaseOKG_rel_mono (fun _ _ _ => trivial) (Q.done c snap s hI hR x₂ hx₂)
    pre := Q.pre
    reachPre := fun k rem s t kk hk hr hq hR v hv => by
      have hp := Q.reachPre k rem s t kk hk hr hq hR v hv
      rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
      · exact hp
      · exact ⟨trivial, hp⟩
    res := fun rem t snap pv s hI hR x₂ hx₂ =>
      phaseOKG_rel_mono (fun _ _ hp => hp.2) (phaseOKG_map_id (Q.res rem t snap pv s hI hR x₂ hx₂))
    reachRes := Q.reachRes
    postFin := fun x₂ k rem snap s hI hR c _ =>
      phaseOKG_rel_mono (fun _ _ _ => trivial) (Q.postFin x₂ k rem snap s hI hR c)
    post := fun x₂ k rem snap s t kk hk hr hq hI hR =>
      phaseOKG_rel_mono (fun _ _ hp => hp.2)
        (phaseOKG_map_id (Q.post x₂ k rem snap s t kk hk hr hq hI hR))
    reachPost := Q.reachPost }

set_option linter.style.haveILetI false in
/-- **`Arm2QFit` for `kiShcr_phaseFactsQ_at h hnQ hnQ_io`** at any `(n, nQ)`. -/
theorem kiShcr_arm2QFit_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    let hw0 : 0 < w := kiShcr_hw0 h.hw64
    @Arm2QFit _ _ _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      _ _ _ _ _ b w nQ (keyIndNIO n) (keyIndKindCounts b) (shcrWire (keyIndGame S))
      (fun _ => True) 35 sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b h.hw64 n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
      (kiShcr_phaseFactsQ_at h hnQ hnQ_io)
      (fun g _ => KiPrimInlTag tightWidths g) := by
  let hw0 : 0 < w := kiShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨qiI, qiCD, qiFin, qiPre, qiRes, qiPost⟩ := kiShcr_queriesIn S b hw0
  exact
    { qInit := fun _ _ => compQFit_of_queriesIn _ _ qiI _
      qCD := fun _ _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiCD _
      qDone := fun _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiFin _
      qPre := fun _ _ _ _ _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiPre _
      qRes := fun _ _ _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiRes _
      qPostFin := fun _ _ _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiFin _
      qPost := fun _ _ _ _ _ _ _ _ _ _ _ _ => compQFit_of_queriesIn _ _ qiPost _ }

set_option linter.style.haveILetI false in
/-- **`Arm2RunFactsQ` for `kiShcr_phaseFactsQ_at h hnQ hnQ_io`** at ANY
`nQ ≤ 2 ^ 20` with `nQ ≤ keyIndNIO n` (**zero `ramWireMax` symbol!**). -/
theorem kiShcr_runFactsQ_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    let hw0 : 0 < w := kiShcr_hw0 h.hw64
    @Arm2RunFactsQ _ _ _ _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
      _ _ _ _ _ S b w nQ (keyIndNIO n) (keyIndKindCounts b) (shcrWire (keyIndGame S))
      (fun _ => True) 35 sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b h.hw64 n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
      (kiShcr_phaseFactsQ_at h hnQ hnQ_io)
      (fun g _ => KiPrimInlTag tightWidths g) b.q_ro
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
      (kiPrWS w hw0).wireIso := by
  let hw := h.hw64
  let hw0 : 0 < w := kiShcr_hw0 hw
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let P0 := kiShcr_strongPhasesQ_at h hnQ hnQ_io
  obtain ⟨qiI, qiCD, qiFin, qiPre, qiRes, qiPost⟩ := kiShcr_queriesIn S b hw0
  have hSA := kiShcr_shortAns_to_nativeAnsA hw0
  obtain ⟨qI, qCD, qFin, qRes, qPre0, qPost0, qKind1⟩ :=
    kiShcr_queries_at S b hw0
      (fun g x y =>
        ShortAnsAt (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
      (fun g _ => KiPrimInlTag tightWidths g)
  have hTch := kiShcr_touched_at h hnQ hnQ_io
  refine
    { sa := hSA
      runI := fun x hx o ho out c hoc => ?_
      runCD := fun k rem snap s hs hr hT c₀ _hc₀ o ho out c hoc => ?_
      runDone := fun c₀ snap s hs hr hT _ x₂ hx₂ o ho out c hoc => ?_
      runPre := fun k rem snap s t kk hk hrem hq hs hr hT o ho out c hoc => ?_
      runRes := fun rem t snap pv s hs hr hT _ x₂ hx₂ o ho out c hoc => ?_
      runPostFin := fun x₂ k rem snap s hs hr hT _ c₀ _hc₀ o ho out c hoc => ?_
      runPost := fun x₂ k rem snap s t kk hk hrem hq hs hr hT _ o ho out c hoc => ?_ }
  · obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQFix S b b.q_ro) _ _ _ _ id _ (P0.init x hx) _ hSA
        (gq_of_static hw0 _ _ qiI qI) o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨hcq, hTch.1 x hx hoAns, (), out, rfl⟩
  · obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQFix S b b.q_ro) _ _ _ _ id _ (P0.cd k rem snap s hs hr c₀) _ hSA
        (gq_of_static hw0 _ _ qiCD qCD) o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.1 k rem snap s hs hr hT c₀ hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩
  · obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQFix S b b.q_ro) _ _ _ _ id _ (P0.done c₀ snap s hs hr x₂ hx₂) _ hSA
        (gq_of_static hw0 _ _ qiFin qFin) o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.2.1 c₀ snap s hs hr hT x₂ hx₂ hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩
  · have hGQ : GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
        (fun g x y =>
          ShortAnsAt (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) (pqCanonQKind S b b.q_ro kk)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
      rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
      · exact gq_of_static hw0 _ _ qiPre qPre0
      · exact (qKind1 s t hk).1
    obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQKind S b b.q_ro kk) _ _ _ _ id _
        (P0.pre k rem snap s t kk hk hrem hq hs hr) _ hSA hGQ o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.2.2.1 k rem snap s t kk hk hrem hq hs hr hT hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩
  · obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQFix S b b.q_ro) _ _ _ _ _ _ (P0.res rem t snap pv s hs hr x₂ hx₂) _ hSA
        (gq_of_static hw0 _ _ qiRes qRes) o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.2.2.2.1 rem t snap pv s hs hr hT x₂ hx₂ hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩
  · obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQFix S b b.q_ro) _ _ _ _ id _ (P0.postFin x₂ k rem snap s hs hr c₀) _ hSA
        (gq_of_static hw0 _ _ qiFin qFin) o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.2.2.2.2.1 x₂ k rem snap s hs hr hT c₀ hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩
  · have hGQ : GuardedQueriesWithin (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
        (fun g x y =>
          ShortAnsAt (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) (pqCanonQKind S b b.q_ro kk)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
      rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
      · exact gq_of_static hw0 _ _ qiPost qPost0
      · exact (qKind1 s t hk).2
    obtain ⟨hoAns, out', c', hsome, -, hcq, -, -, _⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        _ _ (pqCanonQKind S b b.q_ro kk) _ _ _ _ _ _
        (P0.post x₂ k rem snap s t kk hk hrem hq hs hr) _ hSA hGQ o ho
    rw [hoc] at hsome hoAns; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have ht1 := hTch.2.2.2.2.2.2 x₂ k rem snap s t kk hk hrem hq hs hr hT hoAns
    exact ⟨hcq, ht1.1, ht1.2⟩

/-- **`Arm2HonestLeaves` for `(canonKeyIndHeadlineReds S b w n).shcr`** at any
`ramWireMin ≤ nQ`, `nQ ≤ 2 ^ 20`, `nQ ≤ keyIndNIO n` (**zero `ramWireMax` symbol!**). -/
noncomputable def kiShcr_honestLeaves_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ_min : ramWireMin ≤ nQ)
    (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    Arm2HonestLeaves b w nQ (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr (fun _ => True) := by
  rw [canonKeyIndHeadlineReds_of_ge64 S b h.hw64 n]
  let hw0 := kiShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let P0 := kiShcr_strongPhasesQ_at h hnQ hnQ_io
  obtain ⟨qiI, -, -, qiPre, qiRes, qiPost⟩ := kiShcr_queriesIn S b hw0
  obtain ⟨hHonI, hHonPre, hHonRes, hHonPost⟩ := kiShcr_honestStep_at h hnQ
  have hTch := kiShcr_touched_at h hnQ hnQ_io
  let B := canonSpace S b b.q_ro (keyIndNIO n)
  have hIn₁ : ∀ x, ShcrIn₁Honest x →
      ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n :=
    fun x hx => shcrIn₁_fit (keyIndGame S) n x hx
  have hIn₂ : ∀ ch x₂, ShcrIn₂Honest ch x₂ →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n :=
    fun ch x₂ hx₂ => shcrIn₂_fit (keyIndGame S) n ch x₂ hx₂
  refine
    { H₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < B) ∧ ∃ s, P0.Inv₁ k rem snap s ∧ P0.Reach₁ k rem s ∧ KiStHon s
      HP := fun rem _ t snap =>
        (∀ a ∈ snap.touched, a < B) ∧
          ∃ pv s, P0.InvP rem t snap pv s ∧ P0.ReachP rem t pv s ∧ KiPauseHon pv ∧ KiStHon s
      H₂ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < B) ∧
          ∃ x₂, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n ∧
            ∃ s, P0.Inv₂ x₂ k rem snap s ∧ P0.Reach₂ x₂ k rem s ∧ KiStHon s
      init := fun x hx p₀ hp₀ => ?_
      chDone := fun _ _ _ _ _ _ _ _ => trivial
      pre := fun k rem snap hG t kk hk hrem hq p hp => ?_
      res := fun rem ch t snap hP x₂ hx₂ p₁ hp₁ => ?_
      postStep := fun k rem snap hG t kk hk hrem hq p hp => ?_ }
  · have hfit := hIn₁ x hx
    exact evalRAMPhase_honest_where_ki hw0 _ _ 0 _ _ _ _ id _
      (P0.init x hfit) qiI
      (fun _ snap' =>
        (∀ a ∈ snap'.touched, a < B) ∧
          ∃ s, P0.Inv₁ b.q_total (keyIndKindCounts b) snap' s ∧
            P0.Reach₁ b.q_total (keyIndKindCounts b) s ∧ KiStHon s)
      (fun out c v hoAns _ hvg hrel =>
        ⟨hTch.1 x hfit hoAns, v.2, hrel.2, P0.reachInit x hfit v hvg, hHonI x v hvg⟩) p₀ hp₀
  · obtain ⟨hT, s, hs, hr, hsH⟩ := hG
    have h1 := evalRAMPhase_honest_where_ki hw0 _ _ 0 snap _ _ _ id _
      (P0.pre k rem snap s t kk hk hrem hq hs hr) qiPre
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < B) ∧
          PreOut (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
            (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568)
            (shcrWire (keyIndGame S)) t out ∧
          match out with
          | true :: _ =>
              ∃ pv s', P0.InvP (Function.update rem kk (rem kk - 1)) t snap' pv s' ∧
                P0.ReachP (Function.update rem kk (rem kk - 1)) t pv s' ∧
                KiPauseHon pv ∧ KiStHon s'
          | false :: respBits =>
              respBits.length ≤ nQ ∧
              ∃ s', P0.Inv₁ k (Function.update rem kk (rem kk - 1)) snap' s' ∧
                P0.Reach₁ k (Function.update rem kk (rem kk - 1)) s' ∧ KiStHon s'
          | [] => False)
      (fun out c v hoAns hvw hvg hrel => by
        have ht1 := hTch.2.2.2.1 k rem snap s t kk hk hrem hq hs hr hT hoAns
        have hreach := P0.reachPre k rem s t kk hk hrem hq hr v hvg
        have hhon := hHonPre s t hq hsH v hvw
        refine ⟨ht1.1, ht1.2, ?_⟩
        rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
        · obtain ⟨resp, hout, hdec, hinv⟩ := hrel
          have hout' : out = false :: resp := hout
          subst hout'
          have hpre' : resp = BitCodec.encode ((keyIndGame S).decR t resp) := ht1.2
          rw [hdec] at hpre'
          have hno := kiShcr_noDh_pre S b hw0 s ((pqKeyIndCodec S).qenc t) hvg
          have hlen : resp.length ≤ nQ := by
            rw [hpre']
            exact keyIndRdec_honest_encode_len_le hnQ_min t hno hhon.1
          exact ⟨hlen, s', hinv, hreach, hhon.2⟩
        · obtain ⟨chBits, hout, -, hinv⟩ := hrel
          have hout' : out = true :: chBits := hout
          subst hout'
          exact ⟨pv, s', hinv, hreach, hhon.1, hhon.2⟩) p hp
    obtain ⟨out, snap'⟩ := p
    rcases out with _ | ⟨_ | _, bs⟩
    · exact h1.2.1
    · exact ⟨h1.2.1, h1.2.2.1, h1.1, h1.2.2.2⟩
    · exact ⟨trivial, h1.1, h1.2.2⟩
  · obtain ⟨hT, pv, s, hs, hr, hpH, hsH⟩ := hP
    have hfit := hIn₂ ch x₂ hx₂
    exact evalRAMPhase_honest_where_ki hw0 _ _ 0 snap _ _ _ _ _
      (P0.res rem t snap pv s hs hr x₂ hfit) qiRes
      (fun out snap' =>
        out = BitCodec.encode ((shcrWire (keyIndGame S)).game.decR t out) ∧
          out.length ≤ nQ ∧
          (∀ a ∈ snap'.touched, a < B) ∧
          ∃ x₂, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n ∧
            ∃ s, P0.Inv₂ x₂ b.q_total rem snap' s ∧ P0.Reach₂ x₂ b.q_total rem s ∧ KiStHon s)
      (fun out c v hoAns hvw hvg hrel => by
        have ht1 := hTch.2.2.2.2.1 rem t snap pv s hs hr hT x₂ hfit hoAns
        have hhon := hHonRes pv s x₂ hsH hpH v hvw
        have hno := kiShcr_noDh_res S b hw0 x₂ v hvg
        have hlen : out.length ≤ nQ := by
          have heq := ht1.2
          rw [hrel.1] at heq
          rw [heq]
          exact keyIndRdec_honest_encode_len_le hnQ_min t hno hhon.1
        exact ⟨ht1.2, hlen, ht1.1, x₂, hfit, v.2, hrel.2, P0.reachRes rem t pv s hr x₂ hfit v hvg,
          hhon.2⟩) p₁ hp₁
  · obtain ⟨hT, x₂, hfit, s, hs, hr, hsH⟩ := hG
    exact evalRAMPhase_honest_where_ki hw0 _ _ 0 snap _ _ _ _ _
      (P0.post x₂ k rem snap s t kk hk hrem hq hs hr) qiPost
      (fun out snap' =>
        out = BitCodec.encode ((shcrWire (keyIndGame S)).game.decR t out) ∧
          out.length ≤ nQ ∧
          (∀ a ∈ snap'.touched, a < B) ∧
          ∃ x₂, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n ∧
            ∃ s, P0.Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) snap' s ∧
              P0.Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) s ∧ KiStHon s)
      (fun out c v hoAns hvw hvg hrel => by
        have ht1 := hTch.2.2.2.2.2.2 x₂ k rem snap s t kk hk hrem hq hs hr hT hoAns
        have hhon := hHonPost s t hq hsH v hvw
        have hno := kiShcr_noDh_post S b hw0 s ((pqKeyIndCodec S).qenc t) hvg
        have hlen : out.length ≤ nQ := by
          have heq := ht1.2
          rw [hrel.1] at heq
          rw [heq]
          exact keyIndRdec_honest_encode_len_le hnQ_min t hno hhon.1
        exact ⟨ht1.2, hlen, ht1.1, x₂, hfit, v.2, hrel.2,
          P0.reachPost x₂ k rem s t kk hk hrem hq hr v hvg, hhon.2⟩) p hp

set_option linter.style.haveILetI false in
/-- **`Arm2ChainHonest` for `(canonKeyIndHeadlineReds S b w n).shcr`** at ANY
`ramWireMin ≤ nQ`, `nQ ≤ 2 ^ 20`, `nQ ≤ keyIndNIO n` (**zero `ramWireMax` symbol!**). -/
theorem kiShcr_chainHonest_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ_min : ramWireMin ≤ nQ)
    (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    Arm2ChainHonest S b w nQ (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr := by
  let hw0 : 0 < w := kiShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hPL : Arm2PhaseLeaves S b w nQ (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr (fun _ => True) := by
    rw [canonKeyIndHeadlineReds_of_ge64 S b h.hw64 n]
    exact (kiShcr_phaseFactsQ_at h hnQ hnQ_io).toPhaseLeavesQ
      (kiShcr_arm2QFit_at h hnQ hnQ_io) (kiShcr_runFactsQ_at h hnQ hnQ_io)
  exact arm2ChainHonest_of_leaves hPL (kiShcr_honestLeaves_at h hnQ_min hnQ hnQ_io)

/-! ## 2. Concrete `KeyInd` Query-Structure Bound & `ramWireMax`-Free Core Theorems -/

attribute [local irreducible] canonKiShcrHR2

private theorem allGameQueries_of_fit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t : G.Domain => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
    rcases q with u | _
    · exact fun v => ih v (h v)
    · exact ⟨h.1, fun v => ih v (h.2 v)⟩

private theorem keyIndAdv_kindBoundB {S : Setup} {b : QueryBudget} {nQ : ℕ}
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit nQ A.1.run) :
    ∀ kk : Fin 2, IsQueryBoundP A.1.run (isGameKindB (keyIndGame S) kk) (keyIndKindCounts b kk) := by
  obtain ⟨_, hKind, _⟩ := keyIndBoundedAdv_advGameBounded A hFit
  intro kk
  exact isQueryBoundP_mono_pred A.1.run
    (fun q hq => by
      cases q with
      | inl _ => cases hq
      | inr t =>
        simp only [isGameKindB] at hq
        simp only [isGameKind]
        exact decide_eq_true hq)
    (hKind kk)

set_option linter.style.haveILetI false in
private theorem kernelSim2_mono_yok {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    {I : Iface pqAtomicSig PrimBaseSpec}
    {B_ws : WireSec primSpec PrimBaseSpec I} {f : SampFn I}
    {Ans : AnsPred I} {Cd : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : Ty pqAtomicSig}
    {Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out}
    {YOK₁ YOK₂ : rIn2.denote → Prop}
    (hY : ∀ y, YOK₂ y → YOK₁ y)
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec rIn.denote ch.denote rIn2.denote
      Unit Bool out.denote}
    {R : TwoStageRAMTransducer} {w qFuel : ℕ}
    {oa : OracleComp (unifSpec + G) Bool} {x₁ : rIn.denote}
    (hSim : KernelSim2 B_ws f Ans Rd YOK₁ wire R w qFuel oa x₁) :
    KernelSim2 B_ws f Ans Rd YOK₂ wire R w qFuel oa x₁ := by
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  obtain ⟨RelMid, hC, h2⟩ := hSim
  exact ⟨RelMid, hC, fun mid m hm y hy => h2 mid m hm y (hY y hy)⟩

private theorem shcrIn₂_fit_of_shcrYOK {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (n : ℕ) (y : Bytes × Bytes)
    (hy : shcrYOK P y) :
    ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n := by
  obtain ⟨pk', r', hEnc⟩ := hy
  obtain ⟨hy1, hy2⟩ := hP.toWellFormedPrimitivesδ.kemEncaps_len pk' r' y.1 y.2 hEnc
  exact shcrIn₂_fit (keyIndGame S) n [] y ⟨hy1, hy2⟩

theorem ki_shcr_queryCaps_of_kernelSim2 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w) (R : TwoStageRAMTransducer)
    (hSim : ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KeyIndAdvOK S (clampBudget b) oa →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths
            (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ nIO)
          (shcrWire (keyIndGame S)) R w b.q_total oa x₁) :
    Arm2QueryCap b w n nIO (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) R (KeyIndAdvOK S (clampBudget b)) := by
  refine ⟨fun x₁ x₂ hx₁ hx₂ oa hAGB hAdvOK => ?_⟩
  let Rd0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  let fp := pqBaseSampFn w hw
  have hQ0 : Rd0.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
    (totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b)
  have h1 := totalQueries_reSampR2 (f := fp) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total
  have h2 := CanonComp.canonAuthPrimR2_totalQueries tightWidths
    (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight)
    (fun _ => rfl) (pqPrimToAuthR2 Rd0) b.q_total
  have h3 := pqPrimToAuthR2_totalQueries Rd0 b.q_total
  have hTot : (reSampR2 fp (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))).totalQueries
      (I := reSampI pqAuthPrimIface fp)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
    Nat.le_trans (Nat.le_of_eq (h1.trans (h2.trans h3))) hQ0
  exact res2_prim_queryCaps_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths) fp
    (keyIndNativePrimAns keyIndAnsCap) (fun _ _ => True)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0)) (shcrWire (keyIndGame S))
    R w b.q_total (primQueryBudget S b) hTot
    (fun g x a _ ha => keyIndNativePrimAns_of_shortAnsAt g x a ha)
    oa hAGB.1 x₁ x₂ hx₂
    (PqCanonQueryCaps.kernelSim2Q_true_of_kernelSim2 (pqAuthPrimWireSecW tightWidths) fp
      (keyIndNativePrimAns keyIndAnsCap) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
      (shcrWire (keyIndGame S)) R w b.q_total oa x₁
      (hSim x₁ x₂ hx₁ hx₂ oa hAGB hAdvOK))

/-! ## 3. Exact `#13` (`PQ-KI-SIM-shcr`) Exports -/

/-- **1. `#13` (`PQ-KI-SIM-shcr`) `kiShcr_kernelSim2_closed`** with `{w n : ℕ}` implicit, matching
`CanonKeyIndKernelSimH.shcr_kernel` (`PqCanonSimHoles.lean:2533`). -/
theorem kiShcr_kernelSim2_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (pk sk : Bytes) (hkp : ShcrIn₁Honest (pk, sk))
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths
        (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S))
      (canonKeyIndHeadlineReds S b w n).shcr w b.q_total A.1.run (pk, sk) :=
  kernelSim2_mono_yok (shcrIn₂_fit_of_shcrYOK hP S n)
    ((kiShcr_strongPhasesQ_at (KiShcrWidthHyps.ofUnboundedSide hs hb) hs.2.2.1
      (keyIndNIO_ge_n n)).toKernelSim2At (by have := hs.1.1; omega)
      (shcrIn₁_fit (keyIndGame S) n (pk, sk) hkp)
      (allGameQueries_of_fit hFit)
      (keyIndAdv_kindBoundB A hFit))

/-- **3. `#13` (`PQ-KI-SIM-shcr`) `kiShcr_shcr_kernel_closed`** with `(w n : ℕ)` explicit, matching
the `hshcr` premise of `CanonKiSimCloseT.keyIndSimHoleHypsT_of_shcr_closed` directly! -/
theorem kiShcr_shcr_kernel_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (pk sk : Bytes) (hkp : ShcrIn₁Honest (pk, sk))
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths
        (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S))
      (canonKeyIndHeadlineReds S b w n).shcr w b.q_total A.1.run (pk, sk) :=
  kiShcr_kernelSim2_closed S b hs hb A hFit pk sk hkp P hP

/-! ## 4. Exact SC7p / `#3` (`PQ-KI-RES-shcr`) Exports -/

/-- **1. `kiShcrCH_closed` (matches SC7p `hShcrCH`).** -/
theorem kiShcrCH_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr :=
  kiShcr_chainHonest_at (KiShcrWidthHyps.ofUnboundedSide hs hb) hs.2.1 hs.2.2.1 (keyIndNIO_ge_n n)

/-- **1b. `kiShcrCH_closedT` (`canonKeyIndHeadlineRedsT` corollary).** -/
theorem kiShcrCH_closedT (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr := by
  rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
  exact kiShcrCH_closed S b w n hs hb

/-- **2. `kiShcrKernelSim2_closed` (matches SC7p `hShcrQC`).** -/
theorem kiShcrKernelSim2_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (x₁ x₂ : Bytes × Bytes)
    (hx₁ : ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ keyIndNIO n)
    (_hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hB : AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa)
    (_hOK : KeyIndAdvOK S (clampBudget b) oa) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total oa x₁ :=
  (kiShcr_strongPhasesQ_at (KiShcrWidthHyps.ofUnboundedSide hs hb) hs.2.2.1
    (keyIndNIO_ge_n n)).toKernelSim2At (by have := hs.1.1; omega) hx₁
    (allGameQueries_of_fit hB.2.2)
    (fun kk => isQueryBoundP_mono_pred oa
      (fun q hq => by
        cases q with
        | inl _ => cases hq
        | inr t => simp only [isGameKindB] at hq; simp only [isGameKind]; exact decide_eq_true hq)
      (hB.2.1 kk))

/-- **3. `kiShcrQC_closed` (`Arm2QueryCap` leaf for `KeyIndQueryCapHyps.shcr`).** -/
theorem kiShcrQC_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr
      (KeyIndAdvOK S (clampBudget b)) :=
  ki_shcr_queryCaps_of_kernelSim2 S b (by have := hs.1.1; omega)
    (canonKeyIndHeadlineReds S b w n).shcr
    (kiShcrKernelSim2_closed S b w n hs hb)

/-- **3b. `kiShcrQC_closedT` (`canonKeyIndHeadlineRedsT` corollary).** -/
theorem kiShcrQC_closedT (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr
      (KeyIndAdvOK S (clampBudget b)) := by
  rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
  exact kiShcrQC_closed S b w n hs hb

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline
