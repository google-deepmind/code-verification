/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn, eqOnAnsPred, deqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import PrefixFlatPhasePack, CompiledHaltedPrefixFlatForNative appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessMixMapsPurePreds, MPrimSessHonest, SessHonestAns appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap -- proof-setup: allow-public-import wrapHaltCap2, proj4 appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import RAMPhaseHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import FlatModelSpec, FlatModelWireOK, RAMKindBudgetAt, flatR2QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, bankSz appear in public signatures
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse -- proof-setup: allow-public-import SessMixMapsInPreds appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps -- proof-setup: allow-public-import dslMaps appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn appears in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appear in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appear in public signatures
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import gameRTrackHalted, sampledSessionPqrOf appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.TightAdviceAll

/-!
# Flat Bank-`0..3` Model → Session Concrete Instantiation (`FlatSessionPrologueModelInst`)

Untrusted, proofs only (`0` `CliElfLib` imports, `0` `sorry`, `std3` axioms only).
Wires `ModelTightAdviceClosed.compiledHaltedPrefixFlatForNative_tight28_closed`,
`FlatPrefixWrap.wrapHaltCap2`, `FlatSessionPrologue.flatModelSession_sessMixMapsPurePreds_on_cap`,
`FlatSessionPrologue.flatModelSession_honest_coupling_pred`, and
`TightAdviceAll.dynSessionFlatRelocCaps_tight33` into the unconditional flat Model Session leaf
theorem **`model_sessLeafMPrimBoundFlat_tight33_closed`**:

* **Advice bound:** `ramLinkFactor * D_A + 2 ^ 33` (`1 GiB`, exponent **`1`** on
  `ramLinkFactor = 2 ^ 10`, raw `ramLinkFactor * D_A + 7,324,345,026`).
* **Time bound:** existing unchanged `modelTimeSess S ℓ qep b qStart qs T_A n`.
* **Adversary memory bound:** existing unchanged `2 * 2 ^ (w - 4)` (`GameAdvRAMWithinAt`).

Also exports the shared `wrapHaltCap2 ℓ R` phase-pack builders (`flatPrefixWrap_spec_parts`,
`flatPrefixWrap_noAbortPred`, `flatPrefixWrap_kernel_coupling`, `flatPrefixWrap_sessMix_finish`)
reused verbatim by `FlatSessionPrologueCliInst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes SessAdv bhKindCounts bhModelSmDefault bhQueryKind
  configRefuseEarlyBobCorr paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp
  v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  modelAddrBudget modelGameAnsBudget modelSessMPrimCap modelStepCostMin modelTimeKi modelTimeSess
  mprimAnsBudget sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG
  modelCls modelDflt modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2
  prefixWire sessionRAMTimeMax sessionWireMin)
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt
  LawfulBitCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead
  ramCanonQueriesWhere ramInstrBits ramKindIO ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase ramRunWithin ramStepWithin ramTime restrictAnsAt runRAMHandleLoop runRAMStage1Loop
  runnerIOK specAnsAt stepFuel supportAnsAt wordsFor)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprimTightBudget
  mprim_shortAnsAt mprim_tightShortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  bhAnsBudgetTight_le_modelGameAnsBudget deqOnAnsPred eqOnAnsPred isBhDlOrIj
  modelGameAnsBudget_le_sessionGameAnsBound modelRAMWidthOK_comp_nIO_of_addrBudget
  modelTimeKi_le_comp_part n_le_sessionIOBound restrictAnsPred sessMPrimLeafPredsEqOn specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (sessionTracked_bias_le_redsHalted targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (shortAnsNonemptyAt_mprim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
  (CompiledHaltedPrefixFlatForNative PrefixChainHonestPauseOK PrefixFlatPhasePack
  PrefixStage1LoopHonestPauseOK flatPrefixQBufOK1 flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHonestRespPred RAMStage1LoopHonestRespPred RAMStage2PausedHonestRespPred
  RAMStage2PostLoopHonestRespPred SessHonestAns SessMixMapsPurePreds
  deq_bind_of_joint modelSessChalPreds reSampR2_joint_prefixRed
  sessHonestAnsBudget_eq_bhAnsBudgetTight
  sessMPrimLeafPredsEqOn_closedW sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
  (compiledHaltedPrefixFlatForNative_tight28_closed)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (
  bhDfltWF bhDfltWF_short_and_wf encode_bhRange_pos
  sessNoneDflt sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds gameRTrackHalted_deq_of_honestBound
  prefixStage_runTrack_deq_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap (
  advGameBounded_of_bhTargetAdvPerInstanceBounded isQueryBoundP_restrictAnsPred_of_deqOnAnsPred
  mkBCap mkBCap_spec)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (liftRegs4
  liftRegs4_phaseHaltsFlat_and_canon evalRAMPhase_liftRegs4 mapMidSnap proj4 proj4_empty
  wrapHaltCap2 wrapHaltCap2_static_bounds wrapHaltCapByTag_phaseHaltsFlat_and_honest
  wrapHaltCapConst_phaseHaltsFlat_and_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologue (flatModelSessGlue
  flatModelSession_honest_coupling_pred flatModelSession_sessMixMapsPurePreds_on_cap)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  flatRShift ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelSpec
  FlatModelWireOK RAMKindBudgetAt flatModelAdvQCost flatModelDispR flatModelPrimStepCost
  flatModelProlLen flatModelRemTime flatModelSessStepCost flatModelStage1Fixed
  flatModelTotalTime flatR2QBufOK ramKindBudgetAt_of_isQueryBoundP)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (flatModelSubLen)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred
  eqOnAnsPred_of_eqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded supportHonest)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  ramInstrBits_ge_six wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainGeom_of_widthOK
  sessionChainSlotWords)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
  (dynSessionRAMRedsTight_phaseSpecs_closed_ans)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed (exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressAdvProg_spec
  compressRAMProgram compressedRegs compressedRegs_le_four_mul
  sessionRedsPhaseSpecs_to_allCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAnsBudget_le)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (shortAnsNonemptyAt_sessGA)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.TightAdviceAll (dynSessionFlatRelocCaps_tight33
  dynSessionFlatRelocCaps_tight33_maxPathReloc_le)

/-! ## §1. Basic Shared Codec, Monotonicity, & Geometry Helpers -/

section SharedHelpers

theorem lawful_bhGA_domain (S : Setup) (ℓ : ℕ) : LawfulBitCodec (BhGA S ℓ).Domain := by
  refine lawfulBitCodec_sum
    (lawfulBitCodec_sum
      (Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndQuery S) ?_) ?_
  · intro q rest
    cases q with
    | startDR sid =>
        change Option.map (fun x => (CryptoVerification.E2E.BHDRCtlQuery.startDR x.1, x.2))
            (BitCodec.decode (BitCodec.encode sid ++ rest)) =
          some (CryptoVerification.E2E.BHDRCtlQuery.startDR sid, rest)
        rw [Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_sessionId S sid rest]
        rfl
  · intro p rest
    rcases p with ⟨i, sq⟩
    change (do
      let a ← BitCodec.decode (α := ℕ) ((BitCodec.encode i ++ BitCodec.encode sq) ++ rest)
      let b ← BitCodec.decode (α := (SessGA ℓ).Domain) a.2
      some ((a.1, b.1), b.2)) = some ((i, sq), rest)
    rw [List.append_assoc,
      Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_nat i (BitCodec.encode sq ++ rest)]
    dsimp only [bind, Option.bind]
    rw [lawful_sessG_domain ℓ sq rest]

theorem bhGA_encode_pos (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain) :
    0 < (BitCodec.encode gq).length := by
  rcases gq with a | b
  · change 0 < (false :: BitCodec.encode a).length; simp
  · change 0 < (true :: BitCodec.encode b).length; simp

theorem bhGA_encode_cons (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain) :
    ∃ (b : Bool) (tl : List Bool),
      BitCodec.encode gq = b :: tl ∧
      bhAnsBudgetTight S ℓ gq ≤ (if b then 18 * ℓ + 2 ^ 26 else 2 ^ 17) ∧
      (¬ isBhDlOrIj gq → bhAnsBudgetTight S ℓ gq = if b then 18 * ℓ + 2 ^ 26 else 2 ^ 17) := by
  rcases gq with (kq | sq) | ⟨i, smq⟩
  · exact ⟨false, BitCodec.encode (Sum.inl kq : _ ⊕ _), rfl, le_rfl, fun _ => rfl⟩
  · exact ⟨false, BitCodec.encode (Sum.inr sq : _ ⊕ _), rfl, le_rfl, fun _ => rfl⟩
  · refine ⟨true, BitCodec.encode (i, smq), rfl, ?_, ?_⟩
    · rcases smq with (((_ | _) | _) | _) | _ <;>
        (dsimp only [bhAnsBudgetTight]; simp only [↓reduceIte]; omega)
    · rcases smq with (((_ | _) | _) | _) | _
      · exact fun _ => rfl
      · exact fun _ => rfl
      · exact fun h => False.elim (h trivial)
      · exact fun h => False.elim (h trivial)
      · exact fun _ => rfl

theorem bhGA_encode_sigma_eq (S : Setup) (ℓ : ℕ) (gq : (BhGA S ℓ).Domain)
    (a : (BhGA S ℓ).Range gq) :
    letI : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) :=
      _root_.MainSecurity.OracleRangeCodec.codec
    BitCodec.encode (⟨gq, a⟩ : Σ q', (BhGA S ℓ).Range q') =
      BitCodec.encode gq ++ BitCodec.encode a := by
  rcases gq with (kq | sq) | ⟨i, smq⟩
  · rfl
  · rfl
  · rcases smq with (((_ | _) | _) | _) | _ <;>
      simp only [BitCodec.encode, List.cons_append, List.append_assoc]

theorem shortAnsNonemptyAt_bh {S : Setup} {ℓ : ℕ} {ansB : (BhGA S ℓ).Domain → ℕ}
    (hTight : ∀ q, bhAnsBudgetTight S ℓ q ≤ ansB q) :
    ShortAnsNonemptyAt (BhGA S ℓ) ansB := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
    _root_.MainSecurity.OracleRangeCodec.codec
  intro gq
  refine ⟨bhDfltWF S ℓ gq, ?_⟩
  change ShortAnsAt (BhGA S ℓ) ansB gq (bhDfltWF S ℓ gq)
  have h0 := (bhDfltWF_short_and_wf 64 S ℓ gq).1
  have hle := hTight gq
  unfold ShortAnsAt at h0 ⊢
  omega

theorem ramWidthOK_lt_two_pow {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

theorem ramWidthOK_mono {w M₁ M₂ n₁ n₂ : ℕ} (hM : M₁ ≤ M₂) (hn : n₁ ≤ n₂)
    (hW : RAMWidthOK w M₂ n₂) : RAMWidthOK w M₁ n₁ :=
  le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) hW

theorem post_of_stepAt_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSt : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ supportAnsAt (spec := spec) ansW
      (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)) :
    memOK pr.2.touched ∧ post pr.1 pr.2 := by
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p T Q S ansW memOK post fuel c →
      ∀ o ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c),
      ∃ out c', o = some (out, c') ∧ memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ := by
    intro fuel
    induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨_, _, _, _, _, hst⟩ o ho
        unfold ramRunWithin supportAnsAt at ho
        rw [simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hStMem, hCont⟩ := ho
        have hStep := hst st hStMem
        cases st with
        | fault => exact False.elim hStep
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont
            exact ⟨out, c', hCont, hStep.2.2.2.1, hStep.2.2.2.2⟩
        | next c' => exact ih c' hStep o hCont
  obtain ⟨c₀, hLoad, hRun⟩ := hSt
  unfold evalRAMPhase ramRunPhase supportAnsAt at hpr
  rw [hLoad, simulateQ_bind, mem_support_bind_iff] at hpr
  obtain ⟨o, ho, hpr'⟩ := hpr
  obtain ⟨out, c', rfl, hm, hp⟩ := go T c₀ hRun o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr'
  subst hpr'
  exact ⟨hm, hp⟩

private theorem isQueryBoundP_q_bind_iff {ι : Type} {W : OracleSpec.{0, 0} ι} {α : Type}
    (t : W.Domain) (mx : W.Range t → OracleComp W α) (p : W.Domain → Prop) [DecidablePred p] (n : ℕ) :
    IsQueryBoundP ((query (spec := W) t : OracleComp W (W.Range t)) >>= mx) p n ↔
      (¬p t ∨ 0 < n) ∧ ∀ u, IsQueryBoundP (mx u) p (if p t then n - 1 else n) :=
  isQueryBoundP_query_bind_iff p t mx n

private theorem simulateQ_query_loc {ι : Type} {W : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (so : QueryImpl W m) (t : W.Domain) :
    simulateQ so (query (spec := W) t) = so t := by
  simp [OracleSpec.query]

private theorem simulateQ_unifBridge_loc {ι : Type} (W : OracleSpec.{0, 0} ι) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    simulateQ (_root_.MainSecurity.RAMBound.unifBridge W).toQueryImpl oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | wq
      · exact bind_congr fun r => ih r
      · exact bind_congr fun r => ih r

private def capSessQueries {ℓ : ℕ} {α : Type} (dflt : α) :
    ℕ → OracleComp (unifSpec + SessGA ℓ) α → OracleComp (unifSpec + SessGA ℓ) α
  | _, .pure a => pure a
  | n, .queryBind (.inl u) mx =>
      liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>= fun r =>
        capSessQueries dflt n (mx r)
  | 0, .queryBind (.inr _) _ => pure dflt
  | n + 1, .queryBind (.inr sq) mx =>
      liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>= fun r =>
        capSessQueries dflt n (mx r)

private theorem capSessQueries_qb {ℓ : ℕ} (dflt : Bool) :
    ∀ (n : ℕ) (X : SessAdv ℓ),
      MakesAtMostQueries (capSessQueries dflt n X) n := by
  intro n X
  unfold MakesAtMostQueries
  induction X using OracleComp.inductionOn generalizing n with
  | pure a =>
      change IsQueryBoundP (pure a) _ n
      exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      rcases q with u | sq
      · change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>=
          fun r => capSessQueries dflt n (mx r)) _ n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => by simpa using ih r n⟩
      · cases n with
        | zero =>
            change IsQueryBoundP (pure dflt) _ 0
            exact isQueryBoundP_pure _ _ _
        | succ m =>
            change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>=
              fun r => capSessQueries dflt m (mx r)) _ (m + 1)
            rw [isQueryBoundP_query_bind_iff]
            exact ⟨Or.inr (Nat.succ_pos m), fun r => by simpa using ih r m⟩

private theorem capSessQueries_eqOnAnsPred {ℓ : ℕ} {α : Type} (dflt : α)
    (P : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop) :
    ∀ (n : ℕ) (X : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) P) X)
        (fun q => q matches .inr _) n →
      eqOnAnsPred (spec := SessGA ℓ) P (capSessQueries dflt n X) X := by
  intro n X
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => intro _; rfl
  | query_bind q mx ih =>
      intro hQB
      rcases q with u | sq
      · change simulateQ (restrictAnsPred P)
            (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>=
              fun r => capSessQueries dflt n (mx r)) =
          simulateQ (restrictAnsPred P)
            (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)) >>= mx)
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hQB ⊢
        rw [isQueryBoundP_q_bind_iff] at hQB
        exact bind_congr fun r => ih r n (by simpa using hQB.2 r)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
        rw [isQueryBoundP_q_bind_iff] at hQB
        have hPos : 0 < n := hQB.1.resolve_left (by simp)
        cases n with
        | zero => omega
        | succ m =>
            change simulateQ (restrictAnsPred P)
                (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>=
                  fun r => capSessQueries dflt m (mx r)) =
              simulateQ (restrictAnsPred P)
                (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)) >>= mx)
            simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
            refine bind_congr fun a => ih a.1 m ?_
            simpa using hQB.2 a

theorem gameRTrackHalted_deq_of_bothHonest {Pt : Type} (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (qep qMax : ℕ)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (s : BitVec 256) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A₁ A₂ : SessAdv ℓ)
    (hq₁ : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) A₁).IsQueryBoundP
      (fun q => q matches .inr _) qMax)
    (hq₂ : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) A₂).IsQueryBoundP
      (fun q => q matches .inr _) qMax)
    (hDeq : deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁ A₂) :
    gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₁ =ᵈ
      gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₂ := by
  let A₁' := capSessQueries false qMax A₁
  have hEq1 : eqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁' A₁ :=
    capSessQueries_eqOnAnsPred false (SessHonestAns ℓ) qMax A₁ hq₁
  have h1 := gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep qMax hq32 s
    decT encT A₁' A₁ (capSessQueries_qb false qMax A₁) hq₁
    (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEq1)
  have h2 := gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep qMax hq32 s
    decT encT A₁' A₂ (capSessQueries_qb false qMax A₁) hq₂
    ((Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEq1).trans hDeq)
  exact h1.symm.trans h2

private theorem mem_support_liftM_probComp {ι : Type} {W : OracleSpec ι} {α : Type}
    (c : ProbComp α) : ∀ y ∈ support (liftM c : OracleComp (unifSpec + W) α), y ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => intro y hy; simpa using hy
  | query_bind u my ih =>
      intro y hy
      change y ∈ support (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) >>=
        fun r => (liftM (my r) : OracleComp (unifSpec + W) α)) at hy
      rw [mem_support_bind_iff] at hy
      obtain ⟨r, _, hr⟩ := hy
      change y ∈ support (liftM (OracleSpec.query (spec := unifSpec) u) >>= my)
      rw [mem_support_bind_iff]
      exact ⟨r, by simp, ih r y hr⟩

theorem ramRunHaltsFlat_mono_Q {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q₁ Q₂ S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hQ : Q₁ ≤ Q₂) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q₁ S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q₂ S ansBudget memOK post fuel qP qG wP c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, c, ⟨ht, hq, htc, hm, hpre, hst⟩ => by
      refine ⟨ht, hq.trans hQ, htc, hm, ?_, fun st hmem => ?_⟩
      · unfold MainSecurity.ramQueryPreOK at hpre ⊢
        cases hp : p[c.pc]? with
        | none => trivial
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                rw [hp] at hpre
                exact ⟨hpre.1.trans hQ, hpre.2.1, hpre.2.2⟩
            | _ => trivial
      · have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsFlat_mono_Q hQ h
        | halt out c' => exact ⟨h.1, h.2.1.trans hQ, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem flatModelWireOK_prefixWire {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (dfltCtx : PrefixCtx) (hDflt : dfltCtx = (CryptoVerification.E2E.bhIdKeyOf [],
      CryptoVerification.E2E.bhIdKeyOf [], 0)) :
    FlatModelWireOK (prefixWire S ℓ Pt) dfltCtx := by
  subst hDflt
  exact
    { hIn1Enc := rfl
      hAInDec := fun _ => rfl
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hIn2Enc := fun _ => rfl
      hOutDec := fun _ => rfl
      hChDec := fun _ => rfl
      hGameEnc := fun _ => rfl }

theorem ramPhaseCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {qBufOK₁ qBufOK₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rl bs, qBufOK₁ rl bs → qBufOK₂ rl bs)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK₁ p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere spec w qBufOK₂ p T ansBudget snap bs := by
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK₁ p T ansBudget fuel c →
      ramCanonQueriesWhere spec w qBufOK₂ p T ansBudget fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ _; trivial
    | succ fuel ih =>
        intro c ⟨hHd, hSt⟩
        refine ⟨?_, fun st hst => ?_⟩
        · cases hp : p[c.pc]? with
          | none => trivial
          | some instr =>
              cases instr with
              | query ptr len outR outLen =>
                  rw [hp] at hHd
                  exact fun hPre => hImp _ _ (hHd hPre)
              | _ => trivial
        · have h' := hSt st hst
          cases st with
          | next c' => exact ih c' h'
          | _ => trivial
  exact fun c₀ hL => go T c₀ (h c₀ hL)

theorem ramPhaseHaltsStepAt_mono_S_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S₁ S₂ : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hS : S₁ ≤ S₂) (hMem : ∀ s, memOK₁ s → memOK₂ s)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S₁ ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S₂ ansBudget memOK₂ post snap bs := by
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p T Q S₁ ansBudget memOK₁ post fuel c →
      ramRunHaltsAt spec w p T Q S₂ ansBudget memOK₂ post fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨ht, hq, htc, hm, hpre, hst⟩
        refine ⟨ht, hq, htc.trans hS, hMem _ hm, ?_, fun st hmem => ?_⟩
        · unfold MainSecurity.ramQueryPreOK at hpre ⊢
          cases hp : p[c.pc]? with
          | none => trivial
          | some instr =>
              cases instr with
              | query ptr len outR outLen =>
                  rw [hp] at hpre
                  exact ⟨hpre.1, hpre.2.1.trans hS, hMem _ hpre.2.2⟩
              | _ => trivial
        · have h' := hst st hmem
          cases st with
          | fault => exact h'
          | next c' => exact ih c' h'
          | halt out c' => exact ⟨h'.1, h'.2.1, h'.2.2.1.trans hS, hMem _ h'.2.2.2.1, h'.2.2.2.2⟩
  obtain ⟨c₀, hL, hR⟩ := h
  exact ⟨c₀, hL, go T c₀ hR⟩

theorem flatPrefixQBufOK1_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ n_sess : ℕ)
    {rl : ℕ} {bs : List Bool} (h : flatPrefixQBufOK1 Pt ℓ rl bs) :
    flatR2QBufOK Pt ℓ n_sess (fun _ => True) false rl bs :=
  Or.inl h

theorem flatPrefixQBufOK2_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ n_sess : ℕ)
    {rl : ℕ} {bs : List Bool} (h : flatPrefixQBufOK2 Pt ℓ n_sess rl bs) :
    flatR2QBufOK Pt ℓ n_sess (fun _ => True) true rl bs := by
  rcases h with h1 | ⟨sq, hLen, hRl, hBs⟩
  · exact Or.inl h1
  · exact Or.inr ⟨rfl, sq, trivial, hLen, hRl, hBs⟩

private theorem stepFuel_add_const {ιG : Type} {G : OracleSpec ιG}
    (w c : ℕ) (tMax : ℕ) (tK : List ℕ) (game : _root_.MainSecurity.GameWireCodec G) (gq : G.Domain) :
    stepFuel w (tMax + c) (tK.map (· + c)) game gq = stepFuel w tMax tK game gq + c := by
  unfold stepFuel
  cases tK with
  | nil => rfl
  | cons hd tl =>
      have hGetD : ∀ (l : List ℕ) (k d : ℕ), (l.map (· + c)).getD k (d + c) = l.getD k d + c := by
        intro l; induction l with
        | nil => intro k d; simp
        | cons x xs ih => intro k d; cases k with | zero => simp | succ k' => simp only [List.getD_cons_succ]; exact ih k' d
      have hG := hGetD (hd :: tl) (game.kind gq) tMax
      simp only [List.map_cons] at hG ⊢; rw [hG]; omega

theorem stepFuel_wrapHaltCap2_pre {ιG : Type} {G : OracleSpec ιG}
    (ℓ w : ℕ) (R : TwoStageRAMTransducer) (game : _root_.MainSecurity.GameWireCodec G)
    (gq : G.Domain) :
    stepFuel w (wrapHaltCap2 ℓ R).tPre (wrapHaltCap2 ℓ R).tPreK game gq =
      stepFuel w R.tPre R.tPreK game gq + 16 :=
  stepFuel_add_const w 16 R.tPre R.tPreK game gq

theorem stepFuel_wrapHaltCap2_post {ιG : Type} {G : OracleSpec ιG}
    (ℓ w : ℕ) (R : TwoStageRAMTransducer) (game : _root_.MainSecurity.GameWireCodec G)
    (gq : G.Domain) :
    stepFuel w (wrapHaltCap2 ℓ R).tPost (wrapHaltCap2 ℓ R).tPostK game gq =
      stepFuel w R.tPost R.tPostK game gq + 16 :=
  stepFuel_add_const w 16 R.tPost R.tPostK game gq

theorem stepFuel_le_kindMax {ιG : Type} {G : OracleSpec ιG}
    {w nIO : ℕ} {tMax : ℕ} {tK : List ℕ} {game : _root_.MainSecurity.GameWireCodec G}
    (hLen : tK.length = 2) {gq : G.Domain} {k : Fin 2}
    (hKind : game.kind gq = k.val) (hQ : (game.encQ gq).length ≤ nIO) :
    stepFuel w tMax tK game gq ≤ tK.getD k.val 0 + ramKindIO w nIO := by
  unfold stepFuel ramKindIO
  cases hL : tK with
  | nil => rw [hL] at hLen; simp at hLen
  | cons hd tl =>
      rw [hL] at hLen
      have hKlt : k.val < (hd :: tl).length := by omega
      have hGetEq : (hd :: tl).getD k.val tMax = (hd :: tl).getD k.val 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hKlt, Option.getD_some]
      dsimp only
      rw [hKind, hGetEq]
      exact le_trans (Nat.min_le_right _ _)
        (Nat.add_le_add_left (Nat.mul_le_mul_left runnerIOK
          (Nat.add_le_add_right (Nat.div_le_div_right hQ) 1)) _)

theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (_root_.MainSecurity.RAMInstr r)),
      (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: tl => by
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;>
        have := advQuerySitesAux_length_le (pc + 1) tl <;> omega

theorem pow_eq_sixteen_mul_bankSz {w : ℕ} (hw4 : 4 ≤ w) : 2 ^ w = 16 * bankSz w := by
  unfold bankSz
  calc 2 ^ w = 2 ^ (4 + (w - 4)) := by rw [Nat.add_sub_cancel' hw4]
    _ = 2 ^ 4 * 2 ^ (w - 4) := Nat.pow_add 2 4 (w - 4)
    _ = 16 * 2 ^ (w - 4) := rfl

theorem wordsFor_512_le_8 {w : ℕ} (hWin : RAMWordWindow w) : wordsFor w 512 ≤ 8 := by
  have hw0 := pos_of_ramWordWindow hWin
  have hw64 := hWin.1
  unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  have hDiv := Nat.div_lt_of_lt_mul (m := 512 + w - 1) (n := w) (k := 9) (by omega)
  omega

theorem fin2_update_sub1_sum (rem f : Fin 2 → ℕ) (ki : Fin 2) (hPos : 0 < rem ki) :
    Function.update rem ki (rem ki - 1) 0 * f 0 +
      Function.update rem ki (rem ki - 1) 1 * f 1 + f ki =
    rem 0 * f 0 + rem 1 * f 1 := by
  rcases ki with ⟨_ | _ | n, hn⟩
  · change 0 < rem 0 at hPos
    simp only [show (⟨0, hn⟩ : Fin 2) = 0 from rfl, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    cases h0 : rem 0 with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  · change 0 < rem 1 at hPos
    simp only [show (⟨1, hn⟩ : Fin 2) = 1 from rfl, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    cases h1 : rem 1 with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  · omega

theorem advDispFuel_le_of_len_le {r B k : ℕ} (hk : 1 ≤ k) (p : RAMProgram r)
    (hLen : p.length ≤ B) (hPow : B < 2 ^ k) :
    advDispFuel (advQuerySitesAux 0 p).length ≤ k :=
  advDispFuel_le_of_lt_pow hk (lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p).trans hLen) hPow)

theorem flatModelDispR_wrapHaltCap2_le {ℓ : ℕ} (R : TwoStageRAMTransducer)
    (hLen : (wrapHaltCap2 ℓ R).initP.length + (wrapHaltCap2 ℓ R).handlePreP.length +
      (wrapHaltCap2 ℓ R).chDoneP.length + (wrapHaltCap2 ℓ R).resumeP.length +
      (wrapHaltCap2 ℓ R).handlePostP.length + (wrapHaltCap2 ℓ R).finishP.length ≤ 2510000) :
    flatModelDispR (wrapHaltCap2 ℓ R) ≤ 22 := by
  have hPow22 : 2510000 < 2 ^ 22 := by decide
  have hk22 : 1 ≤ 22 := by decide
  unfold flatModelDispR
  refine max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
    (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
      (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
        (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
          (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
            (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)))))

theorem ramProgramBits_ge_six_mul_len {r : ℕ} (p : RAMProgram r) :
    6 * p.length ≤ ramProgramBits p := by
  have hSum : 6 * p.length ≤ (p.map ramInstrBits).sum := by
    induction p with
    | nil => simp
    | cons i tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hi := ramInstrBits_ge_six i
        omega
  unfold ramProgramBits; omega

theorem mprimFit_of_wExec_and_widthOK {Pt : Type} [BitCodec Pt]
    {ℓ w nIO M W_exec : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * M) nIO)
    (hWExec : 12 * W_exec ≤ M)
    (hBaseIO : 9 * ℓ + 2 ^ 23 + 1 ≤ nIO) :
    ∀ (pq : (MPrimGA ℓ Pt).Domain),
      let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
      wordsFor w qLen ≤ W_exec →
      Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
      ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
        let bits := BitCodec.encode
          (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
            (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        Fits w (w + bits.length) ∧ 1 + (MainSecurity.packBits w bits).length ≤ bankSz w := by
  have hw64 : 64 ≤ w := hWin.1
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hPowEq : 2 ^ w = 16 * bankSz w := pow_eq_sixteen_mul_bankSz (le_trans (by decide) hw64)
  have hWidthLt : (16 * M + nIO + 1) * (w + 1) < 16 * bankSz w := by
    have h := ramWidthOK_lt_two_pow hW
    omega
  have hM_mul : M * w < bankSz w := by
    have h1 : 16 * (M * w) ≤ (16 * M + nIO + 1) * (w + 1) := by nlinarith
    omega
  have hnIO_lt : 4 * nIO + 65 < bankSz w := by
    have h1 : (nIO + 1) * 65 ≤ (16 * M + nIO + 1) * (w + 1) := by nlinarith
    omega
  have hw_lt_bank : w < bankSz w := by
    have h1 : w + 1 ≤ (16 * M + nIO + 1) * (w + 1) := by nlinarith
    have h2 : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : w ≤ 192 := hWin.2
    omega
  intro pq qLen hWq
  have hqLenLe : qLen ≤ w * wordsFor w qLen := by
    unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have hDiv := Nat.div_add_mod (qLen + w - 1) w
    have hMod : (qLen + w - 1) % w ≤ w - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hw0)
    omega
  have h12q : 12 * qLen < bankSz w := by
    have h1 : 12 * qLen ≤ 12 * (w * wordsFor w qLen) := Nat.mul_le_mul_left 12 hqLenLe
    have h2 : 12 * (w * wordsFor w qLen) = w * (12 * wordsFor w qLen) := by ring
    have h3 : w * (12 * wordsFor w qLen) ≤ w * M :=
      Nat.mul_le_mul_left w (le_trans (Nat.mul_le_mul_left 12 hWq) hWExec)
    have h4 : w * M = M * w := Nat.mul_comm w M
    omega
  have hW_lt_bank : W_exec < bankSz w := by
    have h1 : 12 * W_exec ≤ M * w := le_trans hWExec (Nat.le_mul_of_pos_right M hw0)
    omega
  refine ⟨by unfold Fits; omega, by omega, fun a ha => ?_⟩
  intro bits
  have hBitsLen : bits.length = (BitCodec.encode (⟨pq, a⟩ :
      Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length + 1 := rfl
  have hQLenEq : qLen = (BitCodec.encode pq).length + 1 := rfl
  have hSh : (BitCodec.encode (⟨pq, a⟩ :
      Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length ≤
      (BitCodec.encode pq).length + mprimAnsBudget ℓ pq := ha
  have hBudget := mprimAnsBudget_le (Pt := Pt) ℓ pq
  have hBitsLe : bits.length ≤ 3 * qLen + nIO := by omega
  have hPackLe : (MainSecurity.packBits w bits).length ≤ bits.length := by
    rw [packBits_length hw0]
    exact wordsFor_le_self w bits.length
  refine ⟨by unfold Fits; omega, by omega⟩

theorem ramKindBudgetAt_of_evalOracleRAM_qb {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w T_A : ℕ} {p_A : RAMProgram r_A} {dOut : Bool}
    {ansG : G.Domain → ℕ} {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    (hQB : ∀ k : Fin K,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A ()))
        (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = k)) = true)
        (counts k)) :
    ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt G w p_A T_A ansG kindOf T_A counts c_A0 := by
  intro c_A0 hLoad
  refine ramKindBudgetAt_of_isQueryBoundP T_A counts c_A0 (fun k => ?_)
  have hK := hQB k
  unfold evalOracleRAM ramRunPhase at hK
  simp only [BitCodec.encode, hLoad, simulateQ_bind] at hK
  have hLeft : ∀ {ι : Type} {T : OracleSpec ι} {α β : Type}
      (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] {b : ℕ},
      IsQueryBoundP (M >>= N) p b → IsQueryBoundP M p b := by
    intro ι T α β M N p _
    induction M using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind i mx ih =>
        intro b h
        rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
  exact hLeft _ _ _ hK

theorem isQueryBoundP_restrictAnsAt_of_qb {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {α : Type} {ansG : G.Domain → ℕ}
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    {P' : (unifSpec + specAnsAt G ansG).Domain → Prop} [DecidablePred P']
    (hP : ∀ q, P' q ↔ match q with | .inl u => P (.inl u) | .inr gq => P (.inr gq))
    (X : OracleComp (unifSpec + G) α) :
    ∀ {B : ℕ}, IsQueryBoundP X P B →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG) X) P' B := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q mx ih =>
      intro B hX
      rw [isQueryBoundP_query_bind_iff] at hX
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change IsQueryBoundP
          ((OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inl u) :
              OracleComp (unifSpec + specAnsAt G ansG) _) >>= _) P' B
        rw [isQueryBoundP_query_bind_iff]
        have hIff := hP (.inl u)
        dsimp only at hIff
        refine ⟨hX.1.imp (fun h h' => h (hIff.1 h')) id, fun r => ?_⟩
        by_cases hp : P (.inl u)
        · simp only [hp, ↓reduceIte] at hX
          simp only [hIff.2 hp, ↓reduceIte]
          exact ih r (hX.2 r)
        · simp only [hp, ↓reduceIte] at hX
          have hp' : ¬ P' (.inl u) := fun h => hp (hIff.1 h)
          simp only [hp', ↓reduceIte]
          exact ih r (hX.2 r)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change IsQueryBoundP
          ((OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inr gq) :
              OracleComp (unifSpec + specAnsAt G ansG) _) >>= _) P' B
        rw [isQueryBoundP_query_bind_iff]
        have hIff := hP (.inr gq)
        dsimp only at hIff
        refine ⟨hX.1.imp (fun h h' => h (hIff.1 h')) id, fun a => ?_⟩
        by_cases hp : P (.inr gq)
        · simp only [hp, ↓reduceIte] at hX
          simp only [hIff.2 hp, ↓reduceIte]
          exact ih a.1 (hX.2 a.1)
        · simp only [hp, ↓reduceIte] at hX
          have hp' : ¬ P' (.inr gq) := fun h => hp (hIff.1 h)
          simp only [hp', ↓reduceIte]
          exact ih a.1 (hX.2 a.1)

end SharedHelpers

/-! ## §2. Shared `wrapHaltCap2 ℓ R` Amortized 5-Invariant Phase Pack (Model + CLI) -/

section SharedPrefixWrapSpec

/-- Remaining `MPrimGA` query-count obligation for `InvPre`. -/
@[expose] def flatWrapQPreNeed {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPreM 0) (pack.qPreM 1) +
      max pack.qC (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1)) + pack.qF ≤ qPRem) ∨
  (rem 0 * max (pack.qPreM 0) (pack.qPostM 0) + rem 1 * max (pack.qPreM 1) (pack.qPostM 1) +
      max pack.qC pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `InvPaused`. -/
@[expose] def flatWrapQPauNeed {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `InvPost`. -/
@[expose] def flatWrapQPostNeed {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qF ≤ qPRem)

/-- Per-kind wrapped step time ceiling for `wrapHaltCap2 ℓ R`. -/
@[expose] def flatWrapTKMax (w nIO : ℕ) (R : TwoStageRAMTransducer) (k : Fin 2) : ℕ :=
  max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w nIO + 16

/-- Shared 5 amortized invariants `(InvPre, InvPaused, InvDone, InvPost, InvFin)` for `wrapHaltCap2 ℓ R`. -/
@[expose] def flatWrapInvPre {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv1 fuel (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 +
    R.tCD + (R.tRes + 16) + R.tFin ≤ tRem ∧
  flatWrapQPreNeed pack fuel rem qPRem ∧
  rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) +
    max pack.wC pack.wR + pack.wF ≤ wPRem ∧
  wPRem ≤ W_R

@[expose] def flatWrapInvPaused {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (gq : (BhG S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.InvPau gq (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 +
    (R.tRes + 16) + R.tFin ≤ tRem ∧
  flatWrapQPauNeed pack rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wR + pack.wF ≤ wPRem ∧
  wPRem ≤ W_R

@[expose] def flatWrapInvDone {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (tRem qPRem wPRem : ℕ) (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv2 qTot (proj4 snap_w) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ W_R

@[expose] def flatWrapInvPost {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  pack.Inv2 fuel (proj4 snap_w) ∧
  rem 0 * flatWrapTKMax w nIO R 0 + rem 1 * flatWrapTKMax w nIO R 1 + R.tFin ≤ tRem ∧
  flatWrapQPostNeed pack fuel rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wF ≤ wPRem ∧
  wPRem ≤ W_R

@[expose] def flatWrapInvFin {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (tRem qPRem wPRem : ℕ) (snap_w : RAMSnapshot (wrapHaltCap2 ℓ R).r) : Prop :=
  (∃ m, pack.Inv2 m (proj4 snap_w)) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ W_R

/-- **Unified 6-Phase `RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere` Builder** for
`Rw := wrapHaltCap2 ℓ R` over `ansOut := bhAnsBudgetTight S ℓ` (serving both `FlatModelSpec` via
`bhAnsBudgetTight_le_sessionGameAnsBound` and `FlatCliSpec` directly!). -/
theorem flatPrefixWrap_spec_parts {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qTot S_R Q_R W_R T_split : ℕ)
    (counts : Fin 2 → ℕ) (R : TwoStageRAMTransducer) (flip : Bool)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hSR_bank : S_R ≤ bankSz w)
    (hKB : _root_.MainSecurity.RAMBound.RAMKindBudget2 R w nIO 2 counts T_split)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R) :
    let Rw := wrapHaltCap2 ℓ R
    let ws := prefixWire S ℓ Pt
    let T_R_tot := T_split + 16 * (counts 0 + counts 1 + 1)
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let nChMax := 18 * ℓ + 2 ^ 26
    -- 1. hInit
    (RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.initP Rw.tInit Rw.tInit (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ snap₀ tU qP qG wP =>
          qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_R ∧ wP ≤ W_R ∧
          flatWrapInvPre pack qTot counts (T_R_tot - tU) (Q_R - qP) (W_R - wP) snap₀)
        (RAMSnapshot.empty Rw.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.initP Rw.tInit ansChal (RAMSnapshot.empty Rw.r) []) ∧
    -- 2. hPre
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      flatWrapInvPre pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          match outBits with
          | true :: chBits =>
              chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              flatWrapInvPaused pack gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | false :: respBits =>
              respBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              flatWrapInvPre pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | [] => True)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.handlePreP tStep ansChal snap (BitCodec.encode gq)) ∧
    -- 3. hCD
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (b : Bool),
      flatWrapInvPre pack fuel rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.chDoneP Rw.tCD Rw.tCD (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun chBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
          flatWrapInvDone pack (tRem - tU) (qPRem - qP) (wPRem - wP) snap')
        snap [b] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.chDoneP Rw.tCD ansChal snap [b]) ∧
    -- 4. hRes
    (∀ (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r),
      flatWrapInvPaused pack gq rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.resumeP Rw.tRes Rw.tRes (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             flatWrapInvPost pack qTot rem (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap [flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.resumeP Rw.tRes ansChal snap [flip]) ∧
    -- 5. hPost
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      flatWrapInvPost pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePostP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             flatWrapInvPost pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.handlePostP tStep ansChal snap (BitCodec.encode gq)) ∧
    -- 6. hFin
    (∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (b : Bool),
      flatWrapInvFin pack tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.finishP Rw.tFin Rw.tFin (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
        snap [b, flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.finishP Rw.tFin ansChal snap [b, flip]) := by
  intro Rw ws T_R_tot ansChal nChMax
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hCap217_1 : Fits w (2 ^ 17 + 1) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
  have hCapSm_1 : Fits w (18 * ℓ + 2 ^ 26 + 1) := lt_of_lt_of_le (by omega) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hFlat1Head : ∀ rl bs, flatPrefixQBufOK1 Pt ℓ rl bs → bs.head? = some false := by
    rintro rl bs ⟨pq, rfl⟩; rfl
  have hSumT : R.tInit + R.tCD + (R.tRes + 16) + R.tFin +
      counts 0 * flatWrapTKMax w nIO R 0 + counts 1 * flatWrapTKMax w nIO R 1 ≤ T_R_tot := by
    have hKB' := hKB.2.2
    rw [Fin.sum_univ_two] at hKB'
    dsimp only [flatWrapTKMax, T_R_tot]
    simp only [Fin.val_zero, Fin.val_one] at hKB' ⊢
    have h0 : counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO + 16) =
        counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO) + 16 * counts 0 := by ring
    have h1 : counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO + 16) =
        counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO) + 16 * counts 1 := by ring
    omega
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) :=
    _root_.MainSecurity.OracleRangeCodec.codec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. initP
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hInit
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat, hCanW⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := RAMSnapshot.empty Rw.r)
      hH' hCnt hWds hCan
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_)
      (ramRunHaltsFlat_mono_Q
        hQLe hRun)⟩
    obtain ⟨htU, hqP, hwP, hqG, hInv1⟩ := h
    have hqG0 : qG = 0 := hqG hFlat1Head
    have hQPre : flatWrapQPreNeed pack qTot counts (Q_R - qP) := by
      rcases pack.hQSum with hU | hK
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hqP_le_QR : qP ≤ Q_R := by rcases pack.hQSum with hU | hK <;> omega
    have hWSum := pack.hWSum
    exact ⟨hqG0, by omega, hqP_le_QR, by omega, hInv1, by omega, hQPre, by omega, by omega⟩
  · -- 2. handlePreP
    intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
    obtain ⟨hInv1, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre fuel (proj4 snap) gq hInv1 hLen
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨bTag, tl, hEncEq, _, _⟩ := bhGA_encode_cons S ℓ gq
    have hStepEq : tStep = stepFuel w R.tPre R.tPreK ws.game gq + 16 :=
      stepFuel_wrapHaltCap2_pre ℓ w R ws.game gq
    have hStepLe : tStep ≤ flatWrapTKMax w nIO R (bhQueryKind gq) := by
      rw [hStepEq]
      have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPre) (game := ws.game)
        hKB.1 (k := bhQueryKind gq) rfl hLen
      dsimp only [flatWrapTKMax]
      omega
    have hH_rw : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game gq) Q (bankSz w) ansChal
        (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap' =>
          match outBits with
          | true :: chBits =>
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              pack.InvPau gq snap'
          | false :: respBits =>
              respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
              pack.Inv1 fuel snap' ∧
              respBits.length ≤ bhAnsBudgetTight S ℓ gq
          | [] => True)
        (proj4 snap) (bTag :: tl) := hEncEq ▸ hH'
    obtain ⟨hFlat, hCanW, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
      hw4 hCap217_1 hCapSm_1 hQLe hH_rw (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
    rw [← hEncEq, ← hStepEq] at hFlat hCanW
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hRun⟩
    obtain ⟨htU, hqP, hwP, hqG, hOut⟩ := h
    have hqG0 : qG = 0 := hqG hFlat1Head
    have hKi : bhQueryKind gq = 0 ∨ bhQueryKind gq = 1 := by
      generalize bhQueryKind gq = ki; fin_cases ki <;> simp
    have hRemUpd := fin2_update_sub1_sum rem (flatWrapTKMax w nIO R) (bhQueryKind gq) hRemPos
    have hWUpd :
        rem' 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem' 1 * max (pack.wPreM 1) (pack.wPostM 1) +
          pack.wPreM (bhQueryKind gq) ≤
        rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) := by
      have h := fin2_update_sub1_sum rem (fun k => max (pack.wPreM k) (pack.wPostM k))
        (bhQueryKind gq) hRemPos
      have hLe : pack.wPreM (bhQueryKind gq) ≤ max (pack.wPreM (bhQueryKind gq)) (pack.wPostM (bhQueryKind gq)) :=
        le_max_left _ _
      dsimp only [rem']; omega
    have hQPreUpd : qP ≤ qPRem ∧ flatWrapQPreNeed pack fuel rem' (qPRem - qP) ∧
        flatWrapQPauNeed pack rem' (qPRem - qP) := by
      rcases hQRem with hU | hK
      · have hStepQ : pack.qPreM (bhQueryKind gq) ≤ max (pack.qPreM 0) (pack.qPreM 1) := by
          rcases hKi with hk0 | hk1
          · rw [hk0]; exact le_max_left _ _
          · rw [hk1]; exact le_max_right _ _
        have hMul : (fuel + 1) * max (pack.qPreM 0) (pack.qPreM 1) =
            fuel * max (pack.qPreM 0) (pack.qPreM 1) + max (pack.qPreM 0) (pack.qPreM 1) :=
          Nat.succ_mul _ _
        refine ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
      · have hRemQ :
            rem' 0 * max (pack.qPreM 0) (pack.qPostM 0) +
              rem' 1 * max (pack.qPreM 1) (pack.qPostM 1) + pack.qPreM (bhQueryKind gq) ≤
            rem 0 * max (pack.qPreM 0) (pack.qPostM 0) +
              rem 1 * max (pack.qPreM 1) (pack.qPostM 1) := by
          have h := fin2_update_sub1_sum rem (fun k => max (pack.qPreM k) (pack.qPostM k))
            (bhQueryKind gq) hRemPos
          have hLe : pack.qPreM (bhQueryKind gq) ≤ max (pack.qPreM (bhQueryKind gq)) (pack.qPostM (bhQueryKind gq)) :=
            le_max_left _ _
          dsimp only [rem']; omega
        have hPostLe : rem' 0 * pack.qPostM 0 + rem' 1 * pack.qPostM 1 ≤
            rem' 0 * max (pack.qPreM 0) (pack.qPostM 0) +
              rem' 1 * max (pack.qPreM 1) (pack.qPostM 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _))
            (Nat.mul_le_mul_left _ (le_max_right _ _))
        refine ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
    have hWPostLe : rem' 0 * pack.wPostM 0 + rem' 1 * pack.wPostM 1 ≤
        rem' 0 * max (pack.wPreM 0) (pack.wPostM 0) +
          rem' 1 * max (pack.wPreM 1) (pack.wPostM 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    refine ⟨hqG0, by omega, hQPreUpd.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨hOutLen, hPost⟩
    · trivial
    · cases out with
      | nil => trivial
      | cons bOut tlOut =>
          cases bOut with
          | true =>
              simp only [List.length_cons] at hOutLen
              have hChLen : tlOut.length ≤ nChMax := by
                cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hOutLen <;>
                  dsimp only [nChMax] <;> omega
              exact ⟨hChLen, hPost.1, hPost.2, by dsimp only [rem']; omega, hQPreUpd.2.2, by omega, by omega⟩
          | false =>
              have hRespLen : tlOut.length ≤ bhAnsBudgetTight S ℓ gq := hPost.2.2
              have hSig : BitCodec.encode (⟨gq, ws.game.decR gq tlOut⟩ : Σ q', (BhGA S ℓ).Range q') =
                  BitCodec.encode gq ++ tlOut := by
                rw [bhGA_encode_sigma_eq S ℓ gq _, ← hPost.1]
              exact ⟨hRespLen, hSig, hPost.2.1, by dsimp only [rem']; omega, hQPreUpd.2.1, by omega, by omega⟩
  · -- 3. chDoneP
    intro fuel rem tRem qPRem wPRem snap b hInv
    obtain ⟨hInv1, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hCD fuel (proj4 snap) b hInv1
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat, hCanW⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := snap) hH' hCnt hWds hCan
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_)
      (ramRunHaltsFlat_mono_Q
        hQLe hRun)⟩
    obtain ⟨htU, hqP, hwP, hqG, hDec, hInv2⟩ := h
    have hQDone : qP ≤ qPRem ∧ pack.qF ≤ qPRem - qP := by
      rcases hQRem with hU | hK <;> exact ⟨by omega, by omega⟩
    exact ⟨hqG hFlat1Head, by omega, hQDone.1, by omega, hDec,
      hInv2, by omega, hQDone.2, by omega, by omega⟩
  · -- 4. resumeP
    intro gq rem tRem qPRem wPRem snap hInv
    obtain ⟨hInvPau, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj4 snap) flip hInvPau
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat, hCanW, _⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
      hw0 hCap217 hQLe hH' hCnt hWds hCan
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK2_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hRun⟩
    obtain ⟨htU, hqP, hwP, _, hOut⟩ := h
    have hQRes : qP ≤ qPRem ∧ flatWrapQPostNeed pack qTot rem (qPRem - qP) := by
      rcases hQRem with hU | hK
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    refine ⟨by omega, hQRes.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨_, hPost⟩
    · exact Or.inl rfl
    · rcases hPost with rfl | ⟨hEnc, hInv2, hRespLen⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hRespLen,
          by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
          hInv2, by omega, hQRes.2, by omega, by omega⟩
  · -- 5. handlePostP
    intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
    obtain ⟨hInv2, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost fuel (proj4 snap) gq hInv2 hLen
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨bTag, tl, hEncEq, _, hTightEq⟩ := bhGA_encode_cons S ℓ gq
    have hStepEq : tStep = stepFuel w R.tPost R.tPostK ws.game gq + 16 :=
      stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
    have hStepLe : tStep ≤ flatWrapTKMax w nIO R (bhQueryKind gq) := by
      rw [hStepEq]
      have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPost) (game := ws.game)
        hKB.2.1 (k := bhQueryKind gq) rfl hLen
      dsimp only [flatWrapTKMax]
      omega
    have hH_rw : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) Q (bankSz w) ansChal
        (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' =>
          respBits = [] ∨
            (respBits = BitCodec.encode (ws.game.decR gq respBits) ∧
              pack.Inv2 fuel snap' ∧
              (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024)))
        (proj4 snap) (bTag :: tl) := hEncEq ▸ hH'
    obtain ⟨hFlat, hCanW, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
      hw4 hCap217 hCapSm hQLe hH_rw (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
    rw [← hEncEq, ← hStepEq] at hFlat hCanW
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK2_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hRun⟩
    obtain ⟨htU, hqP, hwP, _, hOut⟩ := h
    have hRemUpd := fin2_update_sub1_sum rem (flatWrapTKMax w nIO R) (bhQueryKind gq) hRemPos
    have hWUpd := fin2_update_sub1_sum rem pack.wPostM (bhQueryKind gq) hRemPos
    have hQPostUpd : qP ≤ qPRem ∧ flatWrapQPostNeed pack fuel rem' (qPRem - qP) := by
      rcases hQRem with hU | hK
      · have hStepQ : pack.qPostM (bhQueryKind gq) ≤ max (pack.qPostM 0) (pack.qPostM 1) := by
          generalize bhQueryKind gq = ki; fin_cases ki
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hMul : (fuel + 1) * max (pack.qPostM 0) (pack.qPostM 1) =
            fuel * max (pack.qPostM 0) (pack.qPostM 1) + max (pack.qPostM 0) (pack.qPostM 1) :=
          Nat.succ_mul _ _
        exact ⟨by omega, Or.inl (by omega)⟩
      · have hRemQ := fin2_update_sub1_sum rem pack.qPostM (bhQueryKind gq) hRemPos
        exact ⟨by omega, Or.inr (by dsimp only [rem']; omega)⟩
    refine ⟨by omega, hQPostUpd.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨hOutLen, hPost⟩
    · exact Or.inl rfl
    · rcases hPost with rfl | ⟨hEnc, hInv2', hDlLen⟩
      · exact Or.inl rfl
      · have hRespLen : out.length ≤ bhAnsBudgetTight S ℓ gq := by
          by_cases hDI : isBhDlOrIj gq
          · have h8 : bhAnsBudgetTight S ℓ gq = 8 * ℓ + 1024 := by
              rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
                first | exact False.elim hDI | rfl
            rw [h8]; exact hDlLen hDI
          · rw [hTightEq hDI]; exact hOutLen
        exact Or.inr ⟨hRespLen,
          by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
          hInv2', by dsimp only [rem']; omega, hQPostUpd.2, by dsimp only [rem']; omega, by omega⟩
  · -- 6. finishP
    intro tRem qPRem wPRem snap b hInv
    obtain ⟨⟨m, hInv2⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj4 snap) b flip hInv2
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat, hCanW⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := snap) hH' hCnt hWds hCan
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK2_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL, hRun⟩ := hFlat
    refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_)
      (ramRunHaltsFlat_mono_Q
        hQLe hRun)⟩
    exact ⟨by omega, by omega, by omega⟩

end SharedPrefixWrapSpec

/-! ## §3. Honest-Path Non-Abort (`FlatModelNoAbortPred`) & Exact `wrapHaltCap2` ↔ `R` Kernel Coupling -/

section SharedHonestCoupling

theorem sessHonestAns_imp_short {ℓ qep n : ℕ} (S : Setup)
    (smq : (SessGA ℓ).Domain) (a : (SessGA ℓ).Range smq) (h : SessHonestAns ℓ smq a) :
    ShortAnsAt (SessGA ℓ) (fun _ => sessionGameAnsBound ℓ qep n) smq a := by
  have hTightLe : bhAnsBudgetTight S ℓ (.inr ⟨0, smq⟩) ≤ sessionGameAnsBound ℓ qep n :=
    (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep (.inr ⟨0, smq⟩)).trans
      (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n (.inr ⟨0, smq⟩))
  have hEq := sessHonestAnsBudget_eq_bhAnsBudgetTight S ℓ 0 smq
  have hSh := h.1
  unfold ShortAnsAt at hSh ⊢
  dsimp only at hSh ⊢
  omega

private theorem shortAns_single_none {D α : Type} [BitCodec D] [BitCodec α]
    {B : ℕ} (hB : 1 ≤ B) (q : D) :
    ShortAnsAt (D →ₒ Option α) (fun _ => B) q none := by
  unfold ShortAnsAt
  change (BitCodec.encode q ++ [false]).length ≤ (BitCodec.encode q).length + B
  rw [List.length_append]; simp only [List.length_singleton]; omega

private theorem shortAns_sum_inl_c {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {B : ℕ} {q : W₁.Domain} {a : W₁.Range q}
    (h : ShortAnsAt W₁ (fun _ => B) q a) :
    ShortAnsAt (W₁ + W₂) (fun _ => B) (.inl q) a := by
  unfold ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', W₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + B
  simp only [List.length_cons]; omega

private theorem shortAns_sum_inr_c {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {B : ℕ} {q : W₂.Domain} {a : W₂.Range q}
    (h : ShortAnsAt W₂ (fun _ => B) q a) :
    ShortAnsAt (W₁ + W₂) (fun _ => B) (.inr q) a := by
  unfold ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', W₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + B
  simp only [List.length_cons]; omega

/-- Every `SessG ℓ` query admits a canonical `none` response satisfying `SessHonestAns ℓ`. -/
theorem sessHonestAns_nonempty (ℓ : ℕ) (q : (SessG ℓ).Domain) :
    ∃ a : (SessG ℓ).Range q, SessHonestAns ℓ q a := by
  rcases q with (((qTr | qCh) | qDl) | qIj) | qCr
  · refine ⟨none, ?_, trivial⟩
    change (false :: false :: false :: false :: (BitCodec.encode qTr ++ [false])).length ≤
      (false :: false :: false :: false :: BitCodec.encode qTr).length + (18 * ℓ + 2 ^ 26)
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_, trivial⟩
    change (false :: false :: false :: true :: (BitCodec.encode qCh ++ [false])).length ≤
      (false :: false :: false :: true :: BitCodec.encode qCh).length + (18 * ℓ + 2 ^ 26)
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_, fun _ _ _ h => nomatch h⟩
    change (false :: false :: true :: (BitCodec.encode qDl ++ [false])).length ≤
      (false :: false :: true :: BitCodec.encode qDl).length + (8 * ℓ + 1024)
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_, fun _ _ _ h => nomatch h⟩
    change (false :: true :: (BitCodec.encode qIj ++ [false])).length ≤
      (false :: true :: BitCodec.encode qIj).length + (8 * ℓ + 1024)
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨none, ?_, fun _ h => nomatch h⟩
    change (true :: (BitCodec.encode qCr ++ [false])).length ≤
      (true :: BitCodec.encode qCr).length + (18 * ℓ + 2 ^ 26)
    simp only [List.length_cons, List.length_append, List.length_nil]; omega

@[expose] def MPrimSessHonestBoth (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop
  | .inl pq, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) pq a ∧
                  ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a
  | .inr sq, a => SessHonestAns ℓ sq a

theorem mprimSessHonestBoth_imp_honest {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) (a : (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    (h : MPrimSessHonestBoth ℓ q a) : MPrimSessHonest ℓ q a := by
  rcases q with pq | sq
  · exact h.1
  · exact h

theorem mprimSessHonestBoth_imp_short {Pt : Type} [BitCodec Pt] {ℓ qep n : ℕ} (S : Setup)
    (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) (a : (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    (h : MPrimSessHonestBoth ℓ q a) :
    ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n)) q a := by
  rcases q with pq | sq
  · exact (Computational.Proofs.WordRAM.Link.TransducerCompose.shortAnsAt_sum_inl_iff
      (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
      (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n) pq a).2 h.2
  · exact (Computational.Proofs.WordRAM.Link.TransducerCompose.shortAnsAt_sum_inr_iff
      (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
      (mprimAnsBudget ℓ) (fun _ => sessionGameAnsBound ℓ qep n) sq a).2
      (sessHonestAns_imp_short S sq a h)

theorem support_restrictAnsPred_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a)
    {α : Type} (X : OracleComp (unifSpec + W) α) :
    ∀ a ∈ support (simulateQ (restrictAnsPred (spec := W) P₁) X),
      a ∈ support (simulateQ (restrictAnsPred (spec := W) P₂) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ ha; simpa using ha
  | query_bind q mx ih =>
      intro a ha
      rcases q with u | wq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, mem_support_bind_iff] at ha ⊢
        obtain ⟨r, _, hr⟩ := ha
        exact ⟨r, by simp, ih r a hr⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff] at ha ⊢
        obtain ⟨⟨y, hy⟩, _, hr⟩ := ha
        exact ⟨⟨y, hImp wq y hy⟩, by simp, ih y a hr⟩

theorem isQueryBoundP_restrictAnsPred_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a)
    {α : Type} (X : OracleComp (unifSpec + W) α)
    {p : (unifSpec + W).Domain → Prop} [DecidablePred p] :
    ∀ {B : ℕ},
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P₂) X) p B →
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P₁) X) p B := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q mx ih =>
      intro B hX
      rcases q with u | wq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hX ⊢
        rw [isQueryBoundP_q_bind_iff] at hX ⊢
        exact ⟨hX.1, fun r => ih r (hX.2 r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX ⊢
        rw [isQueryBoundP_q_bind_iff] at hX ⊢
        exact ⟨hX.1, fun a => ih a.1 (hX.2 ⟨a.1, hImp wq a.1 a.2⟩)⟩

private theorem simulateQ_liftM_unif {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    (impl : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, impl (.inl u) = liftM (OracleSpec.query (spec := unifSpec + W₂) (.inl u)))
    {β : Type} (c : ProbComp β) :
    simulateQ impl (liftM c : OracleComp (unifSpec + W₁) β) =
      (liftM c : OracleComp (unifSpec + W₂) β) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u' my ihy =>
      change simulateQ impl
        (liftM (OracleSpec.query (spec := unifSpec + W₁) (.inl u')) >>=
          fun r => (liftM (my r) : OracleComp (unifSpec + W₁) β)) = _
      simp only [simulateQ_bind, simulateQ_spec_query, hInl]
      exact bind_congr fun r => ihy r

theorem mprim_honestBoth_of_sim {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} {ιW ι₂ : Type} {W : OracleSpec ιW} {W₂ : OracleSpec ι₂}
    (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (impl : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, impl (.inl u) = liftM (OracleSpec.query (spec := unifSpec + W₂) (.inl u)))
    (pq : (MPrimGA ℓ Pt).Domain) (y : (MPrimGA ℓ Pt).Range pq)
    (hy : y ∈ support (simulateQ impl (simMPrimAdv ℓ Pt MP W (.inr (.inl pq))))) :
    MPrimSessHonestBoth ℓ (.inl pq) y := by
  have hTight := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  cases pq with
  | inl p =>
      dsimp only [simMPrimAdv] at hy; rw [simulateQ_liftM_unif impl hInl] at hy
      have hS := mem_support_liftM_probComp _ y hy
      exact ⟨hTight (.inl p) y hS, hShort (.inl p) y hS⟩
  | inr p =>
      dsimp only [simMPrimAdv] at hy; rw [simulateQ_liftM_unif impl hInl] at hy
      have hS := mem_support_liftM_probComp _ y hy
      exact ⟨hTight (.inr p) y hS, hShort (.inr p) y hS⟩

private theorem support_restrictAnsPred_subset_supportAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {P : (q : W.Domain) → W.Range q → Prop} {ansB : W.Domain → ℕ}
    (hSub : ∀ q a, P q a → ShortAnsAt W ansB q a)
    {α : Type} (c : OracleComp (unifSpec + W) α) :
    ∀ x ∈ support (simulateQ (restrictAnsPred (spec := W) P) c),
      x ∈ supportAnsAt (spec := W) ansB c := by
  induction c using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportAnsAt] using hx
  | query_bind q' my ihy =>
      intro x hx
      rcases q' with u' | sq'
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, mem_support_bind_iff] at hx
        obtain ⟨v, _, hv⟩ := hx
        unfold supportAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
        exact ⟨v, by simp, ihy v x hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff] at hx
        obtain ⟨⟨y, hy⟩, _, hyx⟩ := hx
        unfold supportAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff]
        exact ⟨⟨y, hSub sq' y hy⟩, by simp, ihy y x hyx⟩

private def lift4Snap {r : ℕ} (sn : RAMSnapshot r) : RAMSnapshot (r + 4) :=
  ⟨⟨fun i => if h : i.val < r then sn.data.regs ⟨i.val, h⟩ else 0, sn.data.mem⟩, sn.touched⟩

private theorem proj4_lift4Snap {r : ℕ} (sn : RAMSnapshot r) : proj4 (lift4Snap sn) = sn := by
  cases sn with
  | mk d tch =>
      cases d with
      | mk regs mem =>
          simp only [lift4Snap, proj4,
            Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap.proj4Data,
            Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap.emb4]
          congr 1; congr 1; funext i; simp [i.isLt]

theorem support_simMPrimAdv_restrictAnsPred_subset_supportHonest {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    ∀ a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)),
      a ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure x => intro a ha; simpa using ha
  | query_bind q mx ih =>
      intro a ha
      rcases q with u | (pq | sq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, restrictAnsPred,
          mem_support_bind_iff] at ha ⊢
        obtain ⟨r, _, hr⟩ := ha
        exact ⟨r, by simp, ih r a hr⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at ha
        obtain ⟨y, hy, ha'⟩ := ha
        have hHy := mprim_honestBoth_of_sim MP hPt hP hSpqr
          (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) (fun _ => rfl) pq y hy
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, mem_support_bind_iff]
        exact ⟨⟨y, hHy⟩, by simp, ih y a ha'⟩
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at ha
        dsimp only [simMPrimAdv] at ha
        rw [simulateQ_query_loc] at ha
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          mem_support_bind_iff] at ha
        obtain ⟨y, _, ha'⟩ := ha
        rw [simulateQ_bind, simulateQ_spec_query]
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          mem_support_bind_iff]
        exact ⟨⟨y.1, show MPrimSessHonestBoth (Pt := Pt) ℓ (.inr sq) y.1 from y.2⟩,
          by simp, ih y.1 a ha'⟩

private def attachProbComp {β : Type} {P : β → Prop} (c : ProbComp β)
    (hP : ∀ y ∈ support c, P y) : ProbComp { y // P y } :=
  match c with
  | .pure y => pure ⟨y, hP y (by simp)⟩
  | .queryBind u my =>
      liftM (OracleSpec.query (spec := unifSpec) u) >>= fun r =>
        attachProbComp (my r) (fun y hy => hP y (by
          change y ∈ support (liftM (OracleSpec.query (spec := unifSpec) u) >>= my)
          rw [mem_support_bind_iff]; exact ⟨r, by simp, hy⟩))

theorem simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hEq : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Y) :
    eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Y) := by
  have hTight := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  have hShort := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let liftImpl : QueryImpl (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))) := fun q =>
    match q with
    | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u))
    | .inr (.inl pq) =>
        match pq with
        | .inl p =>
            (liftM (attachProbComp (P := fun y => MPrimSessHonestBoth ℓ (.inl (.inl p)) y)
              (SignalPqxdh.primImpl MP.P p)
              (fun y hy => ⟨hTight (.inl p) y hy, hShort (.inl p) y hy⟩)) :
              OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) _)
        | .inr p =>
            (liftM (attachProbComp (P := fun y => MPrimSessHonestBoth ℓ (.inl (.inr p)) y)
              (_root_.SessionPrim.sessPrimImpl ℓ Pt
                MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
              (fun y hy => ⟨hTight (.inr p) y hy, hShort (.inr p) y hy⟩)) :
              OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) _)
    | .inr (.inr sq) =>
        liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inr sq))
  have hLift : ∀ {β : Type} {P : β → Prop} (c : ProbComp β) (hc : ∀ y ∈ support c, P y)
      (f : β → OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α),
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (liftM c : OracleComp (unifSpec + SessGA ℓ) β) >>= f) =
      ((liftM (attachProbComp c hc) :
        OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) _) >>= fun y => f y.1) := by
    intro β P c hc f
    induction c using OracleComp.inductionOn with
    | pure b =>
        change (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) (pure b) >>= f) =
          (pure (⟨b, _⟩ : { y // P y }) >>= fun y => f y.1)
        simp
    | query_bind u' my ihy =>
        change (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u')) >>=
            fun r => (liftM (my r) : OracleComp (unifSpec + SessGA ℓ) β)) >>= f) =
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u')) >>=
            fun r => (liftM (attachProbComp (my r) _) : OracleComp _ _)) >>= fun y => f y.1)
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, bind_assoc]
        exact bind_congr fun r => ihy r _
  have hFactor : ∀ (Z : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α),
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Z) =
      simulateQ liftImpl
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Z) := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q mx ih =>
        rcases q with u | (pq | sq)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, restrictAnsPred, liftImpl]
          exact bind_congr fun r => ih r
        · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
            simulateQ_bind, simulateQ_spec_query, restrictAnsPred]
          dsimp only [simMPrimAdv]
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            simulateQ_bind, simulateQ_query_loc, liftImpl]
          cases pq with
          | inl p =>
              dsimp only
              rw [hLift (P := fun y => MPrimSessHonestBoth ℓ (.inl (.inl p)) y)
                (SignalPqxdh.primImpl MP.P p)
                (fun y hy => ⟨hTight (.inl p) y hy, hShort (.inl p) y hy⟩)]
              exact bind_congr fun (y : { a // MPrimSessHonestBoth ℓ (.inl (.inl p)) a }) => ih y.1
          | inr p =>
              dsimp only
              rw [hLift (P := fun y => MPrimSessHonestBoth ℓ (.inl (.inr p)) y)
                (_root_.SessionPrim.sessPrimImpl ℓ Pt
                  MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
                (fun y hy => ⟨hTight (.inr p) y hy, hShort (.inr p) y hy⟩)]
              exact bind_congr fun (y : { a // MPrimSessHonestBoth ℓ (.inl (.inr p)) a }) => ih y.1
        · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          dsimp only [simMPrimAdv]
          rw [simulateQ_query_loc, simulateQ_bind, simulateQ_spec_query]
          simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            simulateQ_bind, simulateQ_query_loc, liftImpl]
          exact bind_congr fun (a : { y // SessHonestAns ℓ sq y }) => ih a.1
  change simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) =
    simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Y)
  rw [hFactor X, hFactor Y, hEq]

/-- If `evalRAMPhase` satisfies `RAMPhaseCanonQueriesWhere` with `bs.head? = some false` (no `.inr`
queries) and `RAMPhaseHaltsFlat`, then `simulateQ (restrictAnsAt ansSess) (simulateQ simMPrimAdv ...)`
only visits `MPrimSessHonest ℓ` answers (identical support to `restrictAnsPred (MPrimSessHonest ℓ)`). -/
theorem evalRAMPhase_noInr_support_subset_honest {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ r w T S : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {p : RAMProgram r} {ansSess : (SessGA ℓ).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hHead : ∀ rl bs', qBufOK rl bs' → bs'.head? = some false)
    (hNoG : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p T T S
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) memOK post snap bs)
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w qBufOK p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap bs)
    (hLawM : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs))),
      x ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T snap bs)) := by
  have hLawSum : LawfulBitCodec (MPrimGA ℓ Pt + SessGA ℓ).Domain := lawfulBitCodec_sum hLawM hLawS
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w qBufOK p T
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) fuel c →
      ∀ o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c))),
        o ∈ support (simulateQ
          (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p T fuel c)) := by
    intro fuel
    induction fuel with
    | zero => intro c _ o ho; simpa [ramRunWithin] using ho
    | succ fuel ih =>
        intro c ⟨hHd, hSt⟩ o ho
        unfold ramRunWithin at ho ⊢
        rw [simulateQ_bind, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hStMem, hContMem⟩ := ho
        have hStepCase :
            st ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c)) ∧
            st ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c) := by
          unfold ramStepWithin at hStMem ⊢
          cases hp : p[c.pc]? with
          | none =>
              rw [hp] at hStMem; simp [supportAnsAt] at hStMem ⊢; exact hStMem
          | some instr =>
              rw [hp] at hStMem
              dsimp only at hStMem ⊢
              by_cases hPre : c.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
              · simp only [hPre, ↓reduceIte] at hStMem ⊢
                unfold MainSecurity.ramStep at hStMem ⊢; rw [hp] at hStMem ⊢
                cases instr with
                | query ptr len outR outLen =>
                    dsimp only at hStMem ⊢
                    by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                    · simp only [hFit, ↓reduceIte] at hStMem ⊢
                      cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                          (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                      | none =>
                          rw [hDec] at hStMem; simp [supportAnsAt] at hStMem ⊢; exact hStMem
                      | some pr =>
                          rw [hDec] at hStMem
                          rcases pr with ⟨q, rest⟩
                          rw [hp] at hHd
                          have hHeadF := hHead _ _ (hHd (by simp [MainSecurity.ramInstrPreCost] at hPre; omega))
                          cases q with
                          | inr sq =>
                              exfalso
                              cases hu : MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with
                              | nil => rw [hu] at hHeadF; cases hHeadF
                              | cons b tl =>
                                  rw [hu] at hHeadF hDec; cases hHeadF
                                  simp only [BitCodec.decode] at hDec
                                  cases BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl <;> simp at hDec
                          | inl pq =>
                              dsimp only at hStMem ⊢
                              rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_query_loc,
                                mem_support_bind_iff] at hStMem
                              obtain ⟨y, hy, hEqSt⟩ := hStMem
                              have hHy := mprim_honestBoth_of_sim MP hPt hP hSpqr
                                (restrictAnsAt (spec := SessGA ℓ) ansSess) (fun _ => rfl) pq y hy
                              have hHyAt : ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
                                  (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (.inl pq) y :=
                                (Computational.Proofs.WordRAM.Link.TransducerCompose.shortAnsAt_sum_inl_iff
                                  (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
                                  (mprimAnsBudget ℓ) ansSess pq y).2 hHy.2
                              have hContB : ∀ (M : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (MainSecurity.RAMStep r)),
                                  (∃ x, M = pure x) →
                                  st ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
                                    (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) M)) →
                                  st ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) M) ∧
                                  st ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                                    (ansBudgetSum (mprimAnsBudget ℓ) ansSess) M := by
                                rintro _ ⟨x, rfl⟩ hx; simp [supportAnsAt] at hx ⊢; exact hx
                              have hIsPure : ∃ x : MainSecurity.RAMStep r,
                                  (((if Fits w (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')).length ∧
                                        Fits w (c.data.regs outR + (MainSecurity.packBits w (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length) then
                                      pure (MainSecurity.RAMStep.next
                                        { pc := c.pc + 1,
                                          data := { regs := Function.update c.data.regs outLen (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')).length,
                                                    mem := MainSecurity.writeWords c.data.mem (c.data.regs outR) (MainSecurity.packBits w (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))) },
                                          time := c.time + 1 + wordsFor w (c.data.regs len) + (MainSecurity.packBits w (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length,
                                          queries := c.queries + 1,
                                          touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                            Finset.Ico (c.data.regs outR) (c.data.regs outR + (MainSecurity.packBits w (BitCodec.encode (⟨Sum.inl pq, y⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length) })
                                    else pure MainSecurity.RAMStep.fault) >>=
                                  fun s0 => match s0 with
                                    | MainSecurity.RAMStep.next c' => if c'.time ≤ T then pure (MainSecurity.RAMStep.next c') else pure MainSecurity.RAMStep.fault
                                    | MainSecurity.RAMStep.halt out c' => if c'.time ≤ T then pure (MainSecurity.RAMStep.halt out c') else pure MainSecurity.RAMStep.fault
                                    | MainSecurity.RAMStep.fault => pure MainSecurity.RAMStep.fault) :
                                    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (MainSecurity.RAMStep r)) = pure x := by
                                split_ifs <;> simp only [pure_bind] <;> (try split_ifs) <;> exact ⟨_, rfl⟩
                              have hCB := hContB _ hIsPure hEqSt
                              refine ⟨?_, ?_⟩
                              · rw [bind_assoc, simulateQ_bind, simulateQ_query_loc]
                                simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc,
                                  Function.comp, pure_bind, mem_support_bind_iff]
                                exact ⟨⟨y, hHy⟩, by simp, hCB.1⟩
                              · unfold supportAnsAt
                                rw [bind_assoc, simulateQ_bind, simulateQ_query_loc]
                                simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                                  Function.comp, pure_bind, mem_support_bind_iff]
                                exact ⟨⟨y, hHyAt⟩, by simp, hCB.2⟩
                    · simp only [hFit, ↓reduceIte] at hStMem ⊢
                      simp [supportAnsAt] at hStMem ⊢; exact hStMem
                | rand _ s =>
                    dsimp only at hStMem ⊢
                    rw [bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_query_loc] at hStMem
                    dsimp only [simMPrimAdv] at hStMem
                    rw [simulateQ_query_loc, restrictAnsAt, mem_support_bind_iff] at hStMem
                    obtain ⟨v, _, hv⟩ := hStMem
                    rw [pure_bind] at hv
                    refine ⟨?_, ?_⟩
                    · rw [bind_assoc, simulateQ_bind, simulateQ_query_loc, restrictAnsPred, mem_support_bind_iff]
                      refine ⟨v, by simp, ?_⟩
                      rw [pure_bind]; split_ifs at hv ⊢ <;> (simp at hv ⊢; exact hv)
                    · unfold supportAnsAt
                      rw [bind_assoc, simulateQ_bind, simulateQ_query_loc, restrictAnsAt, mem_support_bind_iff]
                      refine ⟨v, by simp, ?_⟩
                      rw [pure_bind]; split_ifs at hv ⊢ <;> (simp at hv ⊢; exact hv)
                | «macro» _ _ _ _ _ => simp [RAMMacros.none, supportAnsAt] at hStMem ⊢; exact hStMem
                | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | halt _ _ =>
                    dsimp only at hStMem ⊢
                    try split_ifs at hStMem ⊢
                    all_goals (simp [supportAnsAt] at hStMem ⊢; exact hStMem)
                | branch cnd _ =>
                    cases cnd <;> (dsimp only at hStMem ⊢; split_ifs at hStMem ⊢ <;>
                      (simp [supportAnsAt] at hStMem ⊢; exact hStMem))
              · simp only [hPre, ↓reduceIte] at hStMem ⊢
                simp [supportAnsAt] at hStMem ⊢; exact hStMem
        rw [simulateQ_bind, mem_support_bind_iff]
        refine ⟨st, hStepCase.1, ?_⟩
        cases st with
        | fault => simpa using hContMem
        | halt out c' => simpa using hContMem
        | next c' => exact ih c' (hSt (.next c') hStepCase.2) o hContMem
  obtain ⟨c₀, hLoad, _⟩ := hNoG
  intro x hx
  unfold evalRAMPhase ramRunPhase at hx ⊢
  rw [hLoad] at hx ⊢
  dsimp only at hx ⊢
  rw [simulateQ_bind, simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨o, ho, hx'⟩ := hx
  rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨o, go T c₀ (hCan c₀ hLoad) o ho, by cases o <;> simpa using hx'⟩

/-- Construct `FlatModelNoAbortPred` for `Rw := wrapHaltCap2 ℓ R` at `ansPred := SessHonestAns ℓ`
directly from `RAMStage1ChainHonestRespPred` + `PrefixChainHonestPauseOK` + `PrefixFlatPhasePack`! -/
theorem flatPrefixWrap_noAbortPred {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n nIO nAns qTot S_R Q_R W_R T_split : ℕ)
    (counts : Fin 2 → ℕ) (MP : ModelPrimBundle ℓ Pt)
    (R : TwoStageRAMTransducer) (flip : Bool)
    (hLawPt : LawfulBitCodec Pt) (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n)
    (hSR_bank : S_R ≤ bankSz w)
    (hKB : _root_.MainSecurity.RAMBound.RAMKindBudget2 R w nIO 2 counts T_split)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (hHonest :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    (hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R) :
    let Rw := wrapHaltCap2 ℓ R
    let ws := prefixWire S ℓ Pt
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
      _root_.MainSecurity.OracleRangeCodec.codec
    let P_bh := fun t a =>
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    let HPre : ℕ → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun fuel rem snap_w =>
      RAMStage1LoopHonestRespPred ws R w RAMMacros.none 2 qTot nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True)
        fuel rem (proj4 snap_w) ∧
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel (proj4 snap_w)
    let HPaused : (BhGA S ℓ).Domain → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun gq rem snap_w =>
      bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
      RAMStage2PausedHonestRespPred ws R w RAMMacros.none 2 qTot rem nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ) (CryptoVerification.E2E.bhIdKeyOf [],
          CryptoVerification.E2E.bhIdKeyOf [], 0) gq (proj4 snap_w)
    let HPost : ℕ → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun fuel rem snap_w =>
      RAMStage2PostLoopHonestRespPred ws R w RAMMacros.none 2 nIO P_bh (MPrimSessHonest ℓ)
        fuel rem (proj4 snap_w)
    FlatModelNoAbortPred MP w nIO bhQueryKind counts Rw ws flip qTot qTot
      (fun _ => nAns) (SessHonestAns ℓ)
      (flatWrapInvPre pack) (flatWrapInvPaused pack) (flatWrapInvPost pack)
      HPre HPaused HPost := by
  intro Rw ws P_bh HPre HPaused HPost
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hCap217_1 : Fits w (2 ^ 17 + 1) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
  have hCapSm_1 : Fits w (18 * ℓ + 2 ^ 26 + 1) := lt_of_lt_of_le (by omega) hPow64
  have hLawM := lawful_mPrimG_domain ℓ Pt hLawPt
  have hLawS := lawful_sessG_domain ℓ
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a := by
    subst hAnsEq; exact mprimSessHonestBoth_imp_short S
  have hParts := flatPrefixWrap_spec_parts S ℓ w nIO nAns qTot S_R Q_R W_R T_split counts R flip
    hWin hℓ hSR_bank hKB pack
  have hR2Head : ∀ rl bs, flatR2QBufOK Pt ℓ nIO (fun _ => True) false rl bs → bs.head? = some false := by
    rintro rl bs (⟨pq, rfl⟩ | ⟨hF, _⟩)
    · rfl
    · cases hF
  have hToR : ∀ {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (List Bool × RAMSnapshot (R.r + 4))}
      {Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (List Bool × RAMSnapshot R.r)}
      {p : List Bool × RAMSnapshot (R.r + 4)},
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Prod.map id proj4 <$> X) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Y →
      p ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X) →
      (p.1, proj4 p.2) ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonest ℓ)) Y) :=
    fun hEq hp =>
      support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _
        (by rw [← hEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- hInitH
    intro p hp
    have hpHon := evalRAMPhase_noInr_support_subset_honest MP hPtLe hP hSpqr hR2Head
      hParts.1.1 hParts.1.2 hLawM hLawS p hp
    have hEv := evalRAMPhase_liftRegs4 (spec := MPrimGA ℓ Pt + SessGA ℓ) w R.tInit R.initP
      (RAMSnapshot.empty (R.r + 4)) []
    rw [proj4_empty] at hEv
    have hpR := hToR (congrArg (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))) hEv) hpHon
    exact ⟨hHonest () trivial _ hpR, hPauseOK _ hpR⟩
  · -- hPreNoAbort
    intro fuel rem tRem qPRem wPRem snap gq hInv hHPre hRemPos hLen p hp
    have hPrePart := hParts.2.1 fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen
    have hpHon := evalRAMPhase_noInr_support_subset_honest MP hPtLe hP hSpqr hR2Head
      hPrePart.1 hPrePart.2 hLawM hLawS p hp
    obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
    have hStepEq := stepFuel_wrapHaltCap2_pre ℓ w R ws.game gq
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre fuel (proj4 snap) gq hInv.1 hLen
    have hLenOK : ∀ pr ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game gq) (proj4 snap) (bTag :: tl))),
        pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1 := by
      intro pr hpr0
      have hpr := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0
      rw [← hEncEq] at hpr
      have hH1 := hHPre.1.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
      have hP1 := hHPre.2 gq hLen pr hpr
      cases hp1 : pr.1 with
      | nil => rw [hp1] at hH1; exact False.elim hH1
      | cons bOut tlOut =>
          rw [hp1] at hH1 hP1
          cases bOut with
          | true => simp only [List.length_cons, hP1.2]; cases bTag <;> simp
          | false =>
              have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
              rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh
              simp only [List.length_cons]
              cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
    have hWrapEq := (wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
      hw4 hCap217_1 hCapSm_1 hQLe (hEncEq ▸ hH) (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)).2.2
      (MPrimSessHonestBoth ℓ) hHonSub hLenOK
    rw [← hEncEq, ← hStepEq] at hWrapEq
    have hpR := hToR hWrapEq hpHon
    have hH1 := hHPre.1.2 gq (bhQueryKind gq) rfl hRemPos hLen _ hpR
    have hP1 := hHPre.2 gq hLen _ hpR
    cases hp1 : p.1 with
    | nil => rw [hp1] at hH1; exact hH1
    | cons bOut tlOut =>
        rw [hp1] at hH1 hP1
        cases bOut with
        | true => exact ⟨hP1.1, fun x₂ _ p₁ hp₁ => hH1.2 x₂ trivial p₁ hp₁⟩
        | false => exact ⟨hH1.2.2, hP1⟩
  · -- hResNoAbort
    intro gq rem tRem qPRem wPRem snap hInv hHPau p hp
    have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ p hp
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj4 snap) flip hInv.1
    have hLenOK : ∀ pr ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
          (proj4 snap) [flip])),
        pr.1.length ≤ 2 ^ 17 := by
      intro pr hpr0
      have hH1 := hHPau.2 flip trivial pr (support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0)
      have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
      rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1, hHPau.1] at hSh; omega
    have hWrapEq := (wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
      hw0 hCap217 hQLe hH hCnt hWds hCan).2.2 (MPrimSessHonestBoth ℓ) hHonSub hLenOK
    have hH1 := hHPau.2 flip trivial _ (hToR hWrapEq hpHon)
    exact ⟨fun hNil => Nat.not_lt_zero 0 (by
      have h := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
      dsimp only at hH1; rw [hNil] at hH1; rw [← hH1.1] at h; exact h), hH1.2.2⟩
  · -- hPostNoAbort
    intro fuel rem tRem qPRem wPRem snap gq hInv hHPost hRemPos hLen p hp
    have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ p hp
    obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
    have hStepEq := stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost fuel (proj4 snap) gq hInv.1 hLen
    have hLenOK : ∀ pr ∈ support (simulateQ
        (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game gq) (proj4 snap) (bTag :: tl))),
        pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17 := by
      intro pr hpr0
      have hpr := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0
      rw [← hEncEq] at hpr
      have hH1 := hHPost gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
      have hSh := hH1.2.1.1; unfold ShortAnsAt at hSh
      rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh; omega
    have hWrapEq := (wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
      hw4 hCap217 hCapSm hQLe (hEncEq ▸ hH) (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)).2.2
      (MPrimSessHonestBoth ℓ) hHonSub hLenOK
    rw [← hEncEq, ← hStepEq] at hWrapEq
    have hH1 := hHPost gq (bhQueryKind gq) rfl hRemPos hLen _ (hToR hWrapEq hpHon)
    exact ⟨fun hNil => Nat.not_lt_zero 0 (by
      have h := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
      dsimp only at hH1; rw [hNil] at hH1; rw [← hH1.1] at h; exact h), hH1.2.2⟩

/-- Project `RAMTransducerMid (BhG S ℓ) Bool r` to `specAnsPred (BhG S ℓ) P_bh` via snapshot map `f`. -/
@[expose] def midToRes {S : Setup} {ℓ r r' : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (f : RAMSnapshot r → RAMSnapshot r') :
    RAMTransducerMid (BhG S ℓ) Bool r →
      RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool r'
  | .done b snap => .done b (f snap)
  | .paused gq snap cont =>
      .paused gq (f snap) fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont a.1)

/-- Restricted Stage-2 handle loop operating directly on `simulateQ (restrictAnsPred P_bh) oa`. -/
noncomputable def runHandleRes {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (R : TwoStageRAMTransducer)
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) :
    OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Bool × RAMSnapshot R.r) :=
  fun X fuel snap =>
    OracleComp.construct
      (fun b => fun _ s => pure (b, s))
      (fun q _ r => fun f s =>
        match q with
        | .inl u =>
            liftM (OracleSpec.query (spec := unifSpec +
              specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) (.inl u)) >>=
              fun v => r v f s
        | .inr gq =>
            match f with
            | 0 => pure (false, s)
            | f' + 1 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq) s (BitCodec.encode gq)) >>=
                fun pr =>
                  @dite _ (P_bh gq ((prefixWire S ℓ Pt).game.decR gq pr.1))
                    (Classical.propDecidable _)
                    (fun h => r ⟨(prefixWire S ℓ Pt).game.decR gq pr.1, h⟩ f' pr.2)
                    (fun _ => pure (false, pr.2)))
      X fuel snap

/-- Restricted Stage-1 loop operating directly on `simulateQ (restrictAnsPred P_bh) oa`. -/
noncomputable def runStage1Res {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (R : TwoStageRAMTransducer)
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) :
    OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool R.r) :=
  fun X fuel snap =>
    OracleComp.construct
      (fun b => fun _ s =>
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD s [b]) >>=
        fun pr => pure ((prefixWire S ℓ Pt).cCh.decodeOut pr.1, .done b pr.2))
      (fun q mx r => fun f s =>
        match q with
        | .inl u =>
            liftM (OracleSpec.query (spec := unifSpec +
              specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) (.inl u)) >>=
              fun v => r v f s
        | .inr gq =>
            match f with
            | 0 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD s
                    [false]) >>=
                fun pr => pure ((prefixWire S ℓ Pt).cCh.decodeOut pr.1, .done false pr.2)
            | f' + 1 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq) s (BitCodec.encode gq)) >>=
                fun pr =>
                  match pr.1 with
                  | true :: chBits =>
                      pure ((prefixWire S ℓ Pt).cCh.decodeOut chBits, .paused gq pr.2 mx)
                  | false :: respBits =>
                      @dite _ (P_bh gq ((prefixWire S ℓ Pt).game.decR gq respBits))
                        (Classical.propDecidable _)
                        (fun h => r ⟨(prefixWire S ℓ Pt).game.decR gq respBits, h⟩ f' pr.2)
                        (fun _ => pure ((prefixWire S ℓ Pt).cCh.decodeOut [], .done false pr.2))
                  | [] =>
                      pure ((prefixWire S ℓ Pt).cCh.decodeOut [], .done false pr.2))
      X fuel snap

/-- `AdvGameBounded` lifted to `simulateQ (restrictAnsPred P_bh) oa`. -/
def AdvGameBoundedRes {S : Setup} {ℓ : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) (nIO : ℕ) :
    ℕ → (Fin 2 → ℕ) → OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool → Prop :=
  fun fuel rem X =>
    OracleComp.construct
      (fun _ => fun _ _ => True)
      (fun q _ r => fun f rm =>
        match q with
        | .inl _ => ∀ u, r u f rm
        | .inr gq =>
            0 < f ∧ (BitCodec.encode gq).length ≤ nIO ∧ 0 < rm (bhQueryKind gq) ∧
            ∀ a, r a (f - 1) (Function.update rm (bhQueryKind gq) (rm (bhQueryKind gq) - 1)))
      X fuel rem

theorem advGameBoundedRes_of_advGameBounded {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ∀ {fuel : ℕ} {rem : Fin 2 → ℕ},
      AdvGameBounded (prefixWire S ℓ Pt).game fuel rem nIO oa →
      AdvGameBoundedRes P_bh nIO fuel rem (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; trivial
  | query_bind q mx ih =>
      intro fuel rem ⟨hQ, hK, hFit⟩
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred]
        intro v
        refine ih v ⟨by simpa using hQ.2 v, fun ki => ?_, hFit v⟩
        have hk := hK ki; rw [isQueryBoundP_query_bind_iff] at hk
        simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind] using hk.2 v
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        have hF : 0 < fuel := hQ.1.resolve_left (by simp)
        have hKindEq : (prefixWire S ℓ Pt).game.kind gq = (bhQueryKind gq).val := rfl
        have hKPos : 0 < rem (bhQueryKind gq) := by
          have hk := hK (bhQueryKind gq); rw [isQueryBoundP_query_bind_iff] at hk
          exact hk.1.resolve_left (by
            simp [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hKindEq])
        refine ⟨hF, hFit.1, hKPos, fun a => ih a.1 ⟨by simpa using hQ.2 a.1, fun ki => ?_, hFit.2 a.1⟩⟩
        have hk := hK ki; rw [isQueryBoundP_query_bind_iff] at hk
        have h2 := hk.2 a.1
        by_cases heq : ki = bhQueryKind gq
        · subst heq
          simp only [Function.update_self]
          simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hKindEq] using h2
        · simp only [Function.update_of_ne heq]
          have hNeVal : (bhQueryKind gq).val ≠ ki.val := fun h => heq (Fin.ext h.symm)
          simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hKindEq,
            hNeVal] using h2

/-- Helper: `runRAMHandleLoop` of `R` (or `wrapHaltCap2 ℓ R`) factors through `runHandleRes` on
`simulateQ (restrictAnsPred P_bh) oa`! -/
theorem runRAMHandleLoop_factor_res {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep w n nIO nAns qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
      _root_.MainSecurity.OracleRangeCodec.codec
    let P_bh := fun t a =>
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    let Rw := wrapHaltCap2 ℓ R
    let ws := prefixWire S ℓ Pt
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap_w : RAMSnapshot Rw.r),
      AdvGameBoundedRes P_bh nIO fuel rem (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) →
      pack.Inv2 fuel (proj4 snap_w) →
      RAMStage2PostLoopHonestRespPred ws R w RAMMacros.none 2 nIO P_bh (MPrimSessHonest ℓ)
        fuel rem (proj4 snap_w) →
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (Prod.map id proj4 <$>
            runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
              (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut oa fuel snap_w) =
        runHandleRes (Pt := Pt) S ℓ w R P_bh
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) fuel (proj4 snap_w)) ∧
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel (proj4 snap_w)) =
        runHandleRes (Pt := Pt) S ℓ w R P_bh
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) fuel (proj4 snap_w)) := by
  intro P_bh Rw ws
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a := by
    subst hAnsEq; exact mprimSessHonestBoth_imp_short S
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel rem snap_w _ _ _
      exact ⟨by simp [runRAMHandleLoop, runHandleRes, Prod.map], by simp [runRAMHandleLoop, runHandleRes]⟩
  | query_bind q mx ih =>
      intro fuel rem snap_w hAdv hInv2 hHon
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hAdv ⊢
        refine ⟨?_, ?_⟩
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, map_bind, simulateQ_bind,
            runHandleRes]
          exact bind_congr fun v => (ih v fuel rem snap_w (hAdv v) hInv2 hHon).1
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind,
            runHandleRes]
          exact bind_congr fun v => (ih v fuel rem snap_w (hAdv v) hInv2 hHon).2
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAdv ⊢
        obtain ⟨hFPos, hLen, hRemPos, hAdvNext⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
            have hStepEq := stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
            obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost f' (proj4 snap_w) gq hInv2 hLen
            have hLenOK : ∀ pr ∈ support (simulateQ
                (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK ws.game gq) (proj4 snap_w) (bTag :: tl))),
                pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17 := by
              intro pr hpr0
              have hpr := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0
              rw [← hEncEq] at hpr
              have hH1 := hHon gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
              have hSh := hH1.2.1.1
              unfold ShortAnsAt at hSh
              rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh
              omega
            have hWrapEq := (wrapHaltCapByTag_phaseHaltsFlat_and_honest
              (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
              hw4 hCap217 hCapSm hQLe (hEncEq ▸ hH) (hEncEq ▸ hCnt) (hEncEq ▸ hWds)
              (hEncEq ▸ hCan)).2.2 (MPrimSessHonestBoth ℓ) hHonSub hLenOK
            rw [← hEncEq, ← hStepEq] at hWrapEq
            have hPostInv : ∀ pr ∈ support (simulateQ
                (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK ws.game gq) (proj4 snap_w) (BitCodec.encode gq))),
                pack.Inv2 f' pr.2 := by
              intro pr hpr
              have hH1 := hHon gq (bhQueryKind gq) rfl hRemPos hLen pr
                (support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr)
              have hNe : pr.1 ≠ [] := by
                intro hNil; rw [hNil] at hH1
                have hPos := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
                rw [← hH1.1] at hPos; exact Nat.not_lt_zero 0 hPos
              have hSupAt := support_restrictAnsPred_subset_supportAnsAt hHonSub _ pr hpr
              have hP := (post_of_stepAt_evalRAMPhase hH hSupAt).2
              rcases hP with hN | ⟨_, hI2, _⟩
              · exact absurd hN hNe
              · exact hI2
            have hRHS :
                runHandleRes (Pt := Pt) S ℓ w R P_bh
                  ((query (spec := unifSpec + specAnsPred (BhG S ℓ) P_bh) (.inr gq) :
                      OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) _) >>=
                    fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1))
                  (f' + 1) (proj4 snap_w) =
                (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK ws.game gq) (proj4 snap_w) (BitCodec.encode gq)) >>=
                  fun pr =>
                    @dite _ (P_bh gq (ws.game.decR gq pr.1)) (Classical.propDecidable _)
                      (fun _ =>
                        runHandleRes (Pt := Pt) S ℓ w R P_bh
                          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx (ws.game.decR gq pr.1)))
                          f' pr.2)
                      (fun _ => pure (false, pr.2))) := rfl
            refine ⟨?_, ?_⟩
            · refine Eq.trans ?_ hRHS.symm
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind, bind_assoc]
              have hStep :
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                        (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap_w (BitCodec.encode gq)) >>=
                    fun pr =>
                      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                        (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                          Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                          (mx (ws.game.decR gq pr.1)) f' pr.2) >>=
                      fun x => simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ)) (pure (Prod.map id proj4 x))) =
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                        (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap_w (BitCodec.encode gq)) >>=
                    fun pr =>
                      @dite _ (P_bh gq (ws.game.decR gq pr.1)) (Classical.propDecidable _)
                        (fun _ =>
                          runHandleRes (Pt := Pt) S ℓ w R P_bh
                            (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                              (mx (ws.game.decR gq pr.1))) f' (proj4 pr.2))
                        (fun _ => pure (false, proj4 pr.2))) := by
                refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
                have hpr' : (pr.1, proj4 pr.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                      (stepFuel w R.tPost R.tPostK ws.game gq) (proj4 snap_w) (BitCodec.encode gq))) := by
                  rw [← hWrapEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
                have hH1 := hHon gq (bhQueryKind gq) rfl hRemPos hLen _
                  (support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr')
                simp only [hH1.2.1, ↓reduceDIte]
                have hIH := (ih (ws.game.decR gq pr.1) f'
                  (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2
                  (hAdvNext ⟨ws.game.decR gq pr.1, hH1.2.1⟩) (hPostInv _ hpr') hH1.2.2).1
                rw [map_eq_bind_pure_comp, simulateQ_bind] at hIH
                exact hIH
              exact hStep.trans (by rw [← hWrapEq, simulateQ_map, bind_map_left]; rfl)
            · refine Eq.trans ?_ hRHS.symm
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind]
              refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
              have hH1 := hHon gq (bhQueryKind gq) rfl hRemPos hLen pr
                (support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr)
              simp only [hH1.2.1, ↓reduceDIte]
              have hProjLift := proj4_lift4Snap pr.2
              have hRes := (ih (ws.game.decR gq pr.1) f'
                (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) (lift4Snap pr.2)
                (hAdvNext ⟨ws.game.decR gq pr.1, hH1.2.1⟩)
                (hProjLift.symm ▸ hPostInv pr hpr)
                (hProjLift.symm ▸ hH1.2.2)).2
              rwa [hProjLift] at hRes

/-- Helper: `runRAMStage1Loop` of `R` (or `wrapHaltCap2 ℓ R`) factors through `runStage1Res` on
`simulateQ (restrictAnsPred P_bh) oa`! -/
theorem runRAMStage1Loop_factor_res {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep w n nIO nAns qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
      _root_.MainSecurity.OracleRangeCodec.codec
    let P_bh := fun t a =>
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    let Rw := wrapHaltCap2 ℓ R
    let ws := prefixWire S ℓ Pt
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap_w : RAMSnapshot Rw.r),
      AdvGameBoundedRes P_bh nIO fuel rem (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) →
      pack.Inv1 fuel (proj4 snap_w) →
      RAMStage1LoopHonestRespPred ws R w RAMMacros.none 2 qTot nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True)
        fuel rem (proj4 snap_w) →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel (proj4 snap_w) →
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (Prod.map id (midToRes P_bh proj4) <$>
            runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
              ws.game ws.cCh ws.cAOut oa fuel snap_w) =
        runStage1Res (Pt := Pt) S ℓ w R P_bh
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) fuel (proj4 snap_w)) ∧
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (Prod.map id (midToRes P_bh id) <$>
            runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
              ws.game ws.cCh ws.cAOut oa fuel (proj4 snap_w)) =
        runStage1Res (Pt := Pt) S ℓ w R P_bh
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) fuel (proj4 snap_w)) := by
  intro P_bh Rw ws
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217_1 : Fits w (2 ^ 17 + 1) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm_1 : Fits w (18 * ℓ + 2 ^ 26 + 1) := lt_of_lt_of_le (by omega) hPow64
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a := by
    subst hAnsEq; exact mprimSessHonestBoth_imp_short S
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel rem snap_w _ _ _ _
      have hCD := evalRAMPhase_liftRegs4 (spec := MPrimGA ℓ Pt + SessGA ℓ) w R.tCD R.chDoneP
        snap_w [b]
      refine ⟨?_, ?_⟩
      · simp only [runRAMStage1Loop, OracleComp.construct_pure, map_bind, simulateQ_bind,
          map_pure, simulateQ_pure, runStage1Res]
        change (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none (liftRegs4 R.chDoneP)
            R.tCD snap_w [b]) >>= fun pr =>
          pure (ws.cCh.decodeOut pr.1, RAMTransducerMid.done b (proj4 pr.2))) = _
        rw [← hCD, simulateQ_map, bind_map_left]; rfl
      · simp only [runRAMStage1Loop, OracleComp.construct_pure, map_bind, simulateQ_bind,
          map_pure, simulateQ_pure, runStage1Res]; rfl
  | query_bind q mx ih =>
      intro fuel rem snap_w hAdv hInv1 hHon hPau
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hAdv ⊢
        refine ⟨?_, ?_⟩
        · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind, simulateQ_bind,
            runStage1Res]
          exact bind_congr fun v => (ih v fuel rem snap_w (hAdv v) hInv1 hHon hPau).1
        · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind, simulateQ_bind,
            runStage1Res]
          exact bind_congr fun v => (ih v fuel rem snap_w (hAdv v) hInv1 hHon hPau).2
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAdv ⊢
        obtain ⟨hFPos, hLen, hRemPos, hAdvNext⟩ := hAdv
        cases fuel with
        | zero => omega
        | succ f' =>
            obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
            have hStepEq := stepFuel_wrapHaltCap2_pre ℓ w R ws.game gq
            obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre f' (proj4 snap_w) gq hInv1 hLen
            have hLenOK : ∀ pr ∈ support (simulateQ
                (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK ws.game gq) (proj4 snap_w) (bTag :: tl))),
                pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1 := by
              intro pr hpr0
              have hpr := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0
              rw [← hEncEq] at hpr
              have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hpr
              have hP1 := hPau gq hLen pr hpr
              cases hp1 : pr.1 with
              | nil => rw [hp1] at hH1; exact False.elim hH1
              | cons bOut tlOut =>
                  rw [hp1] at hH1 hP1
                  cases bOut with
                  | true => simp only [List.length_cons, hP1.2]; cases bTag <;> simp
                  | false =>
                      have hSh := hH1.2.1.1
                      unfold ShortAnsAt at hSh
                      rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hH1.1] at hSh
                      simp only [List.length_cons]
                      cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
            have hWrapEq := (wrapHaltCapByTag_phaseHaltsFlat_and_honest
              (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
              hw4 hCap217_1 hCapSm_1 hQLe (hEncEq ▸ hH) (hEncEq ▸ hCnt) (hEncEq ▸ hWds)
              (hEncEq ▸ hCan)).2.2 (MPrimSessHonestBoth ℓ) hHonSub hLenOK
            rw [← hEncEq, ← hStepEq] at hWrapEq
            have hPreInv : ∀ pr ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK ws.game gq) (proj4 snap_w) (BitCodec.encode gq))),
                match pr.1 with | false :: _ => pack.Inv1 f' pr.2 | _ => True := by
              intro pr hpr
              have hP := (post_of_stepAt_evalRAMPhase hH
                (support_restrictAnsPred_subset_supportAnsAt hHonSub _ pr hpr)).2
              rcases hpr1 : pr.1 with _ | ⟨_ | _, _⟩
              · trivial
              · simp only [hpr1] at hP; exact hP.2.1
              · trivial
            have hRHS :
                runStage1Res (Pt := Pt) S ℓ w R P_bh
                  ((query (spec := unifSpec + specAnsPred (BhG S ℓ) P_bh) (.inr gq) :
                      OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) _) >>=
                    fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1))
                  (f' + 1) (proj4 snap_w) =
                (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                    (stepFuel w R.tPre R.tPreK ws.game gq) (proj4 snap_w) (BitCodec.encode gq)) >>=
                  fun pr =>
                    match pr.1 with
                    | true :: chBits =>
                        pure (ws.cCh.decodeOut chBits,
                          .paused gq pr.2 fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1))
                    | false :: respBits =>
                        @dite _ (P_bh gq (ws.game.decR gq respBits)) (Classical.propDecidable _)
                          (fun _ =>
                            runStage1Res (Pt := Pt) S ℓ w R P_bh
                              (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                                (mx (ws.game.decR gq respBits))) f' pr.2)
                          (fun _ => pure (ws.cCh.decodeOut [], .done false pr.2))
                    | [] => pure (ws.cCh.decodeOut [], .done false pr.2)) := rfl
            refine ⟨?_, ?_⟩
            · refine Eq.trans ?_ hRHS.symm
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind, bind_assoc]
              have hStep :
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                        (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap_w (BitCodec.encode gq)) >>=
                    fun pr =>
                      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                        (match pr.1 with
                          | true :: chBits => pure (ws.cCh.decodeOut chBits, .paused gq pr.2 mx)
                          | false :: respBits =>
                              runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                                Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                                ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq respBits)) f' pr.2
                          | [] =>
                              runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                                Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                                ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq [])) f' pr.2) >>=
                      fun x => simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                        (pure (Prod.map id (midToRes P_bh proj4) x))) =
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                        (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap_w (BitCodec.encode gq)) >>=
                    fun pr =>
                      match pr.1 with
                      | true :: chBits =>
                          pure (ws.cCh.decodeOut chBits,
                            .paused gq (proj4 pr.2) fun a =>
                              simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1))
                      | false :: respBits =>
                          @dite _ (P_bh gq (ws.game.decR gq respBits)) (Classical.propDecidable _)
                            (fun _ =>
                              runStage1Res (Pt := Pt) S ℓ w R P_bh
                                (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                                  (mx (ws.game.decR gq respBits))) f' (proj4 pr.2))
                            (fun _ => pure (ws.cCh.decodeOut [], .done false (proj4 pr.2)))
                      | [] => pure (ws.cCh.decodeOut [], .done false (proj4 pr.2))) := by
                refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
                have hpr' : (pr.1, proj4 pr.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK ws.game gq) (proj4 snap_w) (BitCodec.encode gq))) := by
                  rw [← hWrapEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
                have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr'
                have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen _ hprH
                have hP1 := hPau gq hLen _ hprH
                have hI1 := hPreInv _ hpr'
                cases hp1 : pr.1 with
                | nil => rw [hp1] at hH1; exact False.elim hH1
                | cons bOut tlOut =>
                    rw [hp1] at hH1 hP1 hI1
                    cases bOut with
                    | true => dsimp only [Prod.map, id, midToRes]; rfl
                    | false =>
                        simp only [hH1.2.1, ↓reduceDIte]
                        have hIH := (ih (ws.game.decR gq tlOut) f'
                          (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2
                          (hAdvNext ⟨ws.game.decR gq tlOut, hH1.2.1⟩) hI1 hH1.2.2 hP1).1
                        rw [map_eq_bind_pure_comp, simulateQ_bind] at hIH
                        exact hIH
              exact hStep.trans (by rw [← hWrapEq, simulateQ_map, bind_map_left]; rfl)
            · refine Eq.trans ?_ hRHS.symm
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind, bind_assoc]
              refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
              have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr
              have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hprH
              have hP1 := hPau gq hLen pr hprH
              have hI1 := hPreInv pr hpr
              cases hp1 : pr.1 with
              | nil => rw [hp1] at hH1; exact False.elim hH1
              | cons bOut tlOut =>
                  rw [hp1] at hH1 hP1 hI1
                  cases bOut with
                  | true => simp [midToRes]
                  | false =>
                      simp only [hH1.2.1, ↓reduceDIte]
                      have hProjLift := proj4_lift4Snap pr.2
                      have hRes := (ih (ws.game.decR gq tlOut) f'
                        (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) (lift4Snap pr.2)
                        (hAdvNext ⟨ws.game.decR gq tlOut, hH1.2.1⟩)
                        (hProjLift.symm ▸ hI1) (hProjLift.symm ▸ hH1.2.2) (hProjLift.symm ▸ hP1)).2
                      rw [hProjLift, map_eq_bind_pure_comp, simulateQ_bind] at hRes
                      exact hRes

theorem advGameBoundedRes_mono_fuel {S : Setup} {ℓ nIO : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop}
    (X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool) :
    ∀ {f₁ f₂ : ℕ} {rem : Fin 2 → ℕ}, f₁ ≤ f₂ →
      AdvGameBoundedRes P_bh nIO f₁ rem X → AdvGameBoundedRes P_bh nIO f₂ rem X := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q mx ih =>
      intro f₁ f₂ rem hLe hAdv
      rcases q with u | gq
      · exact fun v => ih v hLe (hAdv v)
      · obtain ⟨hF, hLen, hRem, hNext⟩ := hAdv
        exact ⟨lt_of_lt_of_le hF hLe, hLen, hRem, fun a => ih a (by omega) (hNext a)⟩

theorem mpArgs_sim_eq_simMPrimAdv {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW) :
    (ModelPrimArgs.mk MP.P ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT,
      MP.sP.lam⟩).sim W = simMPrimAdv ℓ Pt MP W := by
  funext q
  rcases q with u | ((p | p) | wq) <;> rfl

theorem capQ_modelCls_eq_of_isQueryBoundP {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    ∀ (qS c : ℕ),
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonest ℓ)) X)
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![qS, c] j)) →
      eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (MainSecurity.capQ (modelCls ℓ Pt (SessGA ℓ).Domain) ![qS, c]
            (modelDflt ℓ Pt (SessGA ℓ) bhModelSmDefault) X))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) := by
  let cls := modelCls ℓ Pt (SessGA ℓ).Domain
  let dflt := modelDflt ℓ Pt (SessGA ℓ) bhModelSmDefault
  have hUnfStep : ∀ (q : (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain)
      (mx : (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Range q → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
      (b : Fin 2 → ℕ),
      (¬ ∃ j : Fin 2, cls j q = true ∧ b j = 0) →
      ((simulateQ (MainSecurity.capImpl cls dflt)
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) q) >>= mx)).run' b) =
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) q) >>=
          fun r => (simulateQ (MainSecurity.capImpl cls dflt) (mx r)).run' (MainSecurity.capDec cls q b)) := by
    intro q mx b hNo
    unfold StateT.run'
    rw [simulateQ_bind, simulateQ_spec_query]
    change Prod.fst <$> ((MainSecurity.capImpl cls dflt q b) >>= fun x =>
      (simulateQ (MainSecurity.capImpl cls dflt) (mx x.1)).run x.2) = _
    simp only [MainSecurity.capImpl, hNo, ↓reduceIte, bind_map_left, map_bind]; rfl
  have hCapRun : ∀ (Z : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) (b : Fin 2 → ℕ),
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonest ℓ)) Z)
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (b j)) →
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          ((simulateQ (MainSecurity.capImpl cls dflt) Z).run' b)) =
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Z) := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure a =>
        intro b _
        change simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.fst <$> pure (a, b))) = _
        simp
    | query_bind q mx ih =>
        intro b hQB
        have hStep := fun j => by
          have hj := hQB j; rw [simulateQ_bind, simulateQ_spec_query] at hj; exact hj
        let b' := MainSecurity.capDec cls q b
        rcases q with u | (pq | sq)
        · have hDecEq : b' = b := by funext j; fin_cases j <;> simp [b', MainSecurity.capDec, cls, modelCls]
          rw [hUnfStep (.inl u) mx b (by rintro ⟨j, hj, _⟩; fin_cases j <;> simp [cls, modelCls] at hj),
            show MainSecurity.capDec cls (.inl u) b = b from hDecEq]
          rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          dsimp only [simMPrimAdv]; rw [simulateQ_query_loc]
          refine bind_congr fun r => ih r b fun j => ?_
          have hj := hStep j; simp only [restrictAnsPred] at hj; rw [isQueryBoundP_q_bind_iff] at hj
          simpa using hj.2 r
        · have hPos : 0 < b 1 := by
            have hj := hStep 1
            simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hj
            rw [isQueryBoundP_q_bind_iff] at hj; exact hj.1.resolve_left (by simp [modelSessChalPreds])
          rw [hUnfStep (.inr (.inl pq)) mx b (by
            rintro ⟨j, hj, hb0⟩; fin_cases j
            · simp [cls, modelCls] at hj
            · exact Nat.ne_of_gt hPos hb0)]
          simp only [simulateQ_bind, simulateQ_spec_query]
          refine oracleComp_bind_congr_support _ _ _ fun y hy => ?_
          have hHy : MPrimSessHonest ℓ (.inl pq) y :=
            (mprim_honestBoth_of_sim MP hPt hP hSpqr
              (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) (fun _ => rfl) pq y hy).1
          refine ih y b' fun j => ?_
          have hj := hStep j
          simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hj
          rw [isQueryBoundP_q_bind_iff] at hj
          have h2 := hj.2 ⟨y, hHy⟩
          fin_cases j <;> simpa [b', MainSecurity.capDec, cls, modelCls, modelSessChalPreds] using h2
        · have hPos : 0 < b 0 := by
            have hj := hStep 0
            simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hj
            rw [isQueryBoundP_q_bind_iff] at hj; exact hj.1.resolve_left (by simp [modelSessChalPreds])
          rw [hUnfStep (.inr (.inr sq)) mx b (by
            rintro ⟨j, hj, hb0⟩; fin_cases j
            · exact Nat.ne_of_gt hPos hb0
            · simp [cls, modelCls] at hj)]
          rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          dsimp only [simMPrimAdv]; rw [simulateQ_query_loc]
          simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
          refine bind_congr fun (a : { y // SessHonestAns ℓ sq y }) => ih a.1 b' fun j => ?_
          have hj := hStep j
          simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hj
          rw [isQueryBoundP_q_bind_iff] at hj
          have h2 := hj.2 a
          fin_cases j <;> simpa [b', MainSecurity.capDec, cls, modelCls, modelSessChalPreds] using h2
  exact fun qS c hQB => hCapRun X ![qS, c] hQB

theorem isQueryBoundP_simMPrimAdv_restrictAnsPred {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    ∀ {qMax : ℕ},
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) X)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true)
        qMax →
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))
        (fun q => q.isRight = true) qMax := by
  have hLiftZero : ∀ {β : Type} (c0 : ProbComp β),
      IsQueryBoundP (liftM c0 : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) β)
        (fun q => q.isRight = true) 0 := by
    intro β c0
    induction c0 using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u' my ihy =>
        change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))
          (.inl u')) >>= fun r => (liftM (my r) : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) β)) _ 0
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ihy r⟩
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q mx ih =>
      intro qMax hX
      rcases q with u | (pq | sq)
      · rw [simulateQ_bind, simulateQ_spec_query] at hX
        simp only [restrictAnsPred] at hX; rw [isQueryBoundP_q_bind_iff] at hX
        rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
        dsimp only [simMPrimAdv]; rw [simulateQ_query_loc, restrictAnsPred, isQueryBoundP_q_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hX.2 r)⟩
      · rw [simulateQ_bind, simulateQ_spec_query] at hX
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX
        rw [isQueryBoundP_q_bind_iff] at hX
        simp only [simulateQ_bind, simulateQ_spec_query]
        refine Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem.isQueryBoundP_bind_zero_left_flat ?_ ?_
        · cases pq <;> (dsimp only [simMPrimAdv]; rw [simulateQ_liftM_unif _ (fun _ => rfl)]; exact hLiftZero _)
        · intro y hy
          have hHy := mprim_honestBoth_of_sim MP hPt hP hSpqr
            (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) (fun _ => rfl) pq y hy
          have h2 := hX.2 ⟨y, hHy⟩
          simp only [modelSessChalPreds, Bool.false_eq_true, ↓reduceIte] at h2
          exact ih y h2
      · rw [simulateQ_bind, simulateQ_spec_query] at hX
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hX
        rw [isQueryBoundP_q_bind_iff] at hX
        have hPos : 0 < qMax := hX.1.resolve_left (by simp [modelSessChalPreds])
        rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
        dsimp only [simMPrimAdv]; rw [simulateQ_query_loc]
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_q_bind_iff]
        refine ⟨Or.inr hPos, fun a => ?_⟩
        have h2 := hX.2 a
        simp only [modelSessChalPreds, ↓reduceIte] at h2
        simpa using ih a.1 h2

/-- **Shared `wrapHaltCap2 ℓ R` ↔ `(prefixStage1, prefixStage2)` Exact Coupling & `hSessQB` Bridge**
for ANY pair `(B_raw, B_cap)` satisfying `eqOnAnsPred P_bh B_cap B_raw` and `AdvGameBounded B_cap`
(serves BOTH Model `B_raw = evalOracleRAM p_A'` and CLI `B_raw = simMPrimAdv (R₁.evalKernel ...)`!). -/
theorem flatPrefixWrap_kernel_coupling {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n nIO nAns qTot qMax c S_R Q_R W_R : ℕ)
    (counts : Fin 2 → ℕ) (MP : ModelPrimBundle ℓ Pt)
    (R : TwoStageRAMTransducer) (flip : Bool)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (hqMax_le : qMax ≤ qTot)
    (hAnsEq : nAns = sessionGameAnsBound ℓ qep n)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    (hHonest :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    (hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R)
    {B_cap B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hAdvCap : AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_cap)
    (hEqCapRaw :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      eqOnAnsPred (spec := BhG S ℓ)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        B_cap B_raw)
    (hCapsCap :
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot)),
        ∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qMax, c] j))) :
    let Rw := wrapHaltCap2 ℓ R
    let ws := prefixWire S ℓ Pt
    let MP_args : ModelPrimArgs ℓ Pt :=
      ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
    let oa_k := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))
    let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf MP.sP.C.F MP.sP.K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr MP.sP.C (spqrV1SessionUniformCoins MP.sP.C.F MP.sP.K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr MP.sP.decT MP.sP.encT) X
    (∀ y ∈ support oa_k,
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
        (fun q' => q'.isRight = true) qMax) ∧
    (oa_cap >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) =ᵈ
    (oa_k >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) := by
  intro Rw ws MP_args oa_k oa_cap runTrack
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) q a := by
    subst hAnsEq; exact mprimSessHonestBoth_imp_short S
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
    _root_.MainSecurity.OracleRangeCodec.codec
  let P_bh := fun t a =>
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  have hAdvResCap := advGameBoundedRes_of_advGameBounded (Pt := Pt) P_bh B_cap hAdvCap
  have hAdvResRaw : AdvGameBoundedRes P_bh nIO qTot counts
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_raw) := by
    rw [← hEqCapRaw]; exact hAdvResCap
  have hInitSupAt := fun {α : Type} (c0 : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) =>
    support_restrictAnsPred_subset_supportAnsAt hHonSub c0
  -- 1. Factor BOTH `Rw.eval1Kernel B_raw` and `R.eval1Kernel B_cap` to the SAME `eval1Res`!
  let eval1Res :
      OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool R.r) :=
    simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) []) >>= fun pr =>
      runStage1Res (Pt := Pt) S ℓ w R P_bh
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_cap) qTot pr.2
  have hEv1Rw :
      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (Prod.map id (midToRes P_bh proj4) <$>
          Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot) = eval1Res := by
    unfold TwoStageRAMTransducer.eval1Kernel
    dsimp only [ws, Rw, wrapHaltCap2, prefixWire]
    rw [map_bind, simulateQ_bind]
    have hInit := evalRAMPhase_liftRegs4 (spec := MPrimGA ℓ Pt + SessGA ℓ) w R.tInit R.initP
      (RAMSnapshot.empty (R.r + 4)) []
    rw [proj4_empty] at hInit
    have hInner :
        (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none (liftRegs4 R.initP)
              R.tInit (RAMSnapshot.empty (R.r + 4)) []) >>=
          fun pr =>
            simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
              (Prod.map id (midToRes P_bh proj4) <$>
                runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                  ws.game ws.cCh ws.cAOut B_raw qTot pr.2)) =
        (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none (liftRegs4 R.initP)
              R.tInit (RAMSnapshot.empty (R.r + 4)) []) >>=
          fun pr =>
            runStage1Res (Pt := Pt) S ℓ w R P_bh
              (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_cap) qTot (proj4 pr.2)) := by
      refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
      have hpr' : (pr.1, proj4 pr.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) [])) := by
        rw [← hInit, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
      have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr'
      have hInv1 := (post_of_stepAt_evalRAMPhase pack.hInit.1.choose_spec.2 (hInitSupAt _ _ hpr')).2
      have hFac := (runRAMStage1Loop_factor_res S ℓ qep w n nIO nAns qTot S_R Q_R W_R counts R
        hWin hℓ hAnsEq pack B_raw qTot counts pr.2 hAdvResRaw hInv1
        (hHonest () trivial _ hprH) (hPauseOK _ hprH)).1
      rw [hFac, hEqCapRaw]
    have hInitSim := congrArg (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))) hInit
    rw [simulateQ_map] at hInitSim
    exact hInner.trans (by dsimp only [eval1Res]; rw [← hInitSim, bind_map_left]; rfl)
  have hEv1R :
      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (Prod.map id (midToRes P_bh id) <$>
          R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot) = eval1Res := by
    unfold TwoStageRAMTransducer.eval1Kernel
    dsimp only [ws, prefixWire]
    rw [map_bind, simulateQ_bind]
    refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
    have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr
    have hInv1 := (post_of_stepAt_evalRAMPhase pack.hInit.1.choose_spec.2 (hInitSupAt _ _ hpr)).2
    have hProjLift := proj4_lift4Snap pr.2
    have hFac := (runRAMStage1Loop_factor_res S ℓ qep w n nIO nAns qTot S_R Q_R W_R counts R
      hWin hℓ hAnsEq pack B_cap qTot counts (lift4Snap pr.2) hAdvResCap
      (hProjLift.symm ▸ hInv1) (hProjLift.symm ▸ hHonest () trivial _ hprH)
      (hProjLift.symm ▸ hPauseOK _ hprH)).2
    rwa [hProjLift] at hFac
  -- 2. Stage-1 support invariants along `eval1Res`
  have hMidInvLoop : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r),
      fuel ≤ qTot →
      AdvGameBoundedRes P_bh nIO fuel rem (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) →
      pack.Inv1 fuel snap →
      RAMStage1LoopHonestRespPred ws R w RAMMacros.none 2 qTot nIO P_bh
        (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) fuel rem snap →
      PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel snap →
      ∀ p ∈ support (runStage1Res (Pt := Pt) S ℓ w R P_bh
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) fuel snap),
        match p.2 with
        | .done _ sn => pack.Inv2 qTot sn
        | .paused gq sn cont =>
            pack.InvPau gq sn ∧ bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
            (∃ rem',
              RAMStage2PausedHonestRespPred ws R w RAMMacros.none 2 qTot rem' nIO P_bh
                (fun _ _ => True) (MPrimSessHonest ℓ)
                (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0) gq sn ∧
              ∀ a, AdvGameBoundedRes P_bh nIO qTot rem' (cont a)) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro fuel rem snap _ _ hInv1 _ _ p hp
        simp only [simulateQ_pure, runStage1Res, OracleComp.construct_pure, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨pr, hpr, rfl⟩ := hp
        exact (post_of_stepAt_evalRAMPhase
          (pack.hCD fuel snap b hInv1).1.choose_spec.2 (hInitSupAt _ _ hpr)).2.2
    | query_bind q mx ih =>
        intro fuel rem snap hFuelLe hAdv hInv1 hHon hPau p hp
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hAdv hp
          change p ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) (.inl u)) >>=
            fun v => runStage1Res (Pt := Pt) S ℓ w R P_bh (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx v)) fuel snap) at hp
          rw [mem_support_bind_iff] at hp
          obtain ⟨v, _, hv⟩ := hp
          exact ih v fuel rem snap hFuelLe (hAdv v) hInv1 hHon hPau p hv
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAdv hp
          obtain ⟨hFPos, hLen, hRemPos, hAdvNext⟩ := hAdv
          cases fuel with
          | zero => omega
          | succ f' =>
              have hP0 : p ∈ support
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)) >>=
                    fun pr =>
                      match pr.1 with
                      | true :: chBits =>
                          pure (ws.cCh.decodeOut chBits,
                            .paused gq pr.2 fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1))
                      | false :: respBits =>
                          @dite _ (P_bh gq (ws.game.decR gq respBits)) (Classical.propDecidable _)
                            (fun _ =>
                              runStage1Res (Pt := Pt) S ℓ w R P_bh
                                (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                                  (mx (ws.game.decR gq respBits))) f' pr.2)
                            (fun _ => pure (ws.cCh.decodeOut [], .done false pr.2))
                      | [] => pure (ws.cCh.decodeOut [], .done false pr.2)) := hp
              rw [mem_support_bind_iff] at hP0
              obtain ⟨pr, hpr, hCont⟩ := hP0
              have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr
              have hH1 := hHon.2 gq (bhQueryKind gq) rfl hRemPos hLen pr hprH
              have hP1 := hPau gq hLen pr hprH
              have hPost := (post_of_stepAt_evalRAMPhase
                (pack.hPre f' snap gq hInv1 hLen).1.choose_spec.2 (hInitSupAt _ _ hpr)).2
              cases hp1 : pr.1 with
              | nil => rw [hp1] at hH1; exact False.elim hH1
              | cons bOut tlOut =>
                  rw [hp1] at hH1 hP1 hPost hCont
                  cases bOut with
                  | true =>
                      simp only [support_pure, Set.mem_singleton_iff] at hCont
                      subst hCont
                      refine ⟨hPost.2, hP1.1, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1),
                        fun x₂ _ p₁ hp₁ => hH1.2 x₂ trivial p₁ hp₁,
                        fun a => advGameBoundedRes_mono_fuel _ (by omega) (hAdvNext a)⟩
                  | false =>
                      simp only [hH1.2.1, ↓reduceDIte] at hCont
                      exact ih (ws.game.decR gq tlOut) f'
                        (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) pr.2
                        (by omega) (hAdvNext ⟨ws.game.decR gq tlOut, hH1.2.1⟩) hPost.2.1 hH1.2.2 hP1 p hCont
  have hEval1ResInv : ∀ p ∈ support eval1Res,
      match p.2 with
      | .done _ sn => pack.Inv2 qTot sn
      | .paused gq sn cont =>
          pack.InvPau gq sn ∧ bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
          (∃ rem',
            RAMStage2PausedHonestRespPred ws R w RAMMacros.none 2 qTot rem' nIO P_bh
              (fun _ _ => True) (MPrimSessHonest ℓ)
              (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0) gq sn ∧
            ∀ a, AdvGameBoundedRes P_bh nIO qTot rem' (cont a)) := by
    intro p hp
    dsimp only [eval1Res] at hp
    rw [mem_support_bind_iff] at hp
    obtain ⟨pr, hpr, hp'⟩ := hp
    have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr
    have hInv1 := (post_of_stepAt_evalRAMPhase pack.hInit.1.choose_spec.2 (hInitSupAt _ _ hpr)).2
    exact hMidInvLoop B_cap qTot counts pr.2 le_rfl hAdvResCap hInv1
      (hHonest () trivial _ hprH) (hPauseOK _ hprH) p hp'
  -- 3. `eval2Kernel` equality for ANY `(m₁, m₂)` with `midToRes P_bh proj4 m₁ = midToRes P_bh id m₂ ∈ support eval1Res`!
  have hEv2Eq : ∀ (ctx : PrefixCtx) (m₁ : RAMTransducerMid (BhG S ℓ) Bool Rw.r)
      (m₂ : RAMTransducerMid (BhG S ℓ) Bool R.r),
      midToRes P_bh proj4 m₁ = midToRes P_bh id m₂ →
      (ctx, midToRes P_bh id m₂) ∈ support eval1Res →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Rw.eval2Kernel w RAMMacros.none ws m₁ flip qTot) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (R.eval2Kernel w RAMMacros.none ws m₂ flip qTot) := by
    intro ctx m₁ m₂ hMEq hMem
    have hInv := hEval1ResInv (ctx, midToRes P_bh id m₂) hMem
    cases m₁ with
    | done b₁ sn₁ =>
        cases m₂ with
        | paused _ _ _ => simp [midToRes] at hMEq
        | done b₂ sn₂ =>
            simp only [midToRes, id_eq, RAMTransducerMid.done.injEq] at hMEq
            rcases hMEq with ⟨rfl, hSnEq⟩
            unfold TwoStageRAMTransducer.eval2Kernel
            dsimp only [Rw, wrapHaltCap2, ws, prefixWire]
            rw [simulateQ_bind, simulateQ_bind]
            have hFin := evalRAMPhase_liftRegs4 (spec := MPrimGA ℓ Pt + SessGA ℓ) w R.tFin R.finishP
              sn₁ [b₁, flip]
            rw [hSnEq] at hFin
            have hFinSim := congrArg (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))) hFin
            rw [simulateQ_map] at hFinSim
            change (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none (liftRegs4 R.finishP)
                  R.tFin sn₁ [b₁, flip]) >>= _) =
              (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP
                  R.tFin sn₂ [b₁, flip]) >>= _)
            rw [← hFinSim, bind_map_left]; rfl
    | paused gq₁ sn₁ cont₁ =>
        cases m₂ with
        | done _ _ => simp [midToRes] at hMEq
        | paused gq₂ sn₂ cont₂ =>
            simp only [midToRes, id_eq, RAMTransducerMid.paused.injEq] at hMEq
            rcases hMEq with ⟨rfl, hSnEq, hContEq⟩
            have hContFun : ∀ a : { x : (BhG S ℓ).Range gq₁ // P_bh gq₁ x },
                simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont₁ a.1) =
                simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont₂ a.1) := by
              intro a; exact congrFun (eq_of_heq hContEq) a
            dsimp only [midToRes, id_eq] at hInv
            obtain ⟨hInvPau, hTight217, rem', hPauHon, hAdvCont⟩ := hInv
            obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq₁ sn₂ flip hInvPau
            have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
                  sn₂ [flip])),
                pr.1.length ≤ 2 ^ 17 := by
              intro pr hpr0
              have hpr := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr0
              have hH1 := hPauHon flip trivial pr hpr
              have hSh := hH1.2.1.1
              unfold ShortAnsAt at hSh
              rw [bhGA_encode_sigma_eq S ℓ gq₁ _, List.length_append, ← hH1.1, hTight217] at hSh
              omega
            have hResEq := (wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17) (snap_w := sn₁)
              hw0 hCap217 hQLe (hSnEq.symm ▸ hH) (hSnEq.symm ▸ hCnt) (hSnEq.symm ▸ hWds)
              (hSnEq.symm ▸ hCan)).2.2 (MPrimSessHonestBoth ℓ) hHonSub (hSnEq.symm ▸ hLenOK)
            rw [hSnEq] at hResEq
            unfold TwoStageRAMTransducer.eval2Kernel
            dsimp only [Rw, wrapHaltCap2, ws, prefixWire]
            rw [simulateQ_bind, simulateQ_bind]
            have hBody :
                (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
                      sn₁ [flip]) >>=
                  fun pr =>
                    simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                        (cont₁ (ws.game.decR gq₁ pr.1)) qTot pr.2 >>= fun p2 =>
                        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP
                          Rw.tFin p2.2 [p2.1, flip] >>= fun p3 => pure (ws.cOut.decodeOut p3.1))) =
                (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
                      sn₁ [flip]) >>=
                  fun pr =>
                    simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
                        (cont₂ (ws.game.decR gq₁ pr.1)) qTot (proj4 pr.2) >>= fun p2 =>
                        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP
                          R.tFin p2.2 [p2.1, flip] >>= fun p3 => pure (ws.cOut.decodeOut p3.1))) := by
              refine oracleComp_bind_congr_support _ _ _ fun pr hpr => ?_
              have hpr' : (pr.1, proj4 pr.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
                    sn₂ [flip])) := by
                rw [← hResEq, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hpr
              have hprH := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hpr'
              have hH1 := hPauHon flip trivial _ hprH
              have hPostRes := (post_of_stepAt_evalRAMPhase hH (hInitSupAt _ _ hpr')).2
              have hNe : pr.1 ≠ [] := by
                intro hNil; rw [hNil] at hH1
                have hPos := encode_bhRange_pos S ℓ gq₁ (ws.game.decR gq₁ [])
                rw [← hH1.1] at hPos; exact Nat.not_lt_zero 0 hPos
              have hInv2 : pack.Inv2 qTot (proj4 pr.2) := by
                rcases hPostRes with hN | ⟨_, hI2, _⟩
                · exact absurd hN hNe
                · exact hI2
              have hAdv1 : AdvGameBoundedRes P_bh nIO qTot rem'
                  (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                    (cont₁ (ws.game.decR gq₁ pr.1))) := by
                rw [hContFun ⟨ws.game.decR gq₁ pr.1, hH1.2.1⟩]
                exact hAdvCont ⟨ws.game.decR gq₁ pr.1, hH1.2.1⟩
              have hAdv2 : AdvGameBoundedRes P_bh nIO qTot rem'
                  (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
                    (cont₂ (ws.game.decR gq₁ pr.1))) :=
                hAdvCont ⟨ws.game.decR gq₁ pr.1, hH1.2.1⟩
              have hL1 := (runRAMHandleLoop_factor_res S ℓ qep w n nIO nAns qTot S_R Q_R W_R counts R
                hWin hℓ hAnsEq pack (cont₁ (ws.game.decR gq₁ pr.1)) qTot rem' pr.2
                hAdv1 hInv2 hH1.2.2).1
              have hL2 := (runRAMHandleLoop_factor_res S ℓ qep w n nIO nAns qTot S_R Q_R W_R counts R
                hWin hℓ hAnsEq pack (cont₂ (ws.game.decR gq₁ pr.1)) qTot rem' pr.2
                hAdv2 hInv2 hH1.2.2).2
              have hLoopEq :
                  simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (Prod.map id proj4 <$>
                      runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                        (cont₁ (ws.game.decR gq₁ pr.1)) qTot pr.2) =
                  simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                    (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
                      (cont₂ (ws.game.decR gq₁ pr.1)) qTot (proj4 pr.2)) := by
                rw [hL1, hL2, hContFun ⟨ws.game.decR gq₁ pr.1, hH1.2.1⟩]
              rw [simulateQ_bind, simulateQ_bind]
              have hFinStep :
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                        (cont₁ (ws.game.decR gq₁ pr.1)) qTot pr.2) >>=
                    fun p2 =>
                      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                          (liftRegs4 R.finishP) R.tFin p2.2 [p2.1, flip] >>=
                          fun p3 => pure (ws.cOut.decodeOut p3.1))) =
                  (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                      (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                        (cont₁ (ws.game.decR gq₁ pr.1)) qTot pr.2) >>=
                    fun p2 =>
                      simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                          R.finishP R.tFin (proj4 p2.2) [p2.1, flip] >>=
                          fun p3 => pure (ws.cOut.decodeOut p3.1))) := by
                refine bind_congr fun p2 => ?_
                rw [simulateQ_bind, simulateQ_bind]
                have hF := evalRAMPhase_liftRegs4 (spec := MPrimGA ℓ Pt + SessGA ℓ) w R.tFin R.finishP
                  p2.2 [p2.1, flip]
                have hFSim := congrArg (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))) hF
                rw [simulateQ_map] at hFSim
                rw [← hFSim, bind_map_left]; rfl
              exact hFinStep.trans (by rw [← hLoopEq, simulateQ_map, bind_map_left]; rfl)
            have hResSim := hResEq
            rw [simulateQ_map] at hResSim
            exact hBody.trans (by
              dsimp only [Rw, wrapHaltCap2, ws, prefixWire]
              change _ = simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes sn₂ [flip]) >>= _
              rw [← hResSim, bind_map_left]; rfl)
  -- 4. Stage-1 pushforward equality under `Prod.map id (midToRes P_bh _)`!
  let p4 : RAMSnapshot Rw.r → RAMSnapshot R.r := proj4
  have hCapsCapBoth1 : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot))
      (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true) 0 :=
    isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ (hCapsCap.1 0)
  have hZeroR : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot)))
      (fun q => q.isRight = true) 0 :=
    isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ hCapsCapBoth1
  have hZeroRw : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))
      (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true) 0 := by
    have h1 := (isQueryBoundP_map_iff _ (Prod.map id (midToRes P_bh id)) _).2 hCapsCapBoth1
    rw [← simulateQ_map, hEv1R, ← hEv1Rw] at h1
    change IsQueryBoundP
      (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (Prod.map id (midToRes P_bh p4) <$> Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot)) _ 0 at h1
    rw [simulateQ_map] at h1
    exact (isQueryBoundP_map_iff _ (Prod.map id (midToRes P_bh p4)) _).1 h1
  have hZeroRwS : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot)))
      (fun q => q.isRight = true) 0 :=
    isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ hZeroRw
  -- Helper: if `X` makes 0 `SessGA ℓ` queries under `restrictAnsPred (SessHonestAns ℓ)`, then
  -- `stageOneAsProbComp X` factors through `simulateQ dropSess (simulateQ (restrictAnsPred ...) X)`.
  let dropSess : QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) ProbComp := fun q =>
    match q with
    | .inl u => liftM (OracleSpec.query (spec := unifSpec) u)
    | .inr sq => pure ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩
  have hStage1Drop : ∀ {α : Type} (Z : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) Z)
        (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z =
        simulateQ dropSess (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) Z) := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure a => intro _; simp [stageOneAsProbComp]
    | query_bind q mx ih =>
        intro hZ
        rcases q with u | sq
        · simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply, QueryImpl.ofLift_apply, restrictAnsPred, dropSess] at hZ ⊢
          rw [isQueryBoundP_q_bind_iff] at hZ
          exact bind_congr fun r => ih r (by simpa using hZ.2 r)
        · exfalso
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hZ
          rw [isQueryBoundP_q_bind_iff] at hZ
          have h1 := hZ.1
          simp at h1
  have hStage1Zero : ∀ {α : Type} (X Y : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) X)
        (fun q => q.isRight = true) 0 →
      eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) X Y →
      stageOneAsProbComp X = stageOneAsProbComp Y := by
    intro α X Y hZX hEq
    have hZY : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) Y)
        (fun q => q.isRight = true) 0 := by rw [← hEq]; exact hZX
    rw [hStage1Drop X hZX, hStage1Drop Y hZY, hEq]
  have hStage1Supp : ∀ {α : Type} (Z : OracleComp (unifSpec + SessGA ℓ) α),
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) Z)
        (fun q => q.isRight = true) 0 →
      ∀ a ∈ support (stageOneAsProbComp Z),
        a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) Z) := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure b => intro _ a ha; simpa [stageOneAsProbComp] using ha
    | query_bind q mx ih =>
        intro hZ a ha
        rcases q with u | sq
        · simp only [stageOneAsProbComp, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply, QueryImpl.ofLift_apply, mem_support_bind_iff] at ha
          obtain ⟨r, _, hr⟩ := ha
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hZ ⊢
          rw [isQueryBoundP_q_bind_iff] at hZ
          rw [mem_support_bind_iff]
          exact ⟨r, by simp, ih r (by simpa using hZ.2 r) a hr⟩
        · exfalso
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hZ
          rw [isQueryBoundP_q_bind_iff] at hZ
          have h1 := hZ.1
          simp at h1
  -- `oa_cap = stageOneAsProbComp (simMPrimAdv (R.eval1Kernel B_cap))`!
  have hOaCapEq : oa_cap = stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
      (R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot)) := by
    dsimp only [oa_cap]
    unfold prefixStage1 ModelPrimArgs.run TwoStageRAMTransducer.eval1
    have hBr : ws.bridge₁ = _root_.MainSecurity.RAMBound.unifBridge (MPrimG ℓ Pt + SessG ℓ) := rfl
    rw [hBr, simulateQ_unifBridge_loc, mpArgs_sim_eq_simMPrimAdv MP (SessGA ℓ)]
    exact (hStage1Zero _ _ hZeroR
      (capQ_modelCls_eq_of_isQueryBoundP MP hPtLe hP hSpqr _ 0 c hCapsCap.1).symm).symm
  -- Pushforward equality: `Prod.map id (midToRes P_bh p4) <$> oa_k = Prod.map id (midToRes P_bh id) <$> oa_cap`!
  have hPushEq :
      Prod.map id (midToRes P_bh p4) <$> oa_k =
      Prod.map id (midToRes P_bh id) <$> oa_cap := by
    rw [hOaCapEq]
    dsimp only [oa_k]
    have hStage1Map : ∀ {α β : Type} (f : α → β) (Z : OracleComp (unifSpec + SessGA ℓ) α),
        f <$> stageOneAsProbComp Z = stageOneAsProbComp (f <$> Z) := by
      intro α β f Z; unfold stageOneAsProbComp; rw [simulateQ_map]
    rw [hStage1Map, hStage1Map]
    refine hStage1Zero _ _ ?_ ?_
    · rw [simulateQ_map]
      exact (isQueryBoundP_map_iff _ (Prod.map id (midToRes P_bh p4)) _).2 hZeroRwS
    · rw [← simulateQ_map, ← simulateQ_map]
      exact simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq MP hPtLe hP hSpqr _ _
        (hEv1Rw.trans hEv1R.symm)
  -- 5. Part 1: `hSessQB` for every `y ∈ support oa_k`!
  have hSessQB : ∀ y ∈ support oa_k,
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
        (fun q' => q'.isRight = true) qMax := by
    intro y hy
    have hMemImg : Prod.map id (midToRes P_bh p4) y ∈
        support (Prod.map id (midToRes P_bh id) <$> oa_cap) := by
      rw [← hPushEq, support_map]; exact Set.mem_image_of_mem _ hy
    rw [support_map, Set.mem_image] at hMemImg
    obtain ⟨z, hzCap, hZMap⟩ := hMemImg
    rw [hOaCapEq] at hzCap
    have hzHonBoth : z ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot)) :=
      support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ z
        (hStage1Supp _ hZeroR z hzCap)
    have hzHon := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hzHonBoth
    have hMidEq : midToRes P_bh id z.2 = midToRes P_bh p4 y.2 := congrArg Prod.snd hZMap
    have hMemRes : (z.1, midToRes P_bh id z.2) ∈ support eval1Res := by
      rw [← hEv1R, simulateQ_map, support_map]
      exact Set.mem_image_of_mem _ hzHonBoth
    have hEq2 := hEv2Eq z.1 y.2 z.2 hMidEq.symm hMemRes
    have hQBRw : IsQueryBoundP
        (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot))
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt 0 t) = true)
        qMax := by
      rw [hEq2]
      exact isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ (hCapsCap.2 z hzHon 0)
    exact isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _ hQBRw
  refine ⟨hSessQB, ?_⟩
  -- 6. Part 2: `(oa_cap >>= runTrack ∘ prefixStage2) =ᵈ (oa_k >>= runTrack ∘ simMPrimAdv ∘ Rw.eval2Kernel)`!
  -- Define a canonical `runTrack` function on `support (Prod.map id (midToRes P_bh id) <$> oa_cap)`!
  let F_res : PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool R.r → ProbComp Bool :=
    fun o_res =>
      @dite _ (∃ z ∈ support oa_cap, Prod.map id (midToRes P_bh id) z = o_res)
        (Classical.propDecidable _)
        (fun h =>
          let z := Classical.choose h
          runTrack z.1.1 z.1.2.1 z.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R z.2 flip))
        (fun _ => pure false)
  have hTrackEq_of_midEq : ∀ (z : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r)
      (y : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool Rw.r),
      z ∈ support oa_cap →
      Prod.map id (midToRes P_bh id) z = Prod.map id (midToRes P_bh p4) y →
      runTrack z.1.1 z.1.2.1 z.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R z.2 flip) =ᵈ
      runTrack y.1.1 y.1.2.1 y.1.2.2
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)) := by
    intro z y hzCap hEqMap
    have hCtxEq : z.1 = y.1 := congrArg Prod.fst hEqMap
    have hMidEq : midToRes P_bh id z.2 = midToRes P_bh p4 y.2 := congrArg Prod.snd hEqMap
    rw [hOaCapEq] at hzCap
    have hzHonBoth : z ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (R.eval1Kernel w RAMMacros.none ws (fun _ => B_cap) () qTot)) :=
      support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP hPtLe hP hSpqr _ z
        (hStage1Supp _ hZeroR z hzCap)
    have hzHon := support_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ _ hzHonBoth
    have hMemRes : (z.1, midToRes P_bh id z.2) ∈ support eval1Res := by
      rw [← hEv1R, simulateQ_map, support_map]; exact Set.mem_image_of_mem _ hzHonBoth
    have hP2 : eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
        (prefixStage2 (S := S) MP_args w qTot c R z.2 flip)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (R.eval2Kernel w RAMMacros.none ws z.2 flip qTot)) := by
      unfold prefixStage2 ModelPrimArgs.run TwoStageRAMTransducer.eval2
      have hBr2 : ws.bridge₂ = _root_.MainSecurity.RAMBound.unifBridge (MPrimG ℓ Pt + SessG ℓ) := rfl
      rw [hBr2, simulateQ_unifBridge_loc, mpArgs_sim_eq_simMPrimAdv MP (SessGA ℓ)]
      refine capQ_modelCls_eq_of_isQueryBoundP MP hPtLe hP hSpqr _ qTot c fun j => ?_
      fin_cases j
      · exact isQueryBoundP_mono_pred (hCapsCap.2 z hzHon 0) (fun _ h => h) hqMax_le
      · exact hCapsCap.2 z hzHon 1
    have hEq2 : eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
        (prefixStage2 (S := S) MP_args w qTot c R z.2 flip)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)) :=
      hP2.trans (simulateQ_simMPrimAdv_eq_of_restrictAnsPred_eq MP hPtLe hP hSpqr _ _
        (hEv2Eq z.1 y.2 z.2 hMidEq.symm hMemRes).symm)
    have hHonZ :
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (prefixStage2 (S := S) MP_args w qTot c R z.2 flip)).IsQueryBoundP
          (fun q => q matches .inr _) qMax := by
      have hQBZ := isQueryBoundP_simMPrimAdv_restrictAnsPred MP hPtLe hP hSpqr _
        (isQueryBoundP_restrictAnsPred_mono mprimSessHonestBoth_imp_honest _ (hCapsCap.2 z hzHon 0))
      have hQBZ' : IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
            (prefixStage2 (S := S) MP_args w qTot c R z.2 flip))
          (fun q => q.isRight = true) qMax := by rw [hP2]; exact hQBZ
      exact isQueryBoundP_mono_pred hQBZ' (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
    have hHonY :
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot))).IsQueryBoundP
          (fun q => q matches .inr _) qMax := by
      rw [← hEq2]; exact hHonZ
    rcases z with ⟨⟨idA₁, idB₁, s₁⟩, mz⟩
    rcases y with ⟨⟨idA₂, idB₂, s₂⟩, my⟩
    dsimp only at hCtxEq
    rcases Prod.mk.inj hCtxEq with ⟨rfl, hCtx'⟩
    rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
    exact (gameRTrackHalted_deq_of_bothHonest (Pt := Pt) ℓ MP.sP.C MP.sP.K idA₁ idB₁ qep qMax
      hq32 s₁ MP.sP.decT MP.sP.encT _ _ hHonZ hHonY
      (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEq2)).map
      Prod.fst
  have hTrackEq_cap : ∀ z₁ z₂ : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r,
      z₁ ∈ support oa_cap → z₂ ∈ support oa_cap →
      Prod.map id (midToRes P_bh id) z₁ = Prod.map id (midToRes P_bh id) z₂ →
      runTrack z₁.1.1 z₁.1.2.1 z₁.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R z₁.2 flip) =ᵈ
      runTrack z₂.1.1 z₂.1.2.1 z₂.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R z₂.2 flip) := by
    intro z₁ z₂ hz₁ hz₂ hEqMap
    have hMemImg : Prod.map id (midToRes P_bh id) z₁ ∈
        support (Prod.map id (midToRes P_bh p4) <$> oa_k) := by
      rw [hPushEq, support_map]; exact Set.mem_image_of_mem _ hz₁
    rw [support_map, Set.mem_image] at hMemImg
    obtain ⟨y, _, hyMap⟩ := hMemImg
    exact (hTrackEq_of_midEq z₁ y hz₁ hyMap.symm).trans
      (hTrackEq_of_midEq z₂ y hz₂ (hEqMap.symm.trans hyMap.symm)).symm
  have hLHS :
      (oa_cap >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) =ᵈ
      ((Prod.map id (midToRes P_bh id) <$> oa_cap) >>= F_res) := by
    rw [bind_map_left]
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun z hz => ?_)
    dsimp only [F_res]
    have hEx : ∃ z' ∈ support oa_cap,
        Prod.map id (midToRes P_bh id) z' = Prod.map id (midToRes P_bh id) z := ⟨z, hz, rfl⟩
    simp only [hEx, ↓reduceDIte]
    exact (hTrackEq_cap z (Classical.choose hEx) hz (Classical.choose_spec hEx).1
      (Classical.choose_spec hEx).2.symm).evalDist_eq
  have hRHS :
      ((Prod.map id (midToRes P_bh p4) <$> oa_k) >>= F_res) =ᵈ
      (oa_k >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) := by
    rw [bind_map_left]
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun y hy => ?_)
    dsimp only [F_res]
    have hEx : ∃ z' ∈ support oa_cap,
        Prod.map id (midToRes P_bh id) z' = Prod.map id (midToRes P_bh p4) y := by
      have hM : Prod.map id (midToRes P_bh p4) y ∈
          support (Prod.map id (midToRes P_bh id) <$> oa_cap) := by
        rw [← hPushEq, support_map]; exact Set.mem_image_of_mem _ hy
      rwa [support_map, Set.mem_image] at hM
    simp only [hEx, ↓reduceDIte]
    exact (hTrackEq_of_midEq (Classical.choose hEx) y (Classical.choose_spec hEx).1
      (Classical.choose_spec hEx).2).evalDist_eq
  exact hLHS.trans ((by rw [hPushEq] :
    ((Prod.map id (midToRes P_bh id) <$> oa_cap) >>= F_res) =ᵈ
    ((Prod.map id (midToRes P_bh p4) <$> oa_k) >>= F_res)).trans hRHS)

/-- Monotonicity of `SessMixMapsPurePreds` in the description-bit cap `D₁ ≤ D₂` for
`sessMPrimLeafPredsEqOn`. -/
theorem sessMixMapsPurePreds_mono_D {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T D₁ D₂ q c : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {Y : Type} {oa : ProbComp Y} {ida idb : Y → IdentityKey} {qep : ℕ} {s_of : Y → BitVec 256}
    {M : Y → CryptoVerification.E2E.SessionMaps Pt ℓ} {A : Y → SessAdv ℓ}
    (hD : D₁ ≤ D₂)
    (h : SessMixMapsPurePreds oa ida idb qep q s_of
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c) M A) :
    SessMixMapsPurePreds oa ida idb qep q s_of
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c) M A := by
  have hTgt : ∀ {ι : Type} {spec : OracleSpec ι} {In Out : Type}
      [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ x : spec.Domain, spec.Range x)]
      {n_in : ℕ} {ansB : spec.Domain → ℕ} {Q : ℕ} {f : In → OracleComp (unifSpec + spec) Out},
      _root_.MainSecurity.TargetRAMWithin spec w n_in ansB T Q D₁ f →
      _root_.MainSecurity.TargetRAMWithin spec w n_in ansB T Q D₂ f :=
    fun hT => Computational.Proofs.WordRAM.Link.BankedChainLinkers.targetRAMWithin_mono
      hT le_rfl le_rfl hD
  have hOracle : ∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ x : W.Domain, W.Range x)]
      {bW : W.Domain → ℕ} {qW : ℕ} {B : OracleComp (unifSpec + W) Bool},
      CryptoVerification.E2E.Abstract.SessMPrimOracleAdvRAMWithin ℓ Pt W bW MP w T D₁ qW c B →
      CryptoVerification.E2E.Abstract.SessMPrimOracleAdvRAMWithin ℓ Pt W bW MP w T D₂ qW c B := by
    rintro ιW W _ _ bW qW B ⟨g, h1, h2, h3, h4⟩
    exact ⟨g, h1, h2, hTgt h3, h4⟩
  have hPrg : ∀ {B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)},
      CryptoVerification.E2E.Abstract.SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D₁ c B →
      CryptoVerification.E2E.Abstract.SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D₂ c B := by
    rintro B ⟨g, h1, h2, h3⟩
    exact ⟨g, h1, hTgt h2, h3⟩
  have hCka : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).cka L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).cka L := by
    rintro L ⟨L', B_ram, hA, hQ, hB, hD⟩; exact ⟨L', B_ram, hA, hQ, hOracle hB, hD⟩
  have hPrng : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).prng L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).prng L := by
    rintro L ⟨L', B_ram, hA, hQ, hB, hD⟩; exact ⟨L', B_ram, hA, hQ, hOracle hB, hD⟩
  have hChain : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).chainPrg L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).chainPrg L := by
    rintro L ⟨B_ram, hB, hD⟩; exact ⟨B_ram, hPrg hB, hD⟩
  have hSalt : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).saltPrf L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).saltPrf L := by
    rintro L ⟨L', B_ram, hA, hB, hD⟩; exact ⟨L', B_ram, hA, hOracle hB, hD⟩
  have hWire : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).multiWireOtcca L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).multiWireOtcca L := by
    rintro L ⟨L', B_ram, hA, hB, hD⟩; exact ⟨L', B_ram, hA, hOracle hB, hD⟩
  have hRoot : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).rootPrg L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).rootPrg L := by
    rintro L ⟨B_ram, hB, hD⟩; exact ⟨B_ram, hPrg hB, hD⟩
  have hExt : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).extractPrf L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).extractPrf L := by
    rintro L ⟨L', B_ram, hA, hB, hD⟩; exact ⟨L', B_ram, hA, hOracle hB, hD⟩
  have hExp : ∀ {L}, (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c).expandPrg L →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c).expandPrg L := by
    rintro L ⟨B_ram, hB, hD⟩; exact ⟨B_ram, hPrg hB, hD⟩
  have hFsAuth : ∀ {qR Mf Af},
      Computational.Proofs.WordRAM.Session.AbstractBoundCollapse.FsSlotAuthMixInPreds oa ida idb qR
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c) Mf Af →
      Computational.Proofs.WordRAM.Session.AbstractBoundCollapse.FsSlotAuthMixInPreds oa ida idb qR
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c) Mf Af := fun hF =>
    ⟨fun j hj => ⟨hChain (hF.1 j hj).1, hSalt (hF.1 j hj).2⟩, fun la => hWire (hF.2 la)⟩
  have hFsPriv : ∀ {qR Mf Af},
      Computational.Proofs.WordRAM.Session.AbstractBoundCollapse.FsPrivMixInPreds oa ida idb qR
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₁ q c) Mf Af →
      Computational.Proofs.WordRAM.Session.AbstractBoundCollapse.FsPrivMixInPreds oa ida idb qR
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T D₂ q c) Mf Af := fun hF =>
    ⟨fun j hj => ⟨hChain (hF.1 j hj).1, hSalt (hF.1 j hj).2⟩, fun la => hWire (hF.2 la)⟩
  exact
    { fig8Auth := fun tL htL =>
        ⟨hCka (h.fig8Auth tL htL).1, fun t ht =>
          ⟨hPrng ((h.fig8Auth tL htL).2 t ht).1, fun j hj => hFsAuth (((h.fig8Auth tL htL).2 t ht).2 j hj)⟩⟩
      fig8Priv := fun i hi =>
        ⟨fun tL htL =>
          ⟨hCka ((h.fig8Priv i hi).1 tL htL).1, hCka ((h.fig8Priv i hi).1 tL htL).2.1,
           hPrng ((h.fig8Priv i hi).1 tL htL).2.2⟩,
         hFsPriv (h.fig8Priv i hi).2.1, hFsPriv (h.fig8Priv i hi).2.2⟩
      hiddenSalt2 := fun t ht =>
        ⟨hCka (h.hiddenSalt2 t ht).1, hPrng (h.hiddenSalt2 t ht).2.1,
         fun j hj => hFsAuth ((h.hiddenSalt2 t ht).2.2 j hj)⟩
      hiddenSalt3 := fun t ht =>
        ⟨hCka (h.hiddenSalt3 t ht).1, hPrng (h.hiddenSalt3 t ht).2.1,
         fun j hj => hFsAuth ((h.hiddenSalt3 t ht).2.2 j hj)⟩
      hiddenSaltU := fun tL htL par hpar =>
        ⟨hCka (h.hiddenSaltU tL htL par hpar).1, fun t ht =>
          ⟨hPrng ((h.hiddenSaltU tL htL par hpar).2 t ht).1,
           fun j hj => hFsAuth (((h.hiddenSaltU tL htL par hpar).2 t ht).2 j hj)⟩⟩
      epoch0 := hRoot h.epoch0
      uniformStart := hRoot h.uniformStart
      spkLeak := hExt h.spkLeak
      spkLeakU := hExt h.spkLeakU
      hop2Prg := fun j hj => hExp (h.hop2Prg j hj)
      hop2Prf := fun j hj => hExt (h.hop2Prf j hj) }

/-- Shared final transfer: given `B_A`, `B_raw`, `hDeqARaw`, `hQueryCapsR`, `hReSampCoup`,
and a flat-execution coupling builder `hJointFlat` (instantiated by `flatModelSession_honest_coupling_pred`
for Model and `flatCliSession_honest_coupling_pred` for CLI), closes the full Session leaf theorem
(bias transfer, `MakesAtMostQueries`, and `SessMixMapsInPreds`). -/
theorem flatPrefixWrap_close_sessMix {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSG : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (k : ℕ) (hk : k < qStart) (hq32 : 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_ki D_sessH cSess S_R W_R_exec T_split c_R1 c_R2 : ℕ)
    (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n)
    (hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (hSR_bank : S_R ≤ bankSz w)
    (R : TwoStageRAMTransducer) (flip : Bool)
    (hKB : _root_.MainSecurity.RAMBound.RAMKindBudget2 R w (sessionIOBound ℓ qep n) 2
      (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) T_split)
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
      (sessionGameAnsBound ℓ qep n) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      S_R (2 * modelStepCostMin S ℓ qep b qStart qs) W_R_exec
      (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) R)
    (hHonestR :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2
        (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
        (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
        (bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)) (sessionIOBound ℓ qep n)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    (hPauseOK : PrefixChainHonestPauseOK (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) R)
    (hQueryCapsR :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let c := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S oa b qStart qs →
        AdvGameBounded (prefixWire S ℓ Pt).game qTot (bhKindCounts b qStart qDR)
          (sessionIOBound ℓ qep n) oa →
        (∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![0, min c_R1 c] j)) ∧
        (∀ p ∈ support
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
          ∀ (fl : Bool) (j : Fin 2),
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 fl qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![qs k, min c_R2 c] j)))
    (B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIO : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hDeqARaw :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      deqOnAnsPred (spec := BhG S ℓ)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        B_A B_raw)
    (hReSampCoup :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let c := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
      let hw0 := pos_of_ramWordWindow hWin
      let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
      let oa_rs := stageOneAsProbComp
        ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
          (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
      ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
        Prod.fst <$> J =ᵈ oa_rs ∧ Prod.snd <$> J =ᵈ oa_raw ∧
        ∀ p ∈ support J, p.1.1 = p.2.1 ∧
          deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
            ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
              (Re.prefixRed k)).eval2 p.1.2 flip qTot false)
            (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip))
    {St : Type} (oa_ram : ProbComp (PrefixCtx × St))
    (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (hMQ_ram : ∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k))
    (hFit_ram : ∀ o ∈ support oa_ram, AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram o))
    (hPure_ram :
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let qInst := Finset.sup (Finset.range qStart) qs
      let nIO := sessionIOBound ℓ qep n
      let R_sess := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) nIO qep (qs k)
      SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n) D_sessH (qs k) cSess)
        (fun y => dynSessionMapsAt ⟨C, K, Dh, encPt, encT, decT, 0⟩ w (qs k) qep y.1.1 y.1.2.1 R_sess)
        A_sm_ram)
    (hJointFlat :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let Rw := wrapHaltCap2 ℓ R
      let ws := prefixWire S ℓ Pt
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
        _root_.MainSecurity.OracleRangeCodec.codec
      let P_bh := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      let HPre : ℕ → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun fuel rem snap_w =>
        RAMStage1LoopHonestRespPred ws R w RAMMacros.none 2 qTot (sessionIOBound ℓ qep n) P_bh
          (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True)
          fuel rem (proj4 snap_w) ∧
        PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n) R fuel (proj4 snap_w)
      let HPaused : (BhGA S ℓ).Domain → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun gq rem snap_w =>
        bhAnsBudgetTight S ℓ gq = 2 ^ 17 ∧
        RAMStage2PausedHonestRespPred ws R w RAMMacros.none 2 qTot rem (sessionIOBound ℓ qep n) P_bh
          (fun _ _ => True) (MPrimSessHonest ℓ)
          (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0) gq (proj4 snap_w)
      let HPost : ℕ → (Fin 2 → ℕ) → RAMSnapshot Rw.r → Prop := fun fuel rem snap_w =>
        RAMStage2PostLoopHonestRespPred ws R w RAMMacros.none 2 (sessionIOBound ℓ qep n) P_bh
          (MPrimSessHonest ℓ) fuel rem (proj4 snap_w)
      FlatModelNoAbortPred MP w (sessionIOBound ℓ qep n) bhQueryKind (bhKindCounts b qStart qDR)
        Rw ws flip qTot qTot (fun _ => sessionGameAnsBound ℓ qep n) (SessHonestAns ℓ)
        (flatWrapInvPre pack) (flatWrapInvPaused pack) (flatWrapInvPost pack) HPre HPaused HPost →
      (∀ y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))),
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
          (fun q' => q'.isRight = true) (qs k)) →
      ∃ J_flat : ProbComp ((PrefixCtx × RAMTransducerMid (BhGA S ℓ) Bool Rw.r) × (PrefixCtx × St)),
        Prod.fst <$> J_flat =ᵈ
          stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot)) ∧
        Prod.snd <$> J_flat =ᵈ oa_ram ∧
        ∀ p ∈ support J_flat, p.1.1 = p.2.1 ∧
          eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) (A_sm_ram p.2)
            (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
              (Rw.eval2Kernel w RAMMacros.none ws p.1.2 flip qTot))) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
      (Re.prefixRed k).eval2 o.2 flip qTot false
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) X
    𝒟[oa_dsl >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_dsl o)].boolBias ≤
      𝒟[oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)].boolBias ∧
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
    SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n) D_sessH (qs k) cSess)
      (fun y => Computational.Proofs.WordRAM.Session.DslMaps.dslMaps (qs k)
        (v1SessionRedsHaltedClamped ℓ C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k)))
      A_sm_ram := by
  intro qDR qInst qTot MP Re oa_dsl A_sm_dsl runTrack
  obtain ⟨kPt, hkPt512, hPtEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt512
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hℓ : ℓ < 10 ^ 6 := hSG.plain_bound
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR
  let c := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let Rw := wrapHaltCap2 ℓ R
  have hqk_le_qTot : qs k ≤ qTot :=
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)) (by dsimp [qTot]; omega)
  have hAdvA : AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_A :=
    advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
    _root_.MainSecurity.OracleRangeCodec.codec
  obtain ⟨hBhCap, hAdvCap, hEqCapRaw, hDeqACap⟩ :=
    mkBCap_spec (Pt := Pt) w S ℓ b qStart qs nIO hBh hFitIO hDeqARaw
  let B_cap := mkBCap b qStart qs nIO B_raw
  have mkCaps : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S oa b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
        ∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qs k, c] j)) := fun oa h1 h2 =>
    let hC := hQueryCapsR oa h1 h2
    ⟨fun j => by fin_cases j; exact hC.1 0; exact isQueryBoundP_mono_pred (hC.1 1) (fun _ h => h) (Nat.min_le_right _ _),
     fun p hp j => by fin_cases j; exact hC.2 p hp flip 0; exact isQueryBoundP_mono_pred (hC.2 p hp flip 1) (fun _ h => h) (Nat.min_le_right _ _)⟩
  have hCapsA' := mkCaps B_A hBh hAdvA
  have hCapsCap' := mkCaps B_cap hBhCap hAdvCap
  obtain ⟨hSessQB, hDeq_cap_k⟩ :=
    flatPrefixWrap_kernel_coupling S ℓ qep w n nIO nAns qTot (qs k) c S_R (2 * c_min) W_R_exec
      counts MP R flip hPtLe hP hSpqr hWin hℓ hq32 hqk_le_qTot rfl pack hHonestR hPauseOK
      hAdvCap hEqCapRaw hCapsCap'
  have hNoAb := flatPrefixWrap_noAbortPred S ℓ qep w n nIO nAns qTot S_R (2 * c_min) W_R_exec T_split
    counts MP R flip hLaw hPtLe hP hSpqr hWin hℓ rfl hSR_bank hKB pack hHonestR hPauseOK
  obtain ⟨J_flat, hJF1, hJF2, hJF_supp⟩ := hJointFlat hNoAb hSessQB
  have hDeq_k_ram :
      (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (Rw.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_raw) () qTot)) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) o.2 flip qTot))) =ᵈ
      (oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)) :=
    deq_bind_of_joint J_flat hJF1 hJF2 _ _ fun p hp => by
      obtain ⟨hCtx, hEqP⟩ := hJF_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, m₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, o₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hp1 : ((idA₁, idB₁, s₁), m₁) ∈ support (stageOneAsProbComp
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_raw) () qTot))) := by
        rw [← OracleComp.support_eq_of_evalDistEq hJF1, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), m₁), ((idA₁, idB₁, s₁), o₂)), hp, rfl⟩
      have hHon1 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) m₁ flip qTot))).IsQueryBoundP
          (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred (hSessQB _ hp1) (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
      have hHon2 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (A_sm_ram ((idA₁, idB₁, s₁), o₂))).IsQueryBoundP (fun q => q matches .inr _) (qs k) := by
        rw [hEqP]; exact hHon1
      exact (gameRTrackHalted_deq_of_bothHonest (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) hq32
        s₁ decT encT _ _ hHon1 hHon2
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred
          hEqP.symm)).map Prod.fst
  have hDeq_raw_cap :=
    prefixStage_runTrack_deq_of_deqOnAnsPred S ℓ MP_args qep w qTot (qs k) c nIO counts R flip
      hPtLe hP hSpqr hq32 hqk_le_qTot hHonestR hAdvA hAdvCap hCapsA' hCapsCap' hDeqACap
  obtain ⟨J_comp, hJ_comp1, hJ_comp2, hJ_comp_supp⟩ := hReSampCoup
  have hMQ_dsl :=
    (sessionTracked_bias_le_redsHalted
      (Pt := Pt) S ℓ P C K qep decT encT hP.toWellFormedPrimitivesδ b qStart qs B_A
      (targetAdvPerInstanceBounded_of_bh hBh)).2.1
  let MidT := ReductionDsl.Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
  let oa_dsl' : ProbComp (PrefixCtx × MidT) :=
    stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
  let oa_rs : ProbComp (PrefixCtx × MidT) := stageOneAsProbComp
    ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
      (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
  have hMQ_rs : ∀ o₂ ∈ support oa_rs,
      MakesAtMostQueries
        ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
          (Re.prefixRed k)).eval2 o₂.2 flip qTot false) (qs k) := by
    intro o₂ ho₂
    have ho_dsl : o₂ ∈ support oa_dsl' := by
      change o₂ ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false))
      rwa [← support_stageOne_reSampR2 w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false]
    exact
      (Computational.Proofs.WordRAM.Form1.Composition.Inst2.isQueryBoundP_eval2_reSampR2_iff
        (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
        (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampR_deq w hw0)
        (fun n u => by dsimp only [CryptoVerification.E2E.Costed.e2eSessionTargetIface]; simp)
        (fun u => by
          change (liftM ((unifSpec + SessG ℓ).query (.inl u)) :
            OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP (· matches Sum.inr _) 0
          rw [isQueryBoundP_query_iff]; intro h; simp at h)
        (Re.prefixRed k) o₂.2 flip qTot false (qs k)).mpr (hMQ_dsl k hk o₂ ho_dsl flip)
  have hDeq_rs_raw :
      (oa_rs >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2
          ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
            (Re.prefixRed k)).eval2 o.2 flip qTot false)) =ᵈ
      (stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) :=
    deq_bind_of_joint J_comp hJ_comp1 hJ_comp2 _ _ fun p hp => by
      obtain ⟨hCtx, hDeqP⟩ := hJ_comp_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hp1 : ((idA₁, idB₁, s₁), st₁) ∈ support oa_rs := by
        change ((idA₁, idB₁, s₁), st₁) ∈ support (stageOneAsProbComp _)
        rw [← OracleComp.support_eq_of_evalDistEq hJ_comp1, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩
      have hMQ1 := hMQ_rs _ hp1
      have hMQ1_lift : IsQueryBoundP
          ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
            (Re.prefixRed k)).eval2 st₁ flip qTot false)
          (fun q => liftPred (fun _ => true) q = true) (qs k) :=
        isQueryBoundP_mono_pred hMQ1 (fun q hq => by cases q <;> simp [liftPred] at hq ⊢) le_rfl
      have hHon2 :
          (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
            (prefixStage2 (S := S) MP_args w qTot c R st₂ flip)).IsQueryBoundP
            (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (sessHonestAns_nonempty ℓ) hDeqP hMQ1_lift)
          (fun q hq => by cases q <;> simp [liftPred] at hq ⊢) le_rfl
      exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) hq32
        s₁ decT encT _ _ hMQ1 hHon2 hDeqP).map Prod.fst
  obtain ⟨J_rs, hJ_rs1, hJ_rs2, hJ_rs_supp⟩ :=
    reSampR2_joint_prefixRed (Pt := Pt) (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (qep := qep) (decT := decT) (encT := encT) w hw0 b qStart qDR qInst k B_A qTot flip
  have hDeq_dsl_rs :
      (oa_dsl' >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_dsl o)) =ᵈ
      (oa_rs >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2
          ((reSampR2 (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionReSampFn (ℓ := ℓ) (Pt := Pt) w hw0)
            (Re.prefixRed k)).eval2 o.2 flip qTot false)) :=
    deq_bind_of_joint J_rs hJ_rs1 hJ_rs2 _ _ fun p hp => by
      obtain ⟨hCtx, hAdv2⟩ := hJ_rs_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hp1 : ((idA₁, idB₁, s₁), st₁) ∈ support oa_dsl' := by
        rw [← OracleComp.support_eq_of_evalDistEq hJ_rs1, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩
      have hp2 : ((idA₁, idB₁, s₁), st₂) ∈ support oa_rs := by
        rw [← OracleComp.support_eq_of_evalDistEq hJ_rs2, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩
      exact (gameRTrackHaltedHonestAns_holds (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) hq32
        s₁ decT encT _ _ (hMQ_dsl k hk _ hp1 flip) (hMQ_rs _ hp2)
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_advEq _ hAdv2)).map Prod.fst
  have hBiasEq :
      𝒟[oa_dsl >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_dsl o)].boolBias =
      𝒟[oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)].boolBias :=
    congrArg (fun d => d.boolBias)
      (hDeq_dsl_rs.trans (hDeq_rs_raw.trans (hDeq_raw_cap.trans (hDeq_cap_k.trans hDeq_k_ram)))).evalDist_eq
  have hnSessIO : sessionWireMin ≤ nIO := le_trans hnMin (n_le_sessionIOBound ℓ qep n)
  obtain ⟨WF, Kc, hSessLink, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps (Pt := Pt) (ℓ := ℓ) (w := w) (n := nIO)
      hSG.plain_bound hLaw ⟨kPt, hkPt512, hPtEq⟩ hWin hnSessIO
  have hCl := sessMPrimLeafPredsEqOn_closedW ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n) D_sessH (qs k) cSess
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hSG.dec_enc a).symm.trans (hab ▸ hSG.dec_enc b))
  have hMapEq :
      (fun o : PrefixCtx × St =>
        ((Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight.dynSessionRAMFamilyTight ℓ Pt w hw0 nIO)
          C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k)).toMaps
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : CryptoVerification.E2E.RAM.SessPrimArgs ℓ Pt) w (qs k) qep) =
      (fun y : PrefixCtx × St =>
        dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : CryptoVerification.E2E.RAM.SessPrimArgs ℓ Pt)
          w (qs k) qep y.1.1 y.1.2.1
          (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 nIO qep (qs k))) := by
    funext y
    exact Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight.dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
      (ℓ := ℓ) (Pt := Pt) hWin.1 nIO C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k)
  exact ⟨hBiasEq.le, hMQ_ram,
    sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs hSessLink C K Dh encPt encT decT hInjEncT
      hSG.plain_bound hq32 hW_sessIO (hSlotWF C qep (qs k)) (hKcSlot C qep (qs k)) hCl oa_ram
      (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
      hMQ_ram hFit_ram (hMapEq.symm ▸ hPure_ram)⟩

end SharedHonestCoupling

/-! ## §4. Deliverable — Unconditional Flat Model → Session Leaf Theorem (`2 ^ 33 = 1 GiB`) -/

section FlatModelInst

set_option maxHeartbeats 800000 in
/-- **Unconditional Flat Model → Session Leaf Theorem (`model_sessLeafMPrimBoundFlat_tight33_closed`):**
for every `(T_A, D_A)`-bounded native word-RAM multi-session model adversary (`2 * 2 ^ (w - 4)`),
closes every Session leaf `k < qStart` at:
* **Advice:** `ramLinkFactor * D_A + 2 ^ 33` (`1 GiB`, exponent **`1`** on `ramLinkFactor = 2 ^ 10`,
  raw `ramLinkFactor * D_A + 7,324,345,026`);
* **Time:** existing unchanged `modelTimeSess S ℓ qep b qStart qs T_A n`;
* **MPrim cap:** existing unchanged `modelSessMPrimCap S ℓ qep b qStart qs`. -/
theorem model_sessLeafMPrimBoundFlat_tight33_closed {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P)
    (hSG : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsDA : Fits w (ramLinkFactor * D_A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hBhRAM : GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A B_A)
    (k : ℕ) (hk : k < qStart) (flip : Bool) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_sess := modelTimeSess S ℓ qep b qStart qs T_A n
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := modelSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
    let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
      (Re.prefixRed k).eval2 o.2 flip qTot false
    ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
      (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
      𝒟[oa_dsl >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_dsl o)].boolBias ≤
        𝒟[oa_ram >>= fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_ram o)].boolBias ∧
      (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
      SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
        (fun y => Computational.Proofs.WordRAM.Session.DslMaps.dslMaps (qs k)
          (v1SessionRedsHaltedClamped ℓ C K y.1.1 y.1.2.1 Dh encPt encT decT 0 qep (qs k)))
        A_sm_ram := by
  intro qDR qInst qTot MP T_sess D_sessH cSess Re oa_dsl A_sm_dsl
  obtain ⟨kPt, hkPt512, hPtEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).le.trans hkPt512
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hℓ : ℓ < 10 ^ 6 := hSG.plain_bound
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let counts := bhKindCounts b qStart qDR
  let c_min := modelStepCostMin S ℓ qep b qStart qs
  let c := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let T_ki := modelTimeKi S ℓ qep b qStart qs T_A n
  let dfltCtx : PrefixCtx :=
    (CryptoVerification.E2E.bhIdKeyOf [], CryptoVerification.E2E.bhIdKeyOf [], 0)
  have hqk_le_qInst : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hqk_le_qDR : qs k ≤ qDR :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hqk_le_qTot : qs k ≤ qTot := by dsimp only [qTot]; omega
  have hnSessMin : sessionWireMin ≤ n := hnMin
  have hnLeAns : n ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound; omega
  have hnAnsLeIO : nAns ≤ nIO := by
    dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnLeIO : n ≤ nIO := le_trans hnLeAns hnAnsLeIO
  have hnIO_ge_28 : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hChMaxLeAns : 18 * ℓ + 2 ^ 26 ≤ nAns := by
    dsimp only [nAns]; unfold sessionGameAnsBound
      CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  -- 1. Extract & register-compress external adversary `p_A`!
  obtain ⟨⟨Sp_A, r_A0, p_A0, dOut, hBitsA0, hRunA0⟩, hAllFitA⟩ := hBhRAM
  obtain ⟨hHaltsA0, hCanonA0, hEqA0⟩ := hRunA0 () (by simp [BitCodec.encode])
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hDA_lt192 : D_A < 2 ^ 192 := by
    unfold Fits ramLinkFactor at hFitsDA; omega
  obtain ⟨_, hBitsA', hHaltsA', hCanonA', hEvalEqA'⟩ :=
    compressAdvProg_spec p_A0 dOut () hDA_lt192 hBitsA0 hHaltsA0 hCanonA0
  let p_A := compressRAMProgram p_A0
  let r_A := compressedRegs p_A0
  have hBitsA_le : ramProgramBits p_A ≤ D_A := by dsimp only [p_A]; omega
  have hLenA_le : 6 * p_A.length ≤ D_A := (ramProgramBits_ge_six_mul_len p_A).trans hBitsA_le
  have hrA_le : r_A ≤ D_A := by
    have h4 := compressedRegs_le_four_mul p_A0
    have h6 := ramProgramBits_ge_six_mul_len p_A0
    dsimp only [r_A]; omega
  have hrA_imm : flatRShift + r_A + 4096 < immCapC := by
    unfold flatRShift immCapC; omega
  have hEqA' : eqOnAnsAt (spec := BhGA S ℓ) (modelGameAnsBudget S ℓ qep)
      (evalOracleRAM (spec := BhGA S ℓ) w RAMMacros.none p_A dOut T_A ()) B_A := by
    unfold eqOnAnsAt; rw [hEvalEqA']; exact hEqA0
  have hFitIO : AllGameQueriesFit nIO B_A :=
    Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.allGameQueriesFit_mono
      hnLeIO B_A hAllFitA
  have hAdvA : AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_A :=
    advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  -- Derive `hAdvKind` for `p_A` from `B_A`'s `bhKindCounts` via `hEqA'`!
  have hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
      RAMKindBudgetAt (BhGA S ℓ) w p_A T_A (modelGameAnsBudget S ℓ qep) bhQueryKind T_A counts c_A0 := by
    refine ramKindBudgetAt_of_evalOracleRAM_qb (dOut := dOut) fun ki => ?_
    have hB_ki : IsQueryBoundP B_A
        (fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
        (counts ki) :=
      isQueryBoundP_mono_pred (hAdvA.2.1 ki) (fun q hq => by
        rcases q with u | gq
        · simp at hq
        · exact hq) le_rfl
    have hRes := isQueryBoundP_restrictAnsAt_of_qb (ansG := modelGameAnsBudget S ℓ qep)
      (P' := fun q => (match q with | .inl _ => false | .inr gq => decide (bhQueryKind gq = ki)) = true)
      (fun q => by rcases q with u | gq <;> rfl) B_A hB_ki
    unfold eqOnAnsAt at hEqA'
    rw [hEqA']
    exact isQueryBoundP_mono_pred hRes (fun q hq => by rcases q with u | gq <;> exact hq) le_rfl
  -- 2. Instantiate compiled `#67 prefixRedG` flat certificate & wrap with `wrapHaltCap2 ℓ R`!
  have hW_comp := modelRAMWidthOK_comp_nIO_of_addrBudget hW
  obtain ⟨R, c_R1, c_R2, W_R_exec, hRDesc, hRLin, hRr252, hcR1, hcR2, _, _,
      ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
        hSR_le, _, _, _, hSplitSlack, _, _, _, hKB, _, ⟨pack⟩⟩,
      hHonestR, hPauseOK, hQueryCapsR, hReSampCoup⟩ :=
    compiledHaltedPrefixFlatForNative_tight28_closed (Pt := Pt) S ℓ
      hLaw ⟨kPt, hkPt512, hPtEq⟩ hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n hWin hnMin hW_comp k hk
  let Rw := wrapHaltCap2 ℓ R
  obtain ⟨hRwr, hRwReloc, hRwLenSum, _, _, _, _, _, _⟩ :=
    wrapHaltCap2_static_bounds ℓ hℓ R hRr252 hRDesc hRLin
  have hDispRw : flatModelDispR Rw ≤ 22 := flatModelDispR_wrapHaltCap2_le R hRwLenSum
  -- 3. Geometry (`sessionChainGeom_of_widthOK`) & `RAMWidthOK` derivations
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO := by
    have hTki := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_A n
    refine ramWidthOK_mono ?_ le_rfl hW
    unfold modelAddrBudget sessionTimeH
    dsimp only [T_ki, qDR, qInst, qTot, nIO] at hTki ⊢
    omega
  have hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) nIO) nIO := by
    have hStep : sessionRAMTimeMax ℓ qep (qs k) nIO ≤
        CryptoVerification.E2E.Abstract.sessionStepTimeMax ℓ qep qInst n := by
      unfold sessionRAMTimeMax CryptoVerification.E2E.Abstract.sessionStepTimeMax
        ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      exact Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.mul_le_mul_left _
            (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.sessionCostSum_mono
              (ℓ := ℓ) (qep := qep) hqk_le_qInst))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by clear * - hqk_le_qInst; omega)))) _
    refine ramWidthOK_mono ?_ le_rfl hW_chain
    unfold sessionTimeH
    dsimp only
    clear * - hStep
    omega
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK hWin hℓ hqk_le_qInst hW_chain
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hPowEq : 2 ^ w = 16 * bankSz w := pow_eq_sixteen_mul_bankSz (le_trans (by decide) hWin.1)
  have hSR_bank : S_R ≤ bankSz w := by
    have h1 := ramWidthOK_lt_two_pow hW_comp
    have h4 : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * 65 < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hWin.1; clear * - this; omega)) h1
    dsimp only [nIO] at h4; clear * - h4 hSR_le hPowEq; omega
  have hSlot768 : wordsFor w 768 ≤ sessionChainSlotWords w ℓ (qs k) nIO :=
    (hBuf 768 (by clear * - hnIO_ge_28; omega)).1
  have hBankQA : 1 + wordsFor w nIO ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w (by omega)) 1)
      (hBuf nIO (by clear * - hnIO_ge_28; omega)).2.2
  have hSlotCh := hBuf (18 * ℓ + 2 ^ 26) (by clear * - hChMaxLeAns hnAnsLeIO hnIO_ge_28; omega)
  have hSlotSess := hBuf (nIO + nAns + 1) (by clear * - hnAnsLeIO hnIO_ge_28; omega)
  have hQTot_lt_w : qTot < 2 ^ w := by
    have h1 := ramWidthOK_lt_two_pow hW_comp
    have hQ : qTot ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      unfold modelRAMTime ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      have hMul : qTot * 1 ≤ (qTot + 1) * (nIO + 1) :=
        Nat.mul_le_mul (Nat.le_succ qTot) (Nat.succ_pos nIO)
      dsimp only [qTot, qDR] at hMul ⊢; clear * - hMul; omega
    have hM : qTot ≤ (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
      le_trans (by clear * - hQ; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    exact lt_of_le_of_lt hM h1
  have hQTot_imm : qTot < immCapC := by
    unfold immCapC; exact lt_of_lt_of_le hQTot_lt_w (le_trans hPow192 (by decide))
  have hQK_lt_w : qs k < 2 ^ w := lt_of_le_of_lt hqk_le_qTot hQTot_lt_w
  have hQK_imm : qs k < immCapC := lt_of_le_of_lt hqk_le_qTot hQTot_imm
  have hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hDA_lt_w : D_A < 2 ^ w := by unfold Fits ramLinkFactor at hFitsDA; clear * - hFitsDA; omega
    exact lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p_A).trans (by clear * - hLenA_le; omega)) hDA_lt_w
  have hPhaseSitesFit : ∀ (r0 : ℕ) (p0 : RAMProgram r0), p0.length ≤ 2510000 →
      (advQuerySitesAux 0 p0).length < 2 ^ w := fun _ p0 hp0 =>
    lt_of_le_of_lt ((advQuerySitesAux_length_le 0 p0).trans hp0) (lt_of_lt_of_le (by decide) hPow64)
  have hMPrimFit := mprimFit_of_wExec_and_widthOK (Pt := Pt) (ℓ := ℓ) (w := w) (nIO := nIO)
    (M := modelAddrBudget S ℓ qep b qStart qs T_A n) (W_exec := W_R_exec) hWin hW
    (by
      have h1 : 12 * W_R_exec ≤ T_ki := by
        dsimp only [T_ki]; unfold modelTimeKi; dsimp only [c_min, qTot, qDR, nIO] at hSplitSlack ⊢; omega
      have h2 := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_A n
      unfold modelAddrBudget; dsimp only [T_ki, qDR, qInst, qTot, nIO] at h1 h2 ⊢; omega)
    (by
      dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound
        CryptoVerification.E2E.Abstract.sessionAnsSlack; omega)
  -- 4. Instantiate `FlatModelSpec` on `(p_A, Rw)`!
  let T_R_tot := T_split + 16 * (counts 0 + counts 1 + 1)
  have hParts := flatPrefixWrap_spec_parts S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec T_split
    counts R flip hWin hℓ hSR_bank hKB pack
  have hSpec : FlatModelSpec G_geom p_A dOut T_A qTot Sp_A nIO nAns (modelGameAnsBudget S ℓ qep)
      bhQueryKind counts Rw hRwr
      (prefixWire S ℓ Pt) dfltCtx flip qTot qTot T_R_tot (2 * c_min) (qs k) W_R_exec
      (18 * ℓ + 2 ^ 26) nIO nAns (fun _ => nAns) (fun _ => True)
      (flatWrapInvPre pack) (flatWrapInvPaused pack) (flatWrapInvDone pack)
      (flatWrapInvPost pack) (flatWrapInvFin pack) :=
    { hWire := flatModelWireOK_prefixWire S ℓ dfltCtx rfl
      hLawG := lawful_bhGA_domain S ℓ
      hGameQPos := bhGA_encode_pos S ℓ
      hLawMPrim := lawful_mPrimG_domain ℓ Pt hLaw
      hLawSess := lawful_sessG_domain ℓ
      hShortNEMPrim := shortAnsNonemptyAt_mprim hPtLe MP hP hSpqr
      hShortNESess := shortAnsNonemptyAt_sessGA ℓ (by
        dsimp only [nAns]; unfold sessionGameAnsBound
          CryptoVerification.E2E.Abstract.sessionAnsSlack; omega)
      hAnsALe := modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n
      hAdvHalts := hHaltsA'
      hAdvCanon := ramPhaseCanonQueriesWhere_mono
        (fun rawLen bs h => ⟨h.1.trans hnLeIO, h.2⟩) hCanonA'
      hAdvKind := hAdvKind
      hSlot768 := hSlot768
      hSlotQA := hSlotSess.1
      hFitQA := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1)
      hBankQA := hBankQA
      hSlotCh := hSlotCh.1
      hFitCh := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotCh.2.1)
      hSlotSess := le_trans (wordsFor_mono w (by omega)) hSlotSess.1
      hFitSess := lt_of_lt_of_le (by omega) (Nat.le_of_lt hSlotSess.2.1)
      hAnsSessLe := fun _ _ _ => le_rfl
      hFitFuel1 := hQTot_lt_w
      hFitFuel2 := hQTot_lt_w
      hFitQGSess := hQK_lt_w
      hFuel1Small := hQTot_imm
      hFuel2Small := hQTot_imm
      hQGSessSmall := hQK_imm
      hASitesFit := hASitesFit
      hInitSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hPreSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hCDSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hResSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hPostSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hFinSitesFit := hPhaseSitesFit _ _ (by dsimp only [Rw]; clear * - hRwLenSum; omega)
      hMPrimFit := hMPrimFit
      hInvW := ⟨fun _ _ _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2,
        fun _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ _ _ h => h.2.2.2.2, fun _ _ _ _ h => h.2.2.2.2⟩
      hInit := hParts.1
      hPre := fun fuel rem tRem qPRem wPRem snap gq hI hRP hL =>
        let ⟨hF, hC⟩ := hParts.2.1 fuel rem tRem qPRem wPRem snap gq hI hRP hL
        ⟨let ⟨c₀, hLoad, hRun⟩ := hF
         ⟨c₀, hLoad, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => by
           refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
           rcases out with _ | ⟨_ | _, tl⟩
           · trivial
           · exact ⟨h.2.2.2.2.1.trans (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep gq),
               h.2.2.2.2.2⟩
           · exact h.2.2.2.2) hRun⟩, hC⟩
      hCD := hParts.2.2.1
      hRes := fun gq rem tRem qPRem wPRem snap hI =>
        let ⟨hF, hC⟩ := hParts.2.2.2.1 gq rem tRem qPRem wPRem snap hI
        ⟨let ⟨c₀, hLoad, hRun⟩ := hF
         ⟨c₀, hLoad, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h =>
           ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp id (fun hr =>
             ⟨hr.1.trans (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep gq), hr.2⟩)⟩) hRun⟩, hC⟩
      hPost := fun fuel rem tRem qPRem wPRem snap gq hI hRP hL =>
        let ⟨hF, hC⟩ := hParts.2.2.2.2.1 fuel rem tRem qPRem wPRem snap gq hI hRP hL
        ⟨let ⟨c₀, hLoad, hRun⟩ := hF
         ⟨c₀, hLoad, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h =>
           ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp id (fun hr =>
             ⟨hr.1.trans (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep gq), hr.2⟩)⟩) hRun⟩, hC⟩
      hDoneToFin := fun _ _ _ _ h => ⟨⟨qTot, h.1⟩, h.2⟩
      hPostToFin := fun fuel _ _ _ _ _ h =>
        ⟨⟨fuel, h.1⟩,
          by have := h.2.1; clear * - this; omega,
          by rcases h.2.2.1 with hU | hK
             · clear * - hU; omega
             · clear * - hK; omega,
          by have := h.2.2.2.1; clear * - this; omega,
          h.2.2.2.2⟩
      hFin := hParts.2.2.2.2.2 }
  -- 5. Code length & time budget verification
  have hCodeLen : flatModelProlLen true p_A Rw + flatModelSubLen p_A Rw < 3 * 2 ^ 193 := by
    unfold flatModelProlLen flatModelSubLen
    have hL : ∀ {r0 : ℕ} (p0 : RAMProgram r0),
        Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.relocCallUnit2ALen p0 ≤
          24 * p0.length + 2 :=
      fun p0 => Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.relocCallUnit2ALen_le_linear p0
    have hA1 := Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel.advUnitLenF_le p_A
    have hP0 := hL Rw.initP; have hP1 := hL Rw.handlePreP; have hP2 := hL Rw.chDoneP
    have hP3 := hL Rw.resumeP; have hP4 := hL Rw.handlePostP; have hP5 := hL Rw.finishP
    have hPow192' : D_A < 2 ^ 192 := hDA_lt192
    dsimp only [Rw] at hP0 hP1 hP2 hP3 hP4 hP5 ⊢
    simp only [↓reduceIte]
    clear * - hA1 hP0 hP1 hP2 hP3 hP4 hP5 hLenA_le hRwLenSum hPow192'
    omega
  have hQP_cPref : 2 * c_min ≤ 2 * CryptoVerification.E2E.Abstract.modelAdvKMPrimCap S ℓ qep b qStart qs :=
    Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
  have hQP_Tki : 2 * c_min ≤ T_ki := by
    dsimp only [T_ki]; unfold modelTimeKi; dsimp only [c_min]; omega
  have hTimeBudget :
      flatModelTotalTime w 58 512 T_A qTot T_R_tot (2 * c_min) (qs k) W_R_exec nIO nAns
          (18 * ℓ + 2 ^ 26) nIO nAns true p_A Rw +
        18 * (2 * c_min) + 16 ≤
      T_ki + qs k * (84 * (nIO + 1) + 1600) + 1000 := by
    have hDispA : advDispFuel (advQuerySitesAux 0 p_A).length ≤ 192 :=
      advDispFuel_le_of_lt_pow (by decide) (lt_of_lt_of_le hASitesFit hPow192)
    have hCntSum : counts 0 + counts 1 ≤ 2 * qTot := by
      dsimp only [counts, qTot]; unfold bhKindCounts; dsimp only; omega
    have hTR_le : T_R_tot ≤ T_split + 32 * qTot + 16 := by
      dsimp only [T_R_tot]; omega
    have hWords512 : wordsFor w 512 ≤ 8 := wordsFor_512_le_8 hWin
    have hDivAns : nAns / w ≤ nIO := le_trans (Nat.div_le_self _ _) hnAnsLeIO
    have hDivCh : (18 * ℓ + 2 ^ 26) / w ≤ nIO :=
      le_trans (Nat.div_le_self _ _) (hChMaxLeAns.trans hnAnsLeIO)
    have hPrimStep : flatModelPrimStepCost 58 Rw ≤ 260 := by
      unfold flatModelPrimStepCost; omega
    have hSessStep : flatModelSessStepCost nIO nAns Rw ≤ 84 * (nIO + 1) + 1600 := by
      unfold flatModelSessStepCost; omega
    have hAdvStep : flatModelAdvQCost w nIO nAns p_A ≤ 95 * nIO + 474 := by
      unfold flatModelAdvQCost; clear * - hDispA hDivAns hnAnsLeIO; omega
    have hGlueSum :
        (11 * wordsFor w 512 + 20 + 16600 + 42 * nIO + 11 * ((18 * ℓ + 2 ^ 26) / w)) +
          64 * qTot + 32 + flatModelAdvQCost w nIO nAns p_A * qTot + 200 + 16 ≤
        linkOverhead qTot nIO := by
      have h1 : flatModelAdvQCost w nIO nAns p_A * qTot ≤ (95 * nIO + 474) * qTot :=
        Nat.mul_le_mul_right qTot hAdvStep
      have h2 : (95 * nIO + 474) * qTot + 64 * qTot = (95 * nIO + 538) * qTot := by ring
      have h3 : (95 * nIO + 538) * qTot ≤ (1024 * (nIO + 1)) * qTot :=
        Nat.mul_le_mul_right qTot (by omega)
      have h4 : 11 * wordsFor w 512 + 20 + 16600 + 42 * nIO + 11 * ((18 * ℓ + 2 ^ 26) / w) +
          32 + 200 + 16 ≤ 1024 * (nIO + 1) := by
        clear * - hWords512 hDivCh hnIO_ge_28; omega
      have h5 : 1024 * (nIO + 1) * qTot + 1024 * (nIO + 1) = linkOverhead qTot nIO := by
        unfold linkOverhead; ring
      clear * - h1 h2 h3 h4 h5; omega
    have hPrimMul : flatModelPrimStepCost 58 Rw * (2 * c_min) + 18 * (2 * c_min) ≤
        600 * (2 * c_min + 2 * c_min) := by
      have h1 := Nat.mul_le_mul_right (2 * c_min) hPrimStep
      omega
    have hSessMul : flatModelSessStepCost nIO nAns Rw * qs k ≤
        qs k * (84 * (nIO + 1) + 1600) := by
      rw [Nat.mul_comm (qs k)]; exact Nat.mul_le_mul_right (qs k) hSessStep
    unfold flatModelTotalTime flatModelStage1Fixed flatModelRemTime
    dsimp only [T_ki]; unfold modelTimeKi
    dsimp only [c_min, qTot, qDR, nIO] at hSplitSlack hGlueSum hPrimMul hSessMul hTR_le ⊢
    simp only [↓reduceIte]
    clear * - hSplitSlack hGlueSum hPrimMul hSessMul hTR_le
    omega
  -- 6. Invoke `flatModelSession_sessMixMapsPurePreds_on_cap` at `2 ^ 33`!
  let R_sess := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 nIO qep (qs k)
  let C_caps := dynSessionFlatRelocCaps_tight33 (Pt := Pt) hℓ ⟨kPt, hkPt512, hPtEq⟩
    C K Dh encPt encT decT hWin hW_sessIO
  have hCMax := dynSessionFlatRelocCaps_tight33_maxPathReloc_le (Pt := Pt) hℓ
    ⟨kPt, hkPt512, hPtEq⟩ C K Dh encPt encT decT hWin hW_sessIO
  have hSpecsAll := sessionRedsPhaseSpecs_to_allCapBudget (Pt := Pt)
    (dynSessionRAMRedsTight_phaseSpecs_closed_ans (nAns_sess := nAns) hWin hLaw ⟨kPt, hkPt512, hPtEq⟩
      (le_trans hnSessMin hnLeIO) hℓ (hq32 k hk) hW_sessIO
      (by dsimp only [nAns]; unfold sessionGameAnsBound; omega) C K Dh encPt encT decT)
  obtain ⟨hMQ_ram, hFit_ram, hPure_raw⟩ :=
    flatModelSession_sessMixMapsPurePreds_on_cap MP hLaw kPt hkPt512 hPtEq hP hSpqr hWin hℓ
      hqk_le_qInst (hq32 k hk) hnSessMin hW_chain G_geom p_A dOut bhQueryKind counts Rw hRwr
      (prefixWire S ℓ Pt) dfltCtx flip hSpec hrA_imm hCodeLen hBitsA_le hRwReloc
      hQP_cPref hQP_Tki hTimeBudget C_caps hSpecsAll
  have hDLe : ramLinkFactor * D_A + 1500000000 + C_caps.maxPathReloc + flatModelSessGlue ≤
      D_sessH := by
    have hG : flatModelSessGlue ≤ 7000000 := by decide
    dsimp only [C_caps, D_sessH]
    clear * - hCMax hG
    omega
  have hcSessEq : 2 * CryptoVerification.E2E.Abstract.modelAdvKMPrimCap S ℓ qep b qStart qs +
      sessionPrimCap ℓ qep qInst = cSess := rfl
  have hPure_ram := sessMixMapsPurePreds_mono_D hDLe (by rwa [hcSessEq] at hPure_raw)
  -- 7. Close via `flatPrefixWrap_close_sessMix` + `flatModelSession_honest_coupling_pred`!
  let B_raw := evalOracleRAM (spec := BhGA S ℓ) w RAMMacros.none p_A dOut T_A ()
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) :=
    _root_.MainSecurity.OracleRangeCodec.codec
  have hDeqARaw : deqOnAnsPred (spec := BhG S ℓ)
      (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      B_A B_raw :=
    Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred
      (eqOnAnsPred_of_eqOnAnsAt
        (fun q a h => by
          have hLe := bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep q
          have hSh := h.1; unfold ShortAnsAt at hSh ⊢; omega) hEqA'.symm)
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
    (Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel.flatModelStage1Raw
      w T_A qTot p_A Rw (prefixWire S ℓ Pt) dfltCtx))
  let A_sm_ram :
      Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel.FlatModelCtx
        (BhGA S ℓ) r_A Rw.r → SessAdv ℓ := fun o =>
    Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem.flatAbortLongQueries
      nIO false
      (simulateQ
        (Computational.Proofs.WordRAM.Link.TransducerCompose.simPrimAdv
          (Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore.hybImpl (w := w) MP)
          (SessGA ℓ))
        (Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A.flatModelStage2Comp
          w T_A qTot Sp_A (2 * c_min) (qs k) nIO (modelGameAnsBudget S ℓ qep) qTot p_A bhQueryKind
          Rw (prefixWire S ℓ Pt)
          flip (flatWrapInvPaused pack) (flatWrapInvDone pack) o))
  exact ⟨_, oa_ram, A_sm_ram,
    flatPrefixWrap_close_sessMix S ℓ hLaw ⟨kPt, hkPt512, hPtEq⟩ P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSG b qStart qs k hk (hq32 k hk) w n T_ki D_sessH cSess S_R W_R_exec T_split c_R1 c_R2
      hWin hnSessMin hW_sessIO hSR_bank R flip hKB pack hHonestR hPauseOK hQueryCapsR
      B_A B_raw hBh hFitIO hDeqARaw (hReSampCoup B_A hBh hFitIO flip)
      oa_ram A_sm_ram hMQ_ram hFit_ram hPure_ram
      (fun hNoAb hSessQB => flatModelSession_honest_coupling_pred MP hPtLe hP hSpqr hSpec
        (SessHonestAns ℓ) (sessHonestAns_imp_short S) hNoAb hSessQB)⟩

end FlatModelInst

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst

