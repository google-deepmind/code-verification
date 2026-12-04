/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import PrefixSessMPrimRAMWithinSlack, SessionPrefixChainInLeafClassesSlack, snapInitP0, stage2PrimQueryGlue, stage2SessExtraGlue appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack -- proof-setup: allow-public-import CompiledHaltedPrefixWordsForNative, PrefixSessMPrimLinkerSlack appear in public assembly theorems
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, ctxExtendedInitP0 appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import SessionRAMLinkWAbs, Classes, WFits appear in public assembly theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.MapsCongr
import Mathlib.Tactic.Linarith

/-!
# Dynamic-Context `TopPrologue`, Polymorphic Stage-2 `AdvSub`, & `#67` Slack Assembly (`HaltedPrefixPrologueSub`, SC5 M2a)

Untrusted, proofs only (`Computational/Proofs/`, zero `Form1/Cli/` imports, `std3` axioms only).
Wraps `BankedPrefixLink`'s bank-`0..3` Stage-1/Stage-2 execution engines (`359d7fd9cd`) into
`BankedChainLinkers`'s `TopPrologue` + `SubSkel` + `AdvSub` interface (polymorphic over
`{slotWords : ℕ} (G_geom : BankGeom w slotWords)` so `BankedSessionChain`'s wider intermediate
slot capacity plugs in directly), proves the deterministic joint `ProbComp` coupling from `oa_ram`
to `Stage1Ctx` and post-closer `SessMPrimOracleAdvRAMWithin` / `SessMPrimPrgAdvRAMWithin` bridges,
and proves `sessLeafMPrimBoundB_of_words_and_sessFamSlack` (instantiating SC6's unconditional
`PrefixSessExec.prefixSessMPrimLinkerSlack_holds` and `TrackHaltedHonestAns.gameRTrackHaltedHonestAns_holds`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum decodeOrDefault eqOnAnsAt evalRAMPhase ramInstrBits ramLinkFactor
  ramProgramBits ramRunPhase ramRunWithin ramStepWithin restrictAnsAt specAnsAt supportAnsAt
  wordsFor)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.ReductionDsl (Mid)
open _root_.SessionPrim (sessPrimImpl)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.E2E (SessAdv configRefuseEarlyBobCorr paramsIdsWithSpqr prefixAdvAvg
  sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG PrefixCtx SessionRAMFamily modelWireMin sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessMPrimOracleAdvRAMWithin
  SessMPrimPrgAdvRAMWithin modelAddrBudget modelAdvKMPrimCap modelSessMPrimCap modelTimeKi
  modelTimeSess mprimAnsBudget sessionAnsSlack sessionDescH sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionStepTimeMax sessionTimeH simMPrimAdv simMPrimCoin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (sim_coin)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt deqOnAnsAt
  deqOnAnsPred modelTimeKi_le_comp_part sessionCostSum_mono)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (MPrimHubEnv
  PrefixSessMPrimRAMWithinSlack RAMPhaseHaltsTimedWords SessionPrefixChainInLeafClassesSlack
  l3PrologueCode l3PrologueCode_instrBits_le l3PrologueCode_length l3PrologueCode_progAllowed
  l3Prologue_exec_coupQB liftStage1AnsComp mprimHubEnv_adv mprimHubEnv_coin ramRunHaltsTimedWords
  sessionStepTimeMax_ge_nIO snapInitP0 snapInitP0_pres stage2PrimQueryGlue stage2SessExtraGlue
  witZeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (sessionTracked_bias_le_redsHalted targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (GameRTrackHaltedHonestAns
  SessLeafMPrimBoundB deq_bind_of_joint reSampR2_joint_prefixRed sessMPrimLeafPredsEqOn_closedW
  sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec (prefixSessMPrimLinkerSlack_holds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative PrefixSessMPrimLinkerSlack)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC primEnv_l2Adv primEnv_l2Coin rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel TopPrologue
  ctxExtendedInitP0 ctxExtendedInitP0_pres eqOnAnsAt_simPrimAdv_of_short isQueryBoundP_mono_pred
  isQueryBoundP_simPrimAdv_inr shortAnsNonemptyAt_of_answersFitAt shortAnsNonemptyAt_sum topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub IsSavedMemBelow)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode RAMDataFits ShortAnsNonemptyAt
  clsPredOne clsPredTwoSum fA ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  ramInstrBits_ge_six regALen regAOut regAPtr regRetIdx regSrcB regTmp1 supportAnsAt_subset_support
  wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff simPrimAdv
  simPrimCoin)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux compileAdvUnit)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ramTime_mono ramWidthOK_mono)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits advCoin)

/-! ## §1. `MPrimGA` Short-Answer Nonemptiness, Site-Count Bounds, & Polymorphic Slot Geometry -/

section GeometryAndShortAns

/-- `ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)` for `closeCoin1` / `closeCoin2`. -/
theorem shortAnsNonemptyAt_mprim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) :=
  shortAnsNonemptyAt_of_answersFitAt
    (primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
      MP.sP.encT MP.sP.decT MP.sP.lam)
    (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr)

/-- Every `MPrimGA ℓ Pt` query has a `ShortAnsAt (mprimAnsBudget ℓ)` witness under `hPt ≤ 512`,
`CryptoWellFormedPrimitivesδ MP.P`, and `SpqrOutBounded MP.P`. -/
theorem mprim_shortAnsNonempty {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } :=
  fun pq =>
    let ⟨a, ha⟩ := shortAnsNonemptyAt_mprim hPt MP hP hSpqr pq
    ⟨⟨a, ha⟩⟩

/-- `ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf)` for `closeAdvSub`. -/
theorem shortAnsNonemptyAt_mprim_leaf {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (hLeaf : ShortAnsNonemptyAt W_leaf bChal) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal) :=
  shortAnsNonemptyAt_sum (shortAnsNonemptyAt_mprim hPt MP hP hSpqr) hLeaf

private theorem advQuerySitesAux_len_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)),
      (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_len_le (pc + 1) rest
      cases instr <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

private theorem list_len_le_instrBits_sum {r_A : ℕ} :
    ∀ xs : List (RAMInstr r_A), xs.length ≤ (xs.map ramInstrBits).sum
  | [] => le_rfl
  | ins :: rest => by
      have h6 := ramInstrBits_ge_six ins
      have ih := list_len_le_instrBits_sum rest
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Any program `p` with `ramProgramBits p ≤ D_B` and `Fits w D_B` has `< 2 ^ w` `.query` sites. -/
theorem advQuerySitesAux_lt_pow_of_bits {r_A w D_B : ℕ} (p : RAMProgram r_A)
    (hBits : ramProgramBits p ≤ D_B) (hFits : Fits w D_B) :
    (advQuerySitesAux 0 p).length < 2 ^ w := by
  have h1 := advQuerySitesAux_len_le 0 p
  have h2 := list_len_le_instrBits_sum p
  unfold ramProgramBits at hBits
  unfold Fits at hFits
  omega

/-- Polymorphic Bank-`14` slot and address bounds derived from
`RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)` for ANY `slotWords`
dominating `wordsFor w (2 * sessionIOBound ℓ qep n + 4096)` (covering both `prefixChainSlotWords`
and `BankedSessionChain.sessionChainSlotWords`). -/
theorem prefixChainSlot_ext {w slotWords ℓ qep qInst T_ki n : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (hSlotLo : wordsFor w (2 * sessionIOBound ℓ qep n + 4096) ≤ slotWords) :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    sessionTimeH ℓ qep qInst T_ki n < bankSz w ∧
    wordsFor w (nIO + nAns + 2) ≤ slotWords ∧
    wordsFor w 768 ≤ slotWords ∧
    wordsFor w 512 ≤ 2 * slotWords ∧
    1 + wordsFor w 512 ≤ 4 * bankSz w ∧
    Fits w (nIO + nAns + 2) := by
  intro nAns nIO
  obtain ⟨hw64, _hw192⟩ := hWin
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
    congr 1; omega
  have hAddrLt : (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le
      (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have hTH_lt_bank : sessionTimeH ℓ qep qInst T_ki n < bankSz w := by
    have h1 : 16 * sessionTimeH ℓ qep qInst T_ki n ≤
        (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) := by
      have : 1 ≤ w + 1 := by omega
      nlinarith
    omega
  have hStepGe := sessionStepTimeMax_ge_nIO ℓ qep qInst n
  have hTH_ge : 24576 * (nIO + 1) ≤ sessionTimeH ℓ qep qInst T_ki n := by
    unfold sessionTimeH
    dsimp only
    have h8 : 24576 * (nIO + 1) ≤ 8 * sessionStepTimeMax ℓ qep qInst n := by
      dsimp only [nIO] at hStepGe ⊢; omega
    exact le_trans h8
      (le_trans (Nat.le_add_left _ T_ki)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hnIO_ge : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hnAns_le : nAns ≤ nIO := by
    dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hSlotG : wordsFor w (nIO + nAns + 2) ≤ slotWords :=
    le_trans (wordsFor_mono w (by omega : nIO + nAns + 2 ≤ 2 * nIO + 4096)) hSlotLo
  have hSlot768 : wordsFor w 768 ≤ slotWords :=
    le_trans (wordsFor_mono w (by omega : 768 ≤ 2 * nIO + 4096)) hSlotLo
  have hSlot512 : wordsFor w 512 ≤ 2 * slotWords := by
    have := wordsFor_mono w (by decide : 512 ≤ 768)
    omega
  have hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w := by
    have := wordsFor_le_self w 512
    omega
  have hFitTot : Fits w (nIO + nAns + 2) := by
    unfold Fits
    omega
  exact ⟨hTH_lt_bank, hSlotG, hSlot768, hSlot512, hBank512, hFitTot⟩

end GeometryAndShortAns

/-! ## §2. `Stage2Ready`, `Stage1Ctx` (Independent of `slotWords`), & Canonical Minimum `stage2MinCost` -/

section Stage1Context

/-- Stage-2 readiness predicate on a Stage-1 snapshot `snap₁` (independent of `slotWords` and
`W_leaf`), bundling `RAMDataFits`, syntactic `q_sm` query cap across all `maxTime₂`, and existence
of a combined cost `B₂ = T₂ + c₂ * stage2PrimQueryGlue + 12 * W₂` witnessing Stage-2 halting,
word-budget, and canonical-query certificates. -/
@[expose] def Stage2Ready {Pt : Type} [BitCodec Pt]
    (ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ)
    (p₂ : RAMProgram r_A) (snap₁ : RAMSnapshot r_A) : Prop :=
  RAMDataFits w snap₁.data ∧
  (∀ maxTime₂ : ℕ,
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ snap₁ [])
      (fun q => q matches .inr (.inr _)) q_sm) ∧
  ∃ B₂ : ℕ, ∃ T₂ ≤ T_exec, ∃ c₂ ≤ c_exec, ∃ W₂ ≤ W_mp,
    T₂ + c₂ * stage2PrimQueryGlue + 12 * W₂ = B₂ ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      snap₁ [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ []

/-- Dynamic Stage-1 context type (`PrefixCtx × Option { snap₁ // Stage2Ready … snap₁ }`),
independent of `slotWords` and `W_leaf`. Every `ShortAnsAt`-reachable Stage-1 exit produces
`some ⟨snap₁, hReady⟩`; the `none` fallback only represents off-budget unrestricted paths where
`(sub o).comp () = pure false` (`0` queries). -/
abbrev Stage1Ctx {Pt : Type} [BitCodec Pt]
    (ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ)
    (p₂ : RAMProgram r_A) : Type :=
  PrefixCtx × Option { snap₁ : RAMSnapshot r_A //
    Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁ }

instance instInhabitedStage1Ctx {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A} :
    Inhabited (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :=
  ⟨(witZeroPrefixCtx, none)⟩

open Classical in
/-- Lift any `(ctx, snap₁)` pair into `Stage1Ctx`, tagging `snap₁` with its `Stage2Ready` proof
whenever `Stage2Ready` holds. -/
noncomputable def liftStage1Pair {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (pair : PrefixCtx × RAMSnapshot r_A) :
    Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ :=
  if h : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ pair.2 then
    (pair.1, some ⟨pair.2, h⟩)
  else
    (pair.1, none)

@[simp] theorem liftStage1Pair_fst {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (pair : PrefixCtx × RAMSnapshot r_A) :
    (liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
      (p₂ := p₂) pair).1 = pair.1 := by
  by_cases h : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ pair.2 <;>
    simp [liftStage1Pair, h]

theorem liftStage1Pair_of_ready {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    {ctx : PrefixCtx} {snap₁ : RAMSnapshot r_A}
    (h : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁) :
    liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
      (p₂ := p₂) (ctx, snap₁) = (ctx, some ⟨snap₁, h⟩) := by
  simp only [liftStage1Pair, h, ↓reduceDIte]

theorem liftStage1Pair_of_not_ready {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    {ctx : PrefixCtx} {snap₁ : RAMSnapshot r_A}
    (h : ¬ Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁) :
    liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
      (p₂ := p₂) (ctx, snap₁) = (ctx, none) := by
  simp only [liftStage1Pair, h, ↓reduceDIte]

/-- Decode Stage-1 raw output `(out₁, snap₁)` into `Stage1Ctx` using default `ctx₀`. -/
noncomputable def toStage1Ctx {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (ctx₀ : PrefixCtx) (res : List Bool × RAMSnapshot r_A) :
    Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ :=
  liftStage1Pair (decodeOrDefault ctx₀ res.1, res.2)

open Classical in
/-- Canonical minimum Stage-2 cost `B₂* = T₂* + c₂* * stage2PrimQueryGlue + 12 * W₂*` for `o : Stage1Ctx`. -/
noncomputable def stage2MinCost {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) : ℕ :=
  match o.2 with
  | none => 0
  | some ⟨_, hReady⟩ => Nat.find hReady.2.2

/-- Total Stage-2 coroutine `timeBudget` at `depth = 0` for `o : Stage1Ctx`. -/
noncomputable def stage2SubTimeBudget {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp : ℕ}
    {p₂ : RAMProgram r_A}
    (n_sess nAns : ℕ)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) : ℕ :=
  stage2MinCost o + q_sm * (stage2PrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11

open Classical in
theorem stage2MinCost_le_of_witness {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    {ctx : PrefixCtx} {snap₁ : RAMSnapshot r_A}
    (hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁)
    {T₂ c₂ W₂ : ℕ}
    (hT₂ : T₂ ≤ T_exec) (hc₂ : c₂ ≤ c_exec) (hW₂ : W₂ ≤ W_mp)
    (hWords₂ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
    (hHalts₂ : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      snap₁ [])
    (hCanon₂ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ []) :
    stage2MinCost (Pt := Pt) (ℓ := ℓ) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂)
      (ctx, some ⟨snap₁, hReady⟩) ≤
      T₂ + c₂ * stage2PrimQueryGlue + 12 * W₂ := by
  dsimp only [stage2MinCost]
  exact Nat.find_min' hReady.2.2 ⟨T₂, hT₂, c₂, hc₂, W₂, hW₂, rfl, hWords₂, hHalts₂, hCanon₂⟩

theorem isQueryBoundP_of_mem_support_bind {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {k : α → OracleComp spec β} {Q : ℕ}
    (hB : IsQueryBoundP (m >>= k) P Q) :
    ∀ a ∈ support m, IsQueryBoundP (k a) P Q := by
  induction m using OracleComp.inductionOn generalizing Q with
  | pure x =>
      intro a ha
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha
      simpa only [pure_bind] using hB
  | query_bind q mx ih =>
      intro a ha
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at hB
      rw [mem_support_bind_iff] at ha
      obtain ⟨r, _, ha'⟩ := ha
      refine isQueryBoundP_mono_nat (ih r (hB.2 r) a ha') ?_
      split_ifs <;> omega

private theorem ramRunHaltsTimedWords_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    (hImp : ∀ out snap t₁ q₁ w₁, post₁ out snap t₁ q₁ w₁ → post₂ out snap t₁ q₁ w₁) :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p maxTime Q Sp ansB memOK post₁ fuel wAcc c →
      ramRunHaltsTimedWords spec w p maxTime Q Sp ansB memOK post₂ fuel wAcc c
  | 0, _, _, hf => False.elim hf
  | _ + 1, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next _ => exact ramRunHaltsTimedWords_mono_post spec hImp h
        | halt out c' =>
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
              hImp out ⟨c'.data, c'.touched⟩ c'.time c'.queries _ h.2.2.2.2⟩⟩

private theorem ramRunHaltsTimedWords_with_support {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      RAMDataFits w c.data →
      ramRunHaltsTimedWords spec w p maxTime Q Sp ansB memOK post fuel wAcc c →
      ramRunHaltsTimedWords spec w p maxTime Q Sp ansB memOK
        (fun out snap t₁ q₁ w₁ =>
          post out snap t₁ q₁ w₁ ∧
          RAMDataFits w snap.data ∧
          ∃ c', some (out, c') ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) ∧
            snap = ⟨c'.data, c'.touched⟩)
        fuel wAcc c
  | 0, _, _, _, hf => False.elim hf
  | _ + 1, _, c, hFits, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        have hInRaw : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) :=
          supportAnsAt_subset_support ansB _ hmem
        cases st with
        | fault => exact h
        | next c' =>
            have hFits' : RAMDataFits w c'.data := (ramDataFits_ramStepWithin hFits hInRaw).1 c' rfl
            refine ramRunHaltsTimedWords_mono_post spec ?_
              (ramRunHaltsTimedWords_with_support spec hFits' h)
            intro out snap t₁ q₁ w₁ ⟨hp, hfS, c'', hMemSub, hSnap⟩
            refine ⟨hp, hfS, c'', ?_, hSnap⟩
            dsimp only [ramRunWithin]
            rw [mem_support_bind_iff]
            exact ⟨.next c', hInRaw, hMemSub⟩
        | halt out c' =>
            obtain ⟨ht', hq', htc', hm', hp⟩ := h
            have hFits' : RAMDataFits w c'.data :=
              (ramDataFits_ramStepWithin hFits hInRaw).2 out c' rfl
            refine ⟨ht', hq', htc', hm', hp, hFits', c', ?_, rfl⟩
            dsimp only [ramRunWithin]
            rw [mem_support_bind_iff]
            exact ⟨.halt out c', hInRaw, by simp⟩⟩

private theorem evalRAMPhase_supportAnsAt_of_bpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r}
    {ansBudget : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsTimedWords W w p T Q Sp ansBudget memOK post snap bs) :
    ∀ res ∈ supportAnsAt (spec := W) ansBudget (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      ∃ t₁ q₁ w₁, post res.1 res.2 t₁ q₁ w₁ := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  have hAux : ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords W w p T Q Sp ansBudget memOK post fuel wAcc c →
      ∀ rOpt ∈ supportAnsAt (spec := W) ansBudget
          (ramRunWithin (spec := W) w RAMMacros.none p T fuel c),
        ∃ out c' w₁, rOpt = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries w₁ := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hF; exact False.elim hF
    | succ fuel ih =>
        intro wAcc c ⟨_, _, _, _, _, hStep⟩ rOpt hr
        dsimp only [supportAnsAt, ramRunWithin] at hr
        rw [simulateQ_bind, mem_support_bind_iff] at hr
        obtain ⟨st, hst, hcont⟩ := hr
        have hst' := hStep st hst
        cases st with
        | fault => exact False.elim hst'
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont
            exact ⟨out, c', _, hcont, hst'.2.2.2.2⟩
        | next c' =>
            exact ih hst' rOpt hcont
  intro res hres
  dsimp only [supportAnsAt, evalRAMPhase, ramRunPhase] at hres
  rw [hLoad, simulateQ_bind, mem_support_bind_iff] at hres
  obtain ⟨rOpt, hrOpt, hcont⟩ := hres
  obtain ⟨out, c', w₁, rfl, hPost⟩ := hAux hRun rOpt hrOpt
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont
  subst hcont
  exact ⟨c'.time, c'.queries, w₁, hPost⟩

abbrev Stage1HaltsHyp {Pt : Type} [BitCodec Pt]
    (ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ) (p₁ p₂ : RAMProgram r_A) : Prop :=
  RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
    (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
    (fun out snap₁ t₁ q₁ w₁ =>
      (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
      ∃ T₂ c₂ W₂ : ℕ,
        t₁ + T₂ ≤ T_exec ∧
        q₁ + c₂ ≤ c_exec ∧
        w₁ + W₂ ≤ W_mp ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
          snap₁ [] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
          (fun rawLen bs =>
            match bs with
            | false :: _ => True
            | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
          p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          snap₁ [])
    (RAMSnapshot.empty r_A) []

abbrev Stage1QBsHyp {Pt : Type} [BitCodec Pt]
    (ℓ r_A w q_sm c_pref : ℕ) (p₁ p₂ : RAMProgram r_A) : Prop :=
  ∀ maxTime₁ maxTime₂ : ℕ,
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) [] >>= fun res =>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
      (fun q => q matches .inr (.inr _)) q_sm ∧
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) [] >>= fun res =>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
      (fun q => q matches .inr (.inl _)) c_pref

/-- Strengthen Stage-1 `RAMPhaseHaltsTimedWords` so every halting exit carries a `Stage2Ready`
certificate AND the combined Stage-1 + `stage2MinCost` step bound. -/
theorem ramPhaseHaltsTimedWords_with_ready {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    {p₁ p₂ : RAMProgram r_A}
    (hHalts₁ : Stage1HaltsHyp (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₁ p₂)
    (hQBs : Stage1QBsHyp (Pt := Pt) ℓ r_A w q_sm c_pref p₁ p₂) :
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ (hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁),
          (t₁ + q₁ * stage2PrimQueryGlue + 12 * w₁) +
            stage2MinCost (witZeroPrefixCtx, some ⟨snap₁, hReady⟩) ≤
            T_exec + c_exec * stage2PrimQueryGlue + 12 * W_mp)
      (RAMSnapshot.empty r_A) [] := by
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hHalts₁
  have hFits₀ : RAMDataFits w c₀.data :=
    ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad₀
  have hRunS := ramRunHaltsTimedWords_with_support (MPrimGA ℓ Pt + SessGA ℓ) hFits₀ hRun₀
  refine ⟨c₀, hLoad₀, ramRunHaltsTimedWords_mono_post (MPrimGA ℓ Pt + SessGA ℓ) ?_ hRunS⟩
  intro out snap₁ t₁ q₁ w₁ ⟨⟨hDecCtx, T₂, c₂, W₂, ht, hq, hw, hW₂, hH₂, hC₂⟩, hFitsS, c', hInRun, hSnapEq⟩
  have hInPhase : (out, snap₁) ∈ support
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) []) := by
    unfold evalRAMPhase ramRunPhase
    rw [hLoad₀, mem_support_bind_iff]
    exact ⟨some (out, c'), hInRun, by subst hSnapEq; simp⟩
  have hQB_all : ∀ maxTime₂ : ℕ,
      IsQueryBoundP
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ snap₁ [])
        (fun q => q matches .inr (.inr _)) q_sm := fun maxTime₂ =>
    isQueryBoundP_of_mem_support_bind (hQBs T_exec maxTime₂).2.1 (out, snap₁) hInPhase
  have hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁ :=
    ⟨hFitsS, hQB_all, T₂ + c₂ * stage2PrimQueryGlue + 12 * W₂,
      T₂, by omega, c₂, by omega, W₂, by omega, rfl, hW₂, hH₂, hC₂⟩
  have hMinLe := stage2MinCost_le_of_witness (ctx := witZeroPrefixCtx) hReady
    (by omega) (by omega) (by omega) hW₂ hH₂ hC₂
  have hMulQ : q₁ * stage2PrimQueryGlue + c₂ * stage2PrimQueryGlue ≤
      c_exec * stage2PrimQueryGlue := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hq
  exact ⟨hDecCtx, hReady, by omega⟩

end Stage1Context

/-! ## §3. Polymorphic `{slotWords}` Stage-2 `SubSkel` & `AdvSub` (`advSubOfPrefixStage2_{adv,coin}`) -/

section Stage2Sub

/-- Base bank-`0..3` + `fA` precondition for `Stage1Ctx` (`snapInitP0` on `some`, `False` on `none`). -/
@[expose] def prefixCtxBaseInitP0 {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
    (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  match o.2 with
  | some s => snapInitP0 w s.1 mem regsA
  | none => False

/-- Context-extended `initP0` storing `768`-bit `BitCodec.encode o.1` at `ctxSlotAddr w slotWords`
on top of `prefixCtxBaseInitP0 o` (polymorphic in `slotWords`). -/
@[expose] def prefixCtxInitP0 {Pt : Type} [BitCodec Pt]
    {ℓ r_A T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A} (w slotWords : ℕ)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
    (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode o'.1)
    prefixCtxBaseInitP0 o mem regsA

/-- `prefixCtxInitP0` preservation matching `Step1Spec.hInitP0Pres` / `Coin1Spec.hInitP0Pres` 1:1. -/
theorem prefixCtxInitP0_pres {Pt : Type} [BitCodec Pt]
    {ℓ r_A w slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
    {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}
    (hInit : prefixCtxInitP0 w slotWords o m₁ r₁)
    (hM : ∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a)
    (hR : ∀ k, r₂ k = r₁ k) :
    prefixCtxInitP0 w slotWords o m₂ r₂ := by
  have hrEq : r₂ = r₁ := funext hR
  subst hrEq
  refine ctxExtendedInitP0_pres (o := o) ?_ ?_ m₁ m₂ r₂ hM hInit
  · intro mA mB regsA hBank4 hBase
    rcases o with ⟨_, _ | _⟩
    · exact hBase
    · exact snapInitP0_pres mA mB regsA hBank4 hBase
  · rw [encode_prefixCtx_length]; exact hSlot768

/-- Stage-2 abstract `OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool` for `o : Stage1Ctx`. -/
@[expose] def stage2Comp {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (p₂ : RAMProgram r_A)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
    (_ : Unit) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
  match o.2 with
  | none => pure false
  | some ⟨snap₁, _⟩ =>
      Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₂ T_exec snap₁ [] >>= fun out => pure (decodeOrDefault false out)

end Stage2Sub

/-! ## §4. Polymorphic `{slotWords}` `TopPrologue` (`l3AdvPrologue`, `l3CoinPrologue`), Joint `oa_ram`
Coupling, Query-Transfer Combinators, & Post-Closer Leaf Wrappers -/

section ProloguesAndBridges

/-- Map an `OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))` with `0` `SessGA` queries into
`OracleComp (unifSpec + spec_out)` via `liftMP`. -/
@[expose] def liftStage1ToOut {Pt : Type} {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    {α : Type} (dflt : α) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α →
    OracleComp (unifSpec + spec_out) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + spec_out) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + spec_out) (.inl u) :
            OracleComp (unifSpec + spec_out) (Fin (u + 1))) >>= rec
      | .inr (.inl pq) => liftMP pq >>= rec
      | .inr (.inr _) => pure dflt)

@[expose] def liftMP_adv {Pt : Type} {ℓ : ℕ} {ιW : Type} (W_leaf : OracleSpec ιW)
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl pq)) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) _)

@[expose] def liftMP_coin {Pt : Type} {ℓ : ℕ}
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr pq) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) _)

private theorem restrictAnsAt_liftStage1ToOut {Pt : Type} [BitCodec Pt]
    {ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq,
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
        Subtype.val <$> HE.simMPrim pq)
    {α β : Type} (dflt₁ : α) (dflt₂ : β) (f : α → β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZeroSm : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (liftStage1ToOut liftMP dflt₂ (f <$> X)) =
      (liftStage1AnsComp (nAns := nAns) HE dflt₁
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) X) >>= fun a => pure (f a)) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftStage1ToOut]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZeroSm
      rcases q with u | (pq | _)
      · change simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            ((OracleSpec.query (spec := unifSpec + spec_out) (.inl u) :
              OracleComp (unifSpec + spec_out) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut liftMP dflt₂ (f <$> mx v)) =
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
              fun v => liftStage1AnsComp (nAns := nAns) HE dflt₁
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (mx v))) >>=
            fun a => pure (f a))
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_assoc]
        exact bind_congr fun v => ih v (by simpa using hZeroSm.2 v)
      · change simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (liftMP pq >>= fun a => liftStage1ToOut liftMP dflt₂ (f <$> mx a)) =
          ((HE.simMPrim pq >>= fun ans =>
              liftStage1AnsComp (nAns := nAns) HE dflt₁
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (mx ans.1))) >>=
            fun a => pure (f a))
        rw [simulateQ_bind, hLiftRes pq, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
        refine bind_congr fun ans => ?_
        simp only [Function.comp, pure_bind]
        exact ih ans.1 (by simpa using hZeroSm.2 ans.1)
      · exfalso
        rcases hZeroSm.1 with hF | hLt
        · simp at hF
        · omega

private theorem prol_cont_time_le {tNext tProl pre t1 q1g w12 s2 T_ex c_exg W12 extra post maxT k16 : ℕ}
    (h1 : tNext ≤ tProl + pre + t1 + q1g + w12 + k16)
    (h2 : (t1 + q1g + w12) + s2 ≤ T_ex + c_exg + W12)
    (h3 : tProl + (pre + (T_ex + c_exg + W12 + k16) + extra) + post ≤ maxT) :
    tNext + (s2 + extra) + post ≤ maxT := by
  omega

/-- Unified polymorphic `TopPrologue` wrapping `BankedPrefixLink.l3PrologueCode` /
`l3Prologue_exec_coupQB` for arbitrary `{slotWords}` and `chainExtraTime`. -/
noncomputable def l3Prologue {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq,
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
        Subtype.val <$> HE.simMPrim pq)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords depth inBitLen callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (hCallerSmall : callerBase ≤ 64)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (chainExtraTime : ℕ)
    (hTExecLtBank : T_exec ≤ bankSz w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : Stage1HaltsHyp (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₁ p₂)
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r_A) [])
    (hQBs : Stage1QBsHyp (Pt := Pt) ℓ r_A w q_sm c_pref p₁ p₂) :
    TopPrologue spec_out ansOut mode clsP In_top
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      inBitLen r_A w slotWords depth (prefixCtxInitP0 w slotWords) saveTopSlot28 where
  comp _ :=
    liftStage1ToOut liftMP (ctx₀, none)
      (toStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec) (W_mp := W_mp)
        (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀ <$>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
          (RAMSnapshot.empty r_A) [])
  numCallers := 1
  callerBase := callerBase
  mkRetTargets basePC :=
    [basePC + (if saveTopSlot28 then 17 else 0) +
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 2]
  hRetLen _ := rfl
  codeLen := (if saveTopSlot28 then 17 else 0) +
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 30
  mkCode basePC nextPC afterDPC faultPC :=
    l3PrologueCode w slotWords inBitLen callerBase HE.hubOff saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC
  hCodeLen := l3PrologueCode_length w slotWords inBitLen callerBase HE.hubOff saveTopSlot28 p₁
  hRetBounds basePC t ht := by
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨by omega, by omega⟩
  hProgAllowed basePC nextPC afterDPC faultPC hNext hAfter hFlt hIn :=
    l3PrologueCode_progAllowed w slotWords inBitLen callerBase HE.hubOff HE.hHubOff
      saveTopSlot28 p₁ basePC nextPC afterDPC faultPC hNext hAfter hFlt hIn
  instrBitsBound := 512 * (p₁.map ramInstrBits).sum + 26000
  hInstrBits :=
    l3PrologueCode_instrBits_le G_geom HE.hHubOff hInBank0
      (by unfold immCapC; omega) saveTopSlot28 p₁
  subTime o := stage2SubTimeBudget n_sess nAns o + chainExtraTime
  subQueries _ := 0
  totalBudget :=
    (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
      (T_exec + c_exec * stage2PrimQueryGlue + 12 * W_mp + 16200) +
      (q_sm * (stage2PrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 + chainExtraTime)
  totalQueries := c_exec
  exec := by
    intro β maxTime abortPC dPC faultPC basePC nextPC preRets postRets p
      hMode H hPreLen _hCallerFit hProg Rel_final postReserve K_next x hInEq
      cap0 cap1 c_prol hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      hTimeProl hContNext
    have hHaltsR := ramPhaseHaltsTimedWords_with_ready hHalts₁ hQBs
    let toCtx := toStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀
    have hCompEq := restrictAnsAt_liftStage1ToOut (nAns := nAns) HE liftMP hLiftRes
      ([], RAMSnapshot.empty r_A) (ctx₀, none)
      toCtx
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) [])
      (hQBs T_exec 0).1
    dsimp only [toCtx] at hCompEq
    rw [hCompEq, bind_assoc]
    simp only [pure_bind]
    let extraTail := q_sm * (stage2PrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 +
      chainExtraTime
    have hTimeProl' : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
        T_exec + c_exec * stage2PrimQueryGlue + 12 * W_mp + 16200) +
        (extraTail + postReserve) ≤ maxTime := by
      simpa only [extraTail, Nat.add_assoc] using hTimeProl
    refine l3Prologue_exec_coupQB HE hMpNE G_geom hd hInSlot hInBank0 hCallerSmall p₁
      (fun _ _ _ _ _ hP => hP.1) hTExecLtBank hSitesLt₁ hWords₁ hHaltsR hCanon₁
      hMode H hPreLen hProg Rel_final (extraTail + postReserve)
      (fun res => K_next (toCtx res))
      x hInEq hInZeroFalse cap0 cap1 c_prol
      hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl' ?_
    intro out₁ snap₁ ctx rem t₁ q₁ w₁ c_next hPostR hDecCtx _hFitsS _ht₁ hq₁ _hw₁
      hGL_next hSnapNext hUnpCtx hMem4_d hFR_d hpcNext hCap0Next hCap1Next hT28Next
      htNext hqNext
    obtain ⟨_, hReady, hMinSum⟩ := hPostR
    have hDecEq : decodeOrDefault ctx₀ out₁ = ctx := by
      simp [decodeOrDefault, hDecCtx]
    have hCtxEq : toCtx (out₁, snap₁) = (ctx, some ⟨snap₁, hReady⟩) := by
      dsimp only [toCtx]
      unfold toStage1Ctx
      rw [hDecEq]
      exact liftStage1Pair_of_ready hReady
    rw [hCtxEq]
    have hInitNext : InitBelow w (prefixCtxInitP0 w slotWords (ctx, some ⟨snap₁, hReady⟩))
        depth c_next :=
      ⟨⟨hSnapNext, by rw [encode_prefixCtx_length]; exact hUnpCtx⟩,
       hMem4_d,
       fun i hi1 hi2 => hFR_d i (Or.inr ⟨hi1, hi2⟩)⟩
    have hTimeNext : c_next.time + (stage2SubTimeBudget n_sess nAns
        (ctx, some ⟨snap₁, hReady⟩) + chainExtraTime) + postReserve ≤ maxTime := by
      have hSubEq : stage2SubTimeBudget n_sess nAns (ctx, some ⟨snap₁, hReady⟩) + chainExtraTime =
          stage2MinCost (witZeroPrefixCtx, some ⟨snap₁, hReady⟩) + extraTail := by
        dsimp only [stage2SubTimeBudget, stage2MinCost, extraTail]
        omega
      rw [hSubEq]
      exact prol_cont_time_le htNext hMinSum
        (by simpa only [extraTail, Nat.add_assoc] using hTimeProl)
    exact hContNext (ctx, some ⟨snap₁, hReady⟩) (cap0 - q₁) cap1 c_next
      hGL_next hInitNext hpcNext hCap0Next hCap1Next rfl
      (by simpa only [topSlot28] using hT28Next)
      hTimeNext
      (by rw [hqNext, Nat.add_zero]; exact hq₁)

/-- Challenger-mode (`CapMode.twoSum`, `In_top = Unit`, `inBitLen = 0`, `saveTopSlot28 = false`)
dynamic Stage-1 `TopPrologue`, polymorphic in `{slotWords}` and `chainExtraTime`. -/
noncomputable def l3AdvPrologue {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A w slotWords depth callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hCallerSmall : callerBase ≤ 64)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (chainExtraTime : ℕ)
    (hTExecLtBank : T_exec ≤ bankSz w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : Stage1HaltsHyp (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₁ p₂)
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r_A) [])
    (hQBs : Stage1QBsHyp (Pt := Pt) ℓ r_A w q_sm c_pref p₁ p₂) :
    TopPrologue (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal)
      .twoSum clsPredTwoSum Unit
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      0 r_A w slotWords depth (prefixCtxInitP0 w slotWords) false :=
  l3Prologue (mprimHubEnv_adv ℓ W_leaf bChal) (liftMP_adv W_leaf)
    (fun pq => by
      dsimp only [liftMP_adv, mprimHubEnv_adv, primEnv_l2Adv]
      rw [simulateQ_spec_query, Functor.map_map]
      rfl)
    hMpNE G_geom hd
    (fun h => Bool.noConfusion h)
    (by
      have := wordsFor_le_self w 0
      have := G_geom.bank_ge_four
      omega)
    (fun _ => rfl)
    hCallerSmall ctx₀ p₁ p₂ chainExtraTime hTExecLtBank hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs

/-- PRG distinguisher-mode (`CapMode.one`, `In_top = BitVec 256 × BitVec 256`, `inBitLen = 512`,
`saveTopSlot28 = true`) dynamic Stage-1 `TopPrologue`, polymorphic in `{slotWords}` and `chainExtraTime`. -/
noncomputable def l3CoinPrologue {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ}
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A w slotWords depth callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hSlot512 : wordsFor w 512 ≤ 2 * slotWords)
    (hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w)
    (hCallerSmall : callerBase ≤ 64)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (chainExtraTime : ℕ)
    (hTExecLtBank : T_exec ≤ bankSz w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : Stage1HaltsHyp (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₁ p₂)
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r_A) [])
    (hQBs : Stage1QBsHyp (Pt := Pt) ℓ r_A w q_sm c_pref p₁ p₂) :
    TopPrologue (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      .one clsPredOne (BitVec 256 × BitVec 256)
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      512 r_A w slotWords depth (prefixCtxInitP0 w slotWords) true :=
  l3Prologue (mprimHubEnv_coin ℓ) liftMP_coin
    (fun pq => by
      dsimp only [liftMP_coin, mprimHubEnv_coin, primEnv_l2Coin]
      rw [simulateQ_spec_query]
      rfl)
    hMpNE G_geom hd (fun _ => hSlot512) hBank512 (fun h => Bool.noConfusion h)
    hCallerSmall ctx₀ p₁ p₂ chainExtraTime hTExecLtBank hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs

/-! ### Syntactic `IsQueryBoundP` Transfer Across `l3AdvPrologue` / `l3CoinPrologue` + Chain Stages -/

theorem stage2Comp_isQueryBoundP_sm {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (p₂ : RAMProgram r_A)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    IsQueryBoundP (stage2Comp p₂ o ()) (fun q => q matches .inr (.inr _)) q_sm := by
  rcases o with ⟨_, _ | ⟨snap₁, hReady⟩⟩
  · simp [stage2Comp]
  · dsimp only [stage2Comp]
    have hEq : (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          p₂ T_exec snap₁ [] >>= fun out => pure (decodeOrDefault false out)) =
        ((fun res => decodeOrDefault false res.1) <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_exec snap₁ []) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    rw [hEq, isQueryBoundP_map_iff]
    exact hReady.2.1 T_exec

/-! ### `simMPrimAdv` / `simMPrimCoin` Alignment & Deterministic Joint Coupling `stage1Ctx_joint_oa_ram` -/

theorem simMPrimAdv_eq_simPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW) :
    simMPrimAdv ℓ Pt MP W =
      simPrimAdv (fun q : (MPrimGA ℓ Pt).Domain =>
        match q with
        | .inl p => primImpl MP.P p
        | .inr p =>
            sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
              MP.sP.lam p) W := by
  funext q
  rcases q with u | ((p | p) | t) <;> rfl

theorem simMPrimCoin_eq_simPrimCoin {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) :
    simMPrimCoin ℓ Pt MP =
      simPrimCoin (fun q : (MPrimGA ℓ Pt).Domain =>
        match q with
        | .inl p => primImpl MP.P p
        | .inr p =>
            sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
              MP.sP.lam p) := by
  funext q
  rcases q with u | (p | p) <;> rfl

private theorem eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam))
    {α : Type} {X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB) X Y) :
    eqOnAnsAt (spec := W) ansB
      (simulateQ (simMPrimAdv ℓ Pt MP W) X) (simulateQ (simMPrimAdv ℓ Pt MP W) Y) := by
  rw [simMPrimAdv_eq_simPrimAdv]
  exact eqOnAnsAt_simPrimAdv_of_short _
    (fun pq a ha => by rcases pq with p | p <;> exact hMp _ a ha) hEq

private theorem support_simulateQ_subset {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {α : Type} (impl : QueryImpl S₁ (OracleComp S₂)) (oa : OracleComp S₁ α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro a ha
      rw [simulateQ_bind, mem_support_bind_iff] at ha
      obtain ⟨r, _, ha'⟩ := ha
      rw [mem_support_bind_iff]
      exact ⟨r, by simp, ih r ha'⟩

private theorem stageOneAsProbComp_eq_of_eqOnAnsAt_zero {ℓ nAns : ℕ} {α : Type} [Inhabited α]
    {X Y : OracleComp (unifSpec + SessGA ℓ) α}
    (hX0 : IsQueryBoundP X (fun q => q.isRight = true) 0)
    (hY0 : IsQueryBoundP Y (fun q => q.isRight = true) 0)
    (hEq : eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) X Y) :
    stageOneAsProbComp X = stageOneAsProbComp Y := by
  let proj : OracleComp (unifSpec + specAnsAt (SessGA ℓ) (fun _ => nAns)) α → ProbComp α :=
    OracleComp.construct (C := fun _ => ProbComp α)
      (fun a => pure a)
      (fun q _ rec =>
        match q with
        | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= rec
        | .inr _ => pure default)
  have hFactor : ∀ Z : OracleComp (unifSpec + SessGA ℓ) α,
      IsQueryBoundP Z (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z = proj (simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns)) Z) := by
    intro Z hZ
    induction Z using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at hZ
        rcases q with u | sq
        · unfold stageOneAsProbComp at ih ⊢
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _) =
            ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _)
          exact bind_congr fun v => ih v (by simpa using hZ.2 v)
        · exfalso
          rcases hZ.1 with hF | hLt
          · exact absurd rfl hF
          · omega
  unfold eqOnAnsAt at hEq
  rw [hFactor X hX0, hFactor Y hY0, hEq]

private theorem simMPrim_liftStage1ToOut_eq_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {ιMid ιOut : Type} {S_mid : OracleSpec ιMid} {S_out : OracleSpec ιOut}
    (sim : QueryImpl (unifSpec + S_mid) (OracleComp S_out))
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + S_mid) ((MPrimGA ℓ Pt).Range pq))
    (emb : ∀ {β}, ProbComp β → OracleComp S_out β)
    (hEmb_pure : ∀ {β} (x : β), emb (pure x) = pure x)
    (hEmb_bind : ∀ {β γ} (u : ProbComp β) (k : β → ProbComp γ), emb (u >>= k) = emb u >>= fun b => emb (k b))
    (hSim_unif : ∀ n, sim (.inl n) = emb (OracleSpec.query (spec := unifSpec) n))
    (hSim_mpL : ∀ p, simulateQ sim (liftMP (.inl p)) = emb (primImpl MP.P p))
    (hSim_mpR : ∀ p, simulateQ sim (liftMP (.inr p)) =
      emb (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p))
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ sim (liftStage1ToOut liftMP dflt X) =
      emb (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) := by
  have hStage1_lift : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + SessGA ℓ) α),
      stageOneAsProbComp ((liftM u : OracleComp (unifSpec + SessGA ℓ) β) >>= k) =
        u >>= fun b => stageOneAsProbComp (k b) := by
    intro β u k
    rw [← liftComp_eq_liftM (mx := u)]
    induction u using OracleComp.inductionOn with
    | pure b => simp [stageOneAsProbComp]
    | query_bind n mu ihu =>
        have hStep : stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
                (unifSpec + SessGA ℓ) >>= k) =
            ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r =>
              stageOneAsProbComp (liftComp (mu r) (unifSpec + SessGA ℓ) >>= k)) := by
          rw [liftComp_bind, bind_assoc]; unfold stageOneAsProbComp
          simp only [simulateQ_bind, liftComp_query]; rfl
        change stageOneAsProbComp
          (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
            (unifSpec + SessGA ℓ) >>= k) = _
        rw [hStep, bind_assoc]
        exact bind_congr fun r => ihu r
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftStage1ToOut, stageOneAsProbComp, hEmb_pure]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      rcases q with u | (pq | _)
      · change simulateQ sim
            ((OracleSpec.query (spec := unifSpec + S_mid) (.inl u) :
                OracleComp (unifSpec + S_mid) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut liftMP dflt (mx v)) = _
        rw [simulateQ_bind, simulateQ_spec_query, hSim_unif]
        unfold stageOneAsProbComp
        simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv]
        rw [hEmb_bind]
        exact bind_congr fun v => ih v (by simpa using hZero.2 v)
      · change simulateQ sim (liftMP pq >>= fun a => liftStage1ToOut liftMP dflt (mx a)) = _
        rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
        rcases pq with p | p
        · rw [hSim_mpL]
          change _ = emb (stageOneAsProbComp ((liftM (primImpl MP.P p) : OracleComp (unifSpec + SessGA ℓ) _) >>= _))
          rw [hStage1_lift, hEmb_bind]
          exact bind_congr fun a => ih a (by simpa using hZero.2 a)
        · rw [hSim_mpR]
          change _ = emb (stageOneAsProbComp
            ((liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) :
              OracleComp (unifSpec + SessGA ℓ) _) >>= _))
          rw [hStage1_lift, hEmb_bind]
          exact bind_congr fun a => ih a (by simpa using hZero.2 a)
      · exfalso
        rcases hZero.1 with hF | hLt
        · simp at hF
        · omega

private theorem simMPrimAdv_liftStage1ToOut_adv_eq_liftM {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
        (liftStage1ToOut (liftMP_adv W_leaf) dflt X) =
      (liftM (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) :
        OracleComp (unifSpec + W_leaf) α) :=
  simMPrim_liftStage1ToOut_eq_gen MP (simMPrimAdv ℓ Pt MP W_leaf) (liftMP_adv W_leaf)
    (fun u => (liftM u : OracleComp (unifSpec + W_leaf) _))
    (fun _ => by simp [← liftComp_eq_liftM])
    (fun _ _ => by simp [← liftComp_eq_liftM, liftComp_bind])
    (fun _ => by dsimp only [simMPrimAdv]; rw [← liftComp_eq_liftM, liftComp_query]; rfl)
    (fun p => by dsimp only [liftMP_adv]; rw [simulateQ_spec_query]; rfl)
    (fun p => by dsimp only [liftMP_adv]; rw [simulateQ_spec_query]; rfl)
    dflt X hZero

private theorem simMPrimCoin_liftStage1ToOut_coin_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZero : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (simMPrimCoin ℓ Pt MP) (liftStage1ToOut liftMP_coin dflt X) =
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) :=
  simMPrim_liftStage1ToOut_eq_gen MP (simMPrimCoin ℓ Pt MP) liftMP_coin
    (fun u => u) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun p => by dsimp only [liftMP_coin]; rw [simulateQ_spec_query]; rfl)
    (fun p => by dsimp only [liftMP_coin]; rw [simulateQ_spec_query]; rfl)
    dflt X hZero

/-- **Master Stage-1 / Stage-2 Bridge (`stage1Ctx_joint_oa_ram`):**
from the `(ctx₀, g₁, g₂)` witness of `PrefixSessMPrimRAMWithinSlack`, defines
`oa_ctx : ProbComp Stage1Ctx` such that:
1. `oa_ctx =ᵈ (fun y => liftStage1Pair (y.1, encSt y.2)) <$> oa_ram` (3-line `EvalDistEq.map`,
   zero `encSt` injectivity needed!);
2. `simulateQ (simMPrimAdv ℓ Pt MP W_leaf) ((l3AdvPrologue …).comp ()) = liftM oa_ctx`;
3. `simulateQ (simMPrimCoin ℓ Pt MP) ((l3CoinPrologue …).comp rc) = oa_ctx`;
4. For every `y ∈ support oa_ram`, `Stage2Ready (encSt y.2)` holds AND
   `eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) (A_sm_ram y) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (stage2Comp p₂ (liftStage1Pair (y.1, encSt y.2)) ()))`! -/
theorem stage1Ctx_joint_oa_ram {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    {St : Type} (encSt : St → RAMSnapshot r_A)
    (oa_ram : ProbComp (PrefixCtx × St))
    (A_sm_ram : PrefixCtx × St → SessAdv ℓ)
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref)
    {g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St)}
    {g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    (hg1_zero : IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0)
    (hg1_eqAt : eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$>
        evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r_A) [])
      (Prod.map id encSt <$> g₁))
    (hg1_deq : stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram)
    (hg2_eqAt : ∀ o ∈ support g₁,
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
          fun out => pure (decodeOrDefault false out))
        (g₂ o))
    (hAsm_eqAt : ∀ o ∈ support oa_ram,
      eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
        (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))) :
    let raw₁ := toStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀ <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) []
    let oa_ctx : ProbComp (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :=
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) raw₁)
    oa_ctx =ᵈ (fun y : PrefixCtx × St =>
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
        (p₂ := p₂) (y.1, encSt y.2)) <$> oa_ram ∧
    (∀ {ιW : Type} (W_leaf : OracleSpec ιW),
      simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
        (liftStage1ToOut (liftMP_adv W_leaf) (ctx₀, none) raw₁) =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) _)) ∧
    simulateQ (simMPrimCoin ℓ Pt MP) (liftStage1ToOut liftMP_coin (ctx₀, none) raw₁) = oa_ctx ∧
    ∀ y ∈ support oa_ram,
      Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ (encSt y.2) ∧
      eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
        (A_sm_ram y)
        (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          (stage2Comp p₂ (liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec)
            (c_exec := c_exec) (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess)
            (nAns := nAns) (p₂ := p₂) (y.1, encSt y.2)) ())) := by
  intro raw₁ oa_ctx
  have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let phase₁ := evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
    (RAMSnapshot.empty r_A) []
  have hRawZero : IsQueryBoundP raw₁ (fun q => q matches .inr (.inr _)) 0 := by
    dsimp only [raw₁]
    rw [isQueryBoundP_map_iff]
    exact (hQBs T_exec 0).1
  have hSimEqAt := eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (SessGA ℓ) (fun _ => nAns) hMp hg1_eqAt
  have hL0 : IsQueryBoundP
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁))
      (fun q => q.isRight = true) 0 := by
    rw [simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_simPrimAdv_inr _ ?_
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_mono_pred (hQBs T_exec 0).1 (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl
  have hR0 : IsQueryBoundP
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.map id encSt <$> g₁))
      (fun q => q.isRight = true) 0 := by
    rw [simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_simPrimAdv_inr _ ?_
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_mono_pred hg1_zero (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl
  have _ : Inhabited (PrefixCtx × RAMSnapshot r_A) := ⟨(witZeroPrefixCtx, RAMSnapshot.empty r_A)⟩
  have hStage1Eq :
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁)) =
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.map id encSt <$> g₁)) :=
    stageOneAsProbComp_eq_of_eqOnAnsAt_zero hL0 hR0 hSimEqAt
  have hOaCtxEq : oa_ctx =
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) <$>
        stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
          ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁)) := by
    dsimp only [oa_ctx, raw₁, toStage1Ctx]
    unfold stageOneAsProbComp
    rw [simulateQ_map, simulateQ_map, simulateQ_map, simulateQ_map, Functor.map_map]
    rfl
  have hRhsMap : stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (Prod.map id encSt <$> g₁)) =
      Prod.map id encSt <$> stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) := by
    unfold stageOneAsProbComp
    rw [simulateQ_map, simulateQ_map]
  have hCtxDeq : oa_ctx =ᵈ (fun y : PrefixCtx × St =>
      liftStage1Pair (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
        (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns)
        (p₂ := p₂) (y.1, encSt y.2)) <$> oa_ram := by
    rw [hOaCtxEq, hStage1Eq, hRhsMap, Functor.map_map]
    exact EvalDistEq.map hg1_deq _
  have hHaltsR := ramPhaseHaltsTimedWords_with_ready hHalts₁ hQBs
  have hSuppAns := evalRAMPhase_supportAnsAt_of_bpl hHaltsR
  refine ⟨hCtxDeq,
    fun W_leaf => simMPrimAdv_liftStage1ToOut_adv_eq_liftM MP W_leaf (ctx₀, none) raw₁ hRawZero,
    simMPrimCoin_liftStage1ToOut_coin_eq MP (ctx₀, none) raw₁ hRawZero,
    fun y hy => ?_⟩
  have hy_sim : y ∈ support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁)) := by
    rwa [OracleComp.support_eq_of_evalDistEq hg1_deq]
  have hy_g1 : y ∈ support g₁ :=
    support_simulateQ_subset _ _ (support_simulateQ_subset _ _ hy_sim)
  -- Show `(y.1, encSt y.2)` is in `support` of `stageOneAsProbComp (simulateQ ... (... <$> phase₁))`
  have hPairInR : (y.1, encSt y.2) ∈ support
      (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (Prod.map id encSt <$> g₁))) := by
    rw [hRhsMap, support_map, Set.mem_image]
    exact ⟨y, hy_sim, rfl⟩
  rw [← hStage1Eq] at hPairInR
  -- Every output of `simulateQ (simMPrimAdv ...) phase₁` comes from `supportAnsAt ansMPS phase₁`!
  have hSubPhase : ∀ {β : Type} (Z : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β),
      IsQueryBoundP Z (fun q => q matches .inr (.inr _)) 0 →
      support (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Z)) ⊆
        supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) Z := by
    intro β Z hZ0 b hb
    have hb1 : b ∈ support (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) Z) :=
      support_simulateQ_subset _ _ hb
    clear hb
    induction Z using OracleComp.inductionOn with
    | pure a =>
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb1
        subst hb1
        simp [supportAnsAt]
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at hZ0
        rcases q with u | (pq | _)
        · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at hb1
          obtain ⟨v, hv, hb'⟩ := hb1
          unfold supportAnsAt
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, mem_support_bind_iff]
          exact ⟨v, hv, ih v (by simpa using hZ0.2 v) hb'⟩
        · simp only [simulateQ_bind, simulateQ_spec_query] at hb1
          rw [mem_support_bind_iff] at hb1
          obtain ⟨a, ha, hb'⟩ := hb1
          have hSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a := by
            rcases pq with p | p
            · dsimp only [simMPrimAdv] at ha
              rw [← liftComp_eq_liftM, support_liftComp] at ha
              exact hMp (.inl p) a ha
            · dsimp only [simMPrimAdv] at ha
              rw [← liftComp_eq_liftM, support_liftComp] at ha
              exact hMp (.inr p) a ha
          unfold supportAnsAt
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
            bind_assoc, Function.comp, pure_bind, mem_support_bind_iff]
          exact ⟨⟨a, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ => nAns) pq a).2 hSh⟩,
            by simp, ih a (by simpa using hZ0.2 a) hb'⟩
        · exfalso
          rcases hZ0.1 with hF | hLt
          · simp at hF
          · omega
  have hMapPh : stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        ((fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$> phase₁)) =
      (fun p : List Bool × RAMSnapshot r_A => (decodeOrDefault ctx₀ p.1, p.2)) <$>
        stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) phase₁) := by
    unfold stageOneAsProbComp
    rw [simulateQ_map, simulateQ_map]
  rw [hMapPh, support_map, Set.mem_image] at hPairInR
  obtain ⟨res, hResIn, hResEq⟩ := hPairInR
  have hResAns := hSubPhase phase₁ (hQBs T_exec 0).1 hResIn
  obtain ⟨_, _, _, _, hReadyRes, _⟩ := hSuppAns res hResAns
  have hSnapEq : res.2 = encSt y.2 := (Prod.mk.inj hResEq).2
  rw [hSnapEq] at hReadyRes
  refine ⟨hReadyRes, ?_⟩
  rw [liftStage1Pair_of_ready hReadyRes]
  dsimp only [stage2Comp]
  exact (hAsm_eqAt y hy).trans
    (eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (SessGA ℓ) (fun _ => nAns) hMp (hg2_eqAt y hy_g1)).symm

/-! ### Post-Closer Leaf Wrappers (`sessMPrimOracleAdv_of_linked` & `sessMPrimPrgAdv_of_linked`) -/

private theorem simulateQ_restrictAnsAt_liftM {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (oa : ProbComp α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (liftM oa : OracleComp (unifSpec + W) α) =
      (liftM oa : OracleComp (unifSpec + specAnsAt W ansB) α) := by
  rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [liftComp_bind, liftComp_query, simulateQ_bind]
      change ((OracleSpec.query (spec := unifSpec + specAnsAt W ansB) (.inl n) :
          OracleComp (unifSpec + specAnsAt W ansB) (Fin (n + 1))) >>= _) = _
      exact bind_congr fun u => ih u

private theorem simulateQ_advCoin_eq_liftM_local {ι : Type} (W : OracleSpec ι) {α : Type}
    (oa : ProbComp α) :
    simulateQ (advCoin W) oa = (liftM oa : OracleComp (unifSpec + W) α) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, advCoin]
      exact bind_congr fun u => ih u

/-- Joint `ProbComp` coupling transfer for `deqOnAnsAt` across `prefixAdvAvg`. -/
theorem deqOnAnsAt_prefixAdvAvg_of_joint {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {α β γ : Type}
    {oa₁ : ProbComp α} {oa₂ : ProbComp β} (J : ProbComp (α × β))
    (hJ₁ : Prod.fst <$> J =ᵈ oa₁) (hJ₂ : Prod.snd <$> J =ᵈ oa₂)
    (D₁ : α → OracleComp (unifSpec + W) γ) (D₂ : β → OracleComp (unifSpec + W) γ)
    (hD : ∀ p ∈ support J, deqOnAnsAt (spec := W) ansB (D₁ p.1) (D₂ p.2)) :
    deqOnAnsAt (spec := W) ansB (prefixAdvAvg oa₁ D₁) (prefixAdvAvg oa₂ D₂) := by
  intro σ impl hc st
  unfold prefixAdvAvg
  let W' := specAnsAt W ansB
  simp only [simulateQ_bind, simulateQ_restrictAnsAt_liftM]
  rw [← simulateQ_advCoin_eq_liftM_local W' oa₁, ← simulateQ_advCoin_eq_liftM_local W' oa₂]
  simp only [StateT.run_bind]
  refine ((EvalDistEq.bind (sim_coin hc oa₁ st) fun _ => EvalDistEq.refl _).trans ?_).trans
    (EvalDistEq.bind (sim_coin hc oa₂ st) fun _ => EvalDistEq.refl _).symm
  simp only [bind_map_left]
  have hL : (oa₁ >>= fun o₁ => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ o₁))).run st) =ᵈ
      (J >>= fun p => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ p.1))).run st) := by
    have h := EvalDistEq.bind hJ₁.symm fun o₁ =>
      EvalDistEq.refl ((simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ o₁))).run st)
    simpa only [bind_map_left, Function.comp_def] using h
  have hR : (J >>= fun p => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ p.2))).run st) =ᵈ
      (oa₂ >>= fun o₂ => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ o₂))).run st) := by
    have h := EvalDistEq.bind hJ₂ fun o₂ =>
      EvalDistEq.refl ((simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ o₂))).run st)
    simpa only [bind_map_left, Function.comp_def] using h
  refine hL.trans (EvalDistEq.trans ?_ hR)
  let : MeasurableSpace (γ × σ) := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support J _ _ fun p hp =>
      (hD p hp σ impl hc st).evalDist_eq)

end ProloguesAndBridges

/-! ## §5. Slack-Aware Master `SessLeafMPrimBoundB` Assembly (`#67 COMP-SESS-1`) -/

section SlackMasterAssembly

private theorem ramRunHaltsTimedWords_of_execSlack {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      PrefixSessExecSlack.ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c →
      ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c
  | 0, _, _, hf => False.elim hf
  | _ + 1, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next _ => exact ramRunHaltsTimedWords_of_execSlack spec h
        | halt _ _ => exact h⟩

/-- Structural equivalence between `PrefixSessExecSlack.PrefixSessMPrimRAMWithinSlack` (SC6) and
`BankedPrefixLink.PrefixSessMPrimRAMWithinSlack` (SC5). -/
theorem prefixSessMPrimRAMWithinSlack_of_execSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w n_sess nAns T_ki D_B q_sm c_pref : ℕ}
    {MP : ModelPrimBundle ℓ Pt} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (h : PrefixSessExecSlack.PrefixSessMPrimRAMWithinSlack ℓ MP w n_sess nAns T_ki D_B q_sm c_pref
      oa_ram A_sm_ram) :
    PrefixSessMPrimRAMWithinSlack ℓ MP w n_sess nAns T_ki D_B q_sm c_pref oa_ram A_sm_ram := by
  obtain ⟨hMQ, hFit, r, T_exec, c_exec, W_mp, p₁, p₂, encSt, Sp,
    hBits, hSlack, hcLe, hW₁, ⟨c₀, hLoad₀, hRun₁⟩, hC₁, hQBs, hWitness⟩ := h
  exact ⟨hMQ, hFit, r, T_exec, c_exec, W_mp, p₁, p₂, encSt, Sp,
    hBits, hSlack, hcLe, hW₁,
    ⟨c₀, hLoad₀, ramRunHaltsTimedWords_of_execSlack (MPrimGA ℓ Pt + SessGA ℓ) hRun₁⟩,
    hC₁, hQBs, hWitness⟩

private theorem sessionWireMin_le_nIO_local {ℓ qep n : ℕ} (hn : modelWireMin ≤ n) :
    sessionWireMin ≤ sessionIOBound ℓ qep n := by
  have _ : sessionWireMin ≤ n := hn
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

private theorem ramWidthOK_sessChain_of_modelAddrBudget_local {S : Setup} {ℓ qep : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {w T_B n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * sessionTimeH ℓ qep (Finset.sup (Finset.range qStart) qs)
        (modelTimeKi S ℓ qep b qStart qs T_B n) n)
      (sessionIOBound ℓ qep n) := by
  have hKi := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_B n
  dsimp only at hKi
  refine ramWidthOK_mono ?_ le_rfl hW
  unfold modelAddrBudget sessionTimeH
  dsimp only
  omega

private theorem ramWidthOK_sess_nIO_of_modelAddrBudget_local {S : Setup} {ℓ qep : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {w T_B n k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  let qInst := Finset.sup (Finset.range qStart) qs
  have hqk : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hStepLe : sessionRAMTimeMax ℓ qep (qs k) (sessionIOBound ℓ qep n) ≤
      sessionStepTimeMax ℓ qep qInst n :=
    ramTime_mono (sessionCostSum_mono hqk) (by omega) le_rfl
  refine ramWidthOK_mono ?_ le_rfl hW
  dsimp only [qInst] at hStepLe
  unfold modelAddrBudget sessionTimeH
  dsimp only
  omega

private theorem fwdU_inr_zero_local {ιW : Type} {W : OracleSpec ιW}
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hp0 : ∀ u, ¬ pOut (.inl u)) (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP pOut 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) :
    OracleComp (unifSpec + W) _).IsQueryBoundP pOut 0
  rw [isQueryBoundP_query_iff]
  exact fun h => absurd h (hp0 u)

/-- **Slack-Aware Master `SessLeafMPrimBoundB` Assembly (`sessLeafMPrimBoundB_of_components_slack`):**
counterpart of `ModelSessLeafLink.sessLeafMPrimBoundB_of_components` accepting
`CompiledHaltedPrefixWordsForNative`, `PrefixSessMPrimLinkerSlack`, and
`SessionPrefixChainInLeafClassesSlack` (`T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki`). -/
theorem sessLeafMPrimBoundB_of_components_slack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hLink3 : PrefixSessMPrimLinkerSlack (Pt := Pt) D_comp S ℓ)
    (hTrackHonest : GameRTrackHaltedHonestAns (Pt := Pt) ℓ)
    (hSessFamSlack :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClassesSlack D_sess ℓ D) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp D_sess S ℓ := by
  intro hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin _nAns _nIO _D_B hnMin hW hFitsDB
    _qDR _qInst _qTot _MP _T_sess _D_sessH _cSess _Re B_A hBh hfitIO hBhRAM k hk flip
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let D_B := ramLinkFactor * D_B_in + D_comp
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
  let T_sess := modelTimeSess S ℓ qep b qStart qs T_B n
  let D_sessH := sessionDescH D_sess D_B
  let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
  let cSess := c_B + modelSessMPrimCap S ℓ qep b qStart qs
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  let hw0 := pos_of_ramWordWindow hWin
  have hnSess : sessionWireMin ≤ n := hnMin
  have hnSessIO : sessionWireMin ≤ nIO := sessionWireMin_le_nIO_local hnMin
  have hqk_le : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) nIO) nIO :=
    ramWidthOK_sess_nIO_of_modelAddrBudget_local hk hW
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO :=
    ramWidthOK_sessChain_of_modelAddrBudget_local hW
  have hcSess_eq : c_pref + sessionPrimCap ℓ qep qInst = cSess := by
    dsimp only [c_pref, cSess, qInst]
    unfold modelSessMPrimCap
    dsimp only
    omega
  obtain ⟨_WF, D_sess_fam, _Kc, _hSessLinkF, hChain⟩ := hSessFamSlack hSG.plain_bound hLaw hPtFixed
  obtain ⟨St, oa_ram, A_sm_ram, hPrefExec, hDeq_rs_ram⟩ :=
    hLink3 hComp hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB B_A hBh hfitIO hBhRAM k hk flip
  have hPrefRAM := prefixSessMPrimRAMWithinSlack_of_execSlack hPrefExec
  have hMQ_dsl :=
    (sessionTracked_bias_le_redsHalted
      (Pt := Pt) S ℓ P C K qep decT encT hP.toWellFormedPrimitivesδ b qStart qs B_A
      (targetAdvPerInstanceBounded_of_bh hBh)).2.1
  let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
    Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
      3 qep (configRefuseEarlyBobCorr decT encT) X
  let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
  let oa_dsl : ProbComp (PrefixCtx × MidT) :=
    stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
  let oa_rs : ProbComp (PrefixCtx × MidT) :=
    stageOneAsProbComp
      ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
        (fun _ => B_A) () qTot false)
  obtain ⟨J_rs, hJ_rs1, hJ_rs2, hJ_rs_supp⟩ :=
    reSampR2_joint_prefixRed (Pt := Pt) (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (qep := qep) (decT := decT) (encT := encT) w hw0 b qStart qDR qInst k B_A qTot flip
  have hMQ_rs : ∀ o₂ ∈ support oa_rs,
      MakesAtMostQueries
        ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o₂.2 flip qTot false)
        (qs k) := by
    intro o₂ ho₂
    have ho_dsl : o₂ ∈ support oa_dsl := by
      change o₂ ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false))
      rwa [← support_stageOne_reSampR2 w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false]
    exact
      (isQueryBoundP_eval2_reSampR2_iff
        (e2eSessionReSampFn ℓ Pt w hw0)
        (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampR_deq w hw0)
        (fun n u => by
          dsimp only [CryptoVerification.E2E.Costed.e2eSessionTargetIface]
          simp)
        (fwdU_inr_zero_local fun _ h => by simp at h)
        (Re.prefixRed k) o₂.2 flip qTot false (qs k)).mpr
        (hMQ_dsl k hk o₂ ho_dsl flip)
  have hDeq_dsl_rs :
      (oa_dsl >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 ((Re.prefixRed k).eval2 o.2 flip qTot false)) =ᵈ
        (oa_rs >>= fun o =>
            runTrack o.1.1 o.1.2.1 o.1.2.2
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                o.2 flip qTot false)) :=
    deq_bind_of_joint J_rs hJ_rs1 hJ_rs2 _ _ fun p hp => by
      obtain ⟨hCtx, hAdv2⟩ := hJ_rs_supp p hp
      rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩
      rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hp1 : ((idA₁, idB₁, s₁), st₁) ∈ support oa_dsl := by
        rw [← support_eq_of_evalDistEq hJ_rs1, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩
      have hp2 : ((idA₁, idB₁, s₁), st₂) ∈ support oa_rs := by
        rw [← support_eq_of_evalDistEq hJ_rs2, support_map, Set.mem_image]
        exact ⟨(((idA₁, idB₁, s₁), st₁), ((idA₁, idB₁, s₁), st₂)), hp, rfl⟩
      exact (hTrackHonest C K idA₁ idB₁ qep (qs k) (hq32 k hk)
        s₁ decT encT _ _ (hMQ_dsl k hk _ hp1 flip) (hMQ_rs _ hp2)
        (deqOnAnsPred.of_advEq _ hAdv2)).map Prod.fst
  have hBiasEq :
      𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias =
        𝒟[oa_ram >>= fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)].boolBias :=
    congrArg (fun d => d.boolBias) (hDeq_dsl_rs.trans hDeq_rs_ram).evalDist_eq
  obtain ⟨hPure_ram, WF', Kc', hSessLink', hSlotWF', hKcSlot'⟩ :=
    hChain hLaw hPtFixed P C K Dh encPt encT decT δ_dh hP hSpqr hSG
      qep (qs k) qInst hqk_le (hq32 k hk) w n T_ki D_B c_pref hWin hnSess hW_chain hFitsDB
      oa_ram A_sm_ram hPrefRAM
  rw [hcSess_eq] at hPure_ram
  have hCl := sessMPrimLeafPredsEqOn_closedW ℓ Pt MP w T_sess D_sessH (qs k) cSess
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hSG.dec_enc a).symm.trans (hab ▸ hSG.dec_enc b))
  have hIn_ram :=
    sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs hSessLink' C K Dh encPt encT decT hInjEncT
      hSG.plain_bound (hq32 k hk) hW_sessIO hSlotWF' hKcSlot' hCl oa_ram
      (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
      hPrefRAM.1 hPrefRAM.2.1 hPure_ram
  exact ⟨St, oa_ram, A_sm_ram, hBiasEq.le, hPrefRAM.1, hIn_ram⟩

/-- **Pre-Specialized `#67 COMP-SESS-1` Closer (`sessLeafMPrimBoundB_of_words_and_sessFamSlack`):**
plugs in SC6's unconditional `PrefixSessExec.prefixSessMPrimLinkerSlack_holds` (`18c6b4d7f9`) and
`TrackHaltedHonestAns.gameRTrackHaltedHonestAns_holds` (`0` hypotheses), leaving ONLY:
1. L3's B2b (`CompiledHaltedPrefixWordsForNative D_comp S ℓ`); and
2. `hSessFamSlack` (`SessionRAMLinkWAbs` + `SessionPrefixChainInLeafClassesSlack D_sess ℓ D`). -/
theorem sessLeafMPrimBoundB_of_words_and_sessFamSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNative (Pt := Pt) D_comp S ℓ)
    (hSessFamSlack :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClassesSlack D_sess ℓ D) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp D_sess S ℓ :=
  sessLeafMPrimBoundB_of_components_slack D_comp D_sess S ℓ
    hComp
    (prefixSessMPrimLinkerSlack_holds (Pt := Pt) D_comp S ℓ)
    (gameRTrackHaltedHonestAns_holds (Pt := Pt) ℓ)
    hSessFamSlack

end SlackMasterAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
