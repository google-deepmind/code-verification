/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, sessMPrimLeafPredsEqOn appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight, step1AdvSubTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import step2AdvSubSharedTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight, relocTransducer2BitsCoinTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain, ctxSlotAddr appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, capInrChal, topSlot28 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, StageInSmall appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AmbEnv, IsSavedMemBelow, PassAInMode, StageInFits, StageInMode, stageInBits, upGQSlot appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, ShortAnsNonemptyAt, clsPredOne, clsPredTwoSum, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, SessAdv2Spec, SessCoin1Spec, SessCoin2Spec, SessCoinTopSem, eqOnHonest appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbPrimWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec appear in public signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import SessHonestAns appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck -- proof-setup: allow-public-import stageCodeSlack appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose

/-!
# Abstract `FlatSessBaseEnv` & Tight-Relocation `8`-Hop Chain Engine (`FlatSessionPrologueChain3`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Unified shared tight-relocation Session chain engine:
* Prefix-query preservation (`PrefOut`, `prefixQB_loop`, `prefixQB_handle`, `prefixQB_stage2`) and
  joint-coupling leaf closers (`flat_mprimOracleLeaf_close`, `flat_mprimCoinLeaf_close`).
* `FlatSessBaseEnv` and branch-unified `FlatSessBranch` / `FlatSessChainNodeGen`.
* `flatChainBase`, `flatChainRefuse`, `flatChainStep1`, `flatChainStep2`,
  `flatChainCloseAdv`, `flatChainCloseCoin1`, `flatChainCloseCoin2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SessAdv prefixAdvAvg prefixPrgAvg)
open CryptoVerification.E2E.Abstract (CkaGA MPrimGA ModelPrimBundle SessGA
  SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin ckaAnsBudget mprimAnsBudget
  sessionCostSum sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH simMPrimAdv
  simMPrimCoin)
open CryptoVerification.E2E.RAM (CkaG PrefixCtx SessG SessPrimArgs advWire advWire2 coinWire
  coinWire2 gameOf runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum eqOnAnsAt evalRAMPhase
  natFieldBits ramProgramBits restrictAnsAt specAnsAt stepFuel unpackWords wordsFor)
open SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  deqOnAnsAt_prefixAdvAvg_of_joint mprim_shortAnsNonempty prefixChainSlot_ext
  shortAnsNonemptyAt_mprim shortAnsNonemptyAt_mprim_leaf simMPrimAdv_eq_simPrimAdv)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (deq_bind_of_joint)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  SubMatchesSkel SubSkel TopPrologue ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop
  ambCoinStage1Loop capInrChal coinPhaseCost coinTopEnv_l3 isQueryBoundP_mono_pred
  isQueryBoundP_restrictAnsAt shortAnsNonemptyAt_sum skelOfAdvSub targetRAMWithin_mono
  topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec SplitQWithin StageInSmall Step1Spec Step2Spec ambEnvLiftSupp_l3Adv
  ambEnvLiftSupp_l3Coin ambEval1 ambEval2Shared ambHandleLoop ambPostCont ambStage1LoopShared
  ambStage2Cont passAInCodeLen shortAnsAt_of_pair_encode_append stageGameQueryGlue stageInCodeLen
  stagePhaseCost stagePrimQueryGlue stageUnitLen stageUnitLen2_le_desc step1AdvSub step1CodeLen
  step1RawBridgeOff step2AdvSubCore step2AdvSubShared step2CodeLen step2RawBridgeOff
  support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode passAInStepBound stageInBits stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum linkRegs packBits_nil wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv liftPrimInrCoin
  simPrimAdv simPrimCoin)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PassAFitsProp
  isQueryBoundP_simPrimAdv_inr refuseBounds_sessionChain sessAdv1Spec_to_step1Spec_ctx
  sessAdv2Spec_to_step2Spec_ctx sessionChainGeom_of_widthOK sessionChainSlotWords
  sessionCostSum_ge_quad_and_lin sessionTimeH_ge_parts shortAnsNonemptyAt_of_falseAnsGame
  stageUnitLen_le_two_bits subMatchesSkel_step1_congr subMatchesSkel_step2Shared_congr)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessAmbAdvSem SessCoin1Spec SessCoin2Spec SessCoinTopSem coin1_sim_eq_runCoin
  coin2_sim_eq_runCoin2 eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP eqOnHonest
  eqOnHonest_of_eqOnAnsAt refuseCorrB0_sim_eqOnHonest refuseCorrB0_step1Spec
  sessAmbAdvSem_l3Adv sessCoin1Spec_to_coin1Spec sessCoin2Spec_to_coin2Spec sessCoinTopSem_l3
  sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimeStd sessRefuseCtCap
  step1_sim_eqOnAnsAt_runAdv step2Shared_sim_eqOnAnsAt_runAdv2 tighten1 tighten2)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybBase HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget shortAnsAt_hybBase_iff
  shortAnsNonemptyAt_hybS0Cap)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (HybCompGuardBudget
  hybAmbLiftWords_adv hybAmbLiftWords_coin hybChainOfId hybChainOfSum hybChainWords_capInrChal
  hybChainWords_zero_coin_of_noChain hybChainWords_zero_of_noChain hybCoin1_chainWords_restrictAnsAt
  hybCoin2_chainWords_restrictAnsAt hybCompGuardBudget_mono
  hybCompGuardBudget_of_chain_pref_chal_adv hybCompGuardBudget_of_chain_pref_coin
  hybGuard_isQueryBoundP_one hybStep1_chainWords_restrictAnsAt
  hybStep2Shared_chainWords_restrictAnsAt hybTargetMap_adv hybTargetMap_coin hybToMPrimAdv
  hybToMPrimCoin isQueryBoundP_capInrChal_hyb restrictImpl_hybToMPrimCoin
  simMPrimAdv_hybToMPrimAdv simMPrimCoin_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose (hybGuardCloseAdvSub)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords ambPrimWords_bind_add
  ambPrimWords_mono chainGuard_fits_and_slack_le guardChainB0 guardQLenMax guardQWordsMax)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget mprim_shortAnsAt_allCap sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget
  simMPrimAdv_eqOnAnsAt_of_allCap simMPrimCoin_eq_of_eqOnAnsAt_allCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardClass0Spec GuardKind
  abortOnceCost guardClass0Spec_l3Adv guardClass0Spec_l3Coin isScannedL3Adv isScannedL3Coin)
open Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck (sessProgBitsCap stageCodeSlack
  stage_codeLen_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advSubWhere_withTightBits
  relocTransducer1BitsTight relocTransducer2BitsTight step1AdvSubTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (step2AdvSubSharedTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  hybGuardCloseCoin1Tight hybGuardCloseCoin2Tight refuseCorrB0Transducer_relocBitsTight_le
  relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)

/-! ## §1. Prefix-Query Preservation & Joint-Coupling Leaf Closers -/

section PrefixQBAndJointClosers

@[expose] def flatHybQWordsMax (ℓ qep qInst n : ℕ) : ℕ := guardQWordsMax ℓ qep qInst n - 1

private theorem flatHybQWordsMax_add_one (ℓ qep qInst n : ℕ) :
    flatHybQWordsMax ℓ qep qInst n + 1 = guardQWordsMax ℓ qep qInst n := by
  unfold flatHybQWordsMax guardQWordsMax
  omega

private theorem flatHybQWordsMax_phase_le {ℓ qep q qInst n c_map qF n_red : ℕ}
    (hqInst : q ≤ qInst) (hc : c_map ≤ sessionCostSum ℓ qep qInst)
    (hqF : qF ≤ q + 2) (hnR : n_red ≤ sessionIOBound ℓ qep n) :
    258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ flatHybQWordsMax ℓ qep qInst n := by
  have hMul := Nat.mul_le_mul (show qF + 1 ≤ qInst + 3 by omega)
    (show n_red + 1 ≤ sessionIOBound ℓ qep n + 1 by omega)
  have hPos := Nat.mul_le_mul (show 3 ≤ qInst + 3 by omega)
    (show 1 ≤ sessionIOBound ℓ qep n + 1 by omega)
  unfold flatHybQWordsMax guardQWordsMax
  generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
  generalize (qF + 1) * (n_red + 1) = P1 at hMul ⊢
  generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = P2 at hMul hPos ⊢
  clear * - hc hMul hPos
  omega

private def flatHybBaseImpl {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybBase (w - 1) ℓ Pt) ProbComp
  | ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | ⟨.inr spq⟩ =>
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq

private theorem flatHybBaseImpl_short {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ∀ bq a, a ∈ support (flatHybBaseImpl (w := w) MP bq) →
      ShortAnsAt (HybBase (w - 1) ℓ Pt) (hybBaseBudget ℓ) bq a := by
  intro ⟨mpq⟩ a ha
  have hMp := mprim_shortAnsAt_allCap hPt MP hP hSpqr mpq a
    (by rcases mpq with _ | _ <;> exact ha)
  exact (shortAnsAt_hybBase_iff mpq a).2
    (le_trans hMp (Nat.add_le_add_left (mprimAllCapBudget_le_mprimAnsBudget ℓ mpq) _))

private theorem flatHybAdv_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    SessAmbAdvSem (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessAmbAdvSem_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal (flatHybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
      MP.sP.encT MP.sP.decT MP.sP.lam)
  unfold hybAmbEnv_adv hybS0CapBudget
  convert h using 1
  funext q
  rcases q with ⟨_ | _⟩ | _ <;> rfl

theorem flatHybCoin_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    SessCoinTopSem (hybCoinTopEnv w ℓ Pt)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessCoinTopSem_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) (flatHybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
      MP.sP.encT MP.sP.decT MP.sP.lam)
  unfold hybCoinTopEnv hybS0CapBudget
  convert h using 1
  funext q
  rcases q with ⟨_ | _⟩ | _ <;> rfl

private theorem isQueryBoundP_qbind_c {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : spec.Domain) (mx : spec.Range q → OracleComp spec α)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx) P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ a, IsQueryBoundP (mx a) P (if P q then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P q mx n

private theorem isQueryBoundP_bind_zero_left_c {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {k : α → OracleComp spec β} {n : ℕ}
    (hm : IsQueryBoundP m P 0) (hk : ∀ a ∈ support m, IsQueryBoundP (k a) P n) :
    IsQueryBoundP (m >>= k) P n := by
  induction m using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hk a (by simp)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hm
      have hNot : ¬ P q := hm.1.resolve_right (by omega)
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hNot, fun r => ?_⟩
      simp only [hNot, ↓reduceIte]
      exact ih r (by simpa [hNot] using hm.2 r) fun a ha =>
        hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

private theorem isQueryBoundP_bind_pure_eq_c {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {n : ℕ} (f : α → β)
    (hm : IsQueryBoundP m P n) : IsQueryBoundP (m >>= fun a => pure (f a)) P n := by
  induction m using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hm
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨hm.1, fun r => ih r (hm.2 r)⟩

@[expose] def flatHybPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG) :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
    match d with | .inl (.inl _) => true | _ => false) q = true

@[expose] def flatHybPrefPredCoin (w ℓ : ℕ) (Pt : Type) :
    (unifSpec + HybS0 w ℓ Pt).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
    match d with | .inl _ => true | _ => false) q = true

instance {w ℓ : ℕ} {Pt : Type} {ιG : Type} {G : OracleSpec.{0, 0} ιG} :
    DecidablePred (flatHybPrefPredSum w ℓ Pt G) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

instance {w ℓ : ℕ} {Pt : Type} :
    DecidablePred (flatHybPrefPredCoin w ℓ Pt) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private theorem isQueryBoundP_liftPrimInrAdv_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} (W : OracleSpec.{0, 0} ιW) [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ)
    {α : Type} (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        (simulateQ (liftPrimInrAdv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W) X))
      (flatHybPrefPredSum w ℓ Pt W) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | (spq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]),
          fun r => by simpa [flatHybPrefPredSum, liftPred] using ih r⟩
      all_goals
        simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]),
          fun a => by simpa [flatHybPrefPredSum, liftPred] using ih a.1⟩

private theorem isQueryBoundP_flatHybLiftCoin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X))
      (flatHybPrefPredCoin w ℓ Pt) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [hybCoinTopEnv, coinTopEnv_l3]
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]),
          fun r => by simpa [hybCoinTopEnv, coinTopEnv_l3, flatHybPrefPredCoin, liftPred] using ih r⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp,
          pure_bind]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]),
          fun a => by simpa [hybCoinTopEnv, coinTopEnv_l3, flatHybPrefPredCoin, liftPred] using ih a.1⟩

private theorem support_restrictAnsAt_liftCoin_hyb_c {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
      ((hybCoinTopEnv w ℓ Pt).liftCoin X))) :
    a ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt)
      (sessPrimAllCapBudget ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure b => simpa [hybCoinTopEnv, coinTopEnv_l3] using ha
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt, mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨r, hr, hmx⟩
        exact ⟨r, hr, ih r hmx⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query,
          liftPrimInrCoin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp,
          pure_bind, mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨sub, _, hmx⟩
        exact ⟨⟨sub.1, (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
          (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) spq sub.1).1 sub.2⟩, by simp, ih sub.1 hmx⟩

section PrefixQBLoops

variable {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}

/-- Shared output-oracle interface unifying `adv` (`HybS0 + G_out`) and `coin` (`HybS0`)
prefix-query preservation across 1-stage and 2-stage loops. -/
private structure PrefOut (w ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιPh ιOut : Type} (spec_ph : OracleSpec.{0, 0} ιPh) (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_ph.Domain] [BitCodec (Σ q : spec_ph.Domain, spec_ph.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansPh : spec_ph.Domain → ℕ) (ansOut : spec_out.Domain → ℕ)
    (P_out : (unifSpec + spec_out).Domain → Prop) [DecidablePred P_out]
    (liftPh : ∀ {α : Type}, OracleComp (unifSpec + spec_ph) α →
      OracleComp (unifSpec + spec_out) α) where
  embH : (HybS0 w ℓ Pt).Domain → spec_out.Domain
  hRange : ∀ hq, spec_out.Range (embH hq) = (HybS0 w ℓ Pt).Range hq
  hShOut : ∀ hq (a : spec_out.Range (embH hq)), ShortAnsAt spec_out ansOut (embH hq) a →
    ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) hq (hRange hq ▸ a)
  hPUnif : ∀ u, ¬ P_out (.inl u)
  hPInl : ∀ hmpq, P_out (.inr (embH (.inl hmpq)))
  hPInr : ∀ spq, ¬ P_out (.inr (embH (.inr spq)))
  hLiftZero : ∀ {α : Type} (X : OracleComp (unifSpec + spec_ph) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftPh X)) P_out 0
  hLiftSupp : ∀ {α : Type} (X : OracleComp (unifSpec + spec_ph) α) {a : α},
    a ∈ support (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftPh X)) →
    a ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh) X)

private def prefOut_adv {ιW ιOut : Type} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW') [BitCodec W.Domain]
      [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (flatHybPrefPredSum w ℓ Pt W) 0)
    (ansG_out : G_out.Domain → ℕ) :
    PrefOut w ℓ Pt (sessPrimSpec ℓ Pt + G_out) (HybS0 w ℓ Pt + G_out)
      (ansBudgetSum (sessPrimAllCapBudget ℓ) ansG_out)
      (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)
      (flatHybPrefPredSum w ℓ Pt G_out) (AE.liftComp G_out) where
  embH := Sum.inl
  hRange := fun _ => rfl
  hShOut := fun hq a h => (shortAnsAt_sum_inl_iff _ _ _ _ hq a).1 h
  hPUnif := fun _ => by simp [flatHybPrefPredSum, liftPred]
  hPInl := fun _ => rfl
  hPInr := fun _ => by simp [flatHybPrefPredSum, liftPred]
  hLiftZero := fun X => hLiftZero G_out ansG_out X
  hLiftSupp := fun X _ ha => hLiftSupp.1 X ha

private def prefOut_coin :
    PrefOut w ℓ Pt (sessPrimSpec ℓ Pt) (HybS0 w ℓ Pt)
      (sessPrimAllCapBudget ℓ) (hybS0CapBudget w ℓ)
      (flatHybPrefPredCoin w ℓ Pt) (hybCoinTopEnv w ℓ Pt).liftCoin where
  embH := id
  hRange := fun _ => rfl
  hShOut := fun _ _ h => h
  hPUnif := fun _ => by simp [flatHybPrefPredCoin, liftPred]
  hPInl := fun _ => rfl
  hPInr := fun _ => by simp [flatHybPrefPredCoin, liftPred]
  hLiftZero := fun X => isQueryBoundP_flatHybLiftCoin_pref_zero X
  hLiftSupp := fun X _ ha => support_restrictAnsAt_liftCoin_hyb_c X ha

private theorem prefixQB_gq_next {q_rem : ℕ} {gq : G_in.Domain}
    {mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hP : IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
        (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx))
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    {ans : G_in.Range gq} (hShAns : ShortAnsAt G_in ansG_in gq ans) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
      (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx ans))
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
    bind_assoc, Function.comp, pure_bind] at hP
  rw [isQueryBoundP_qbind_c] at hP
  simpa only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] using
    hP.2 ⟨ans, (shortAnsAt_sum_inr_iff _ _ (hybS0CapBudget w ℓ) ansG_in gq _).2 hShAns⟩

section WithPrefOut

variable {ιPh ιOut : Type}
  {spec_ph : OracleSpec.{0, 0} ιPh} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_ph.Domain] [BitCodec (Σ q : spec_ph.Domain, spec_ph.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansPh : spec_ph.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {P_out : (unifSpec + spec_out).Domain → Prop} [DecidablePred P_out]
  {liftPh : ∀ {α : Type}, OracleComp (unifSpec + spec_ph) α →
    OracleComp (unifSpec + spec_out) α}

private structure HandleLoopOps
    (O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh)
    {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) where
  loop : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ → RAMSnapshot r →
    OracleComp (unifSpec + spec_out) (Bool × RAMSnapshot r)
  hPure : ∀ b fuel snap, loop (pure b) fuel snap = pure (b, snap)
  hUnif : ∀ u mx fuel snap,
    loop (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inl u)) >>= mx) fuel snap =
      liftM ((unifSpec + spec_out).query (.inl u)) >>= fun r => loop (mx r) fuel snap
  hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx fuel snap,
    loop (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inl hq))) >>= mx) fuel snap =
      liftM ((unifSpec + spec_out).query (.inr (O.embH hq))) >>=
        fun a => loop (mx (O.hRange hq ▸ a)) fuel snap
  hZero : ∀ gq mx snap,
    loop (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) 0 snap =
      pure (cAOut.defaultVal, snap)
  hSucc : ∀ gq mx fuel' snap,
    loop (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx)
        (fuel' + 1) snap =
      liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none handleP (tStep gq) snap
        (game.encQ gq)) >>= fun p => loop (mx (game.decR gq p.1)) fuel' p.2

private def prefixQB_loop_adv_ops {ιW ιO : Type} {G_out : OracleSpec.{0, 0} ιW}
    {spec_o : OracleSpec.{0, 0} ιO}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_o.Domain] [BitCodec (Σ q : spec_o.Domain, spec_o.Range q)]
    {ansO : spec_o.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_o.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_o ansO mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW') [BitCodec W.Domain]
      [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (flatHybPrefPredSum w ℓ Pt W) 0)
    (ansG_out : G_out.Domain → ℕ)
    {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) :
    HandleLoopOps (prefOut_adv hLiftSupp hLiftZero ansG_out) handleP tStep game cAOut where
  loop := ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut
  hPure := fun _ _ _ => rfl
  hUnif := fun _ _ _ _ => rfl
  hHyb := fun hq _ _ _ => by rcases hq with _ | _ <;> rfl
  hZero := fun _ _ _ => rfl
  hSucc := fun _ _ _ _ => rfl

private def prefixQB_loop_coin_ops {r : ℕ} (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : _root_.MainSecurity.GameWireCodec G_in)
    (cAOut : _root_.MainSecurity.WireCodec Bool) :
    HandleLoopOps (prefOut_coin (Pt := Pt) (w := w) (ℓ := ℓ)) handleP tStep game cAOut where
  loop := ambCoinHandleLoop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none handleP tStep game cAOut
  hPure := fun _ _ _ => rfl
  hUnif := fun _ _ _ _ => rfl
  hHyb := fun hq _ _ _ => by rcases hq with _ | _ <;> rfl
  hZero := fun _ _ _ => rfl
  hSucc := fun _ _ _ _ => rfl

private theorem prefixQB_loop
    (O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh)
    {St Out : Type} (P_st : St → Prop)
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + spec_out) Out)
    (hPure : ∀ b st, P_st st →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (F (pure b) st)) P_out 0)
    (hUnif : ∀ u mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inl u)) >>= mx) st =
        liftM ((unifSpec + spec_out).query (.inl u)) >>= fun r => F (mx r) st)
    (hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inl hq))) >>= mx) st =
        liftM ((unifSpec + spec_out).query (.inr (O.embH hq))) >>=
          fun a => F (mx (O.hRange hq ▸ a)) st)
    (hGame : ∀ (gq : G_in.Domain) mx (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn
        (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
          (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx))
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      (∀ a q' st', P_st st' →
        AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a) →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a))
          (flatHybPrefPredSum w ℓ Pt G_in) q' →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (F (mx a) st'))
          P_out q') →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) st))
        P_out q_rem) :
    ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (F oa st)) P_out q_rem := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ st hSt _ _; exact isQueryBoundP_mono_nat (hPure b st hSt) (Nat.zero_le _)
  | query_bind q mx ih =>
      intro q_rem st hSt hSh hP
      rcases q with u | ((hmpq | spq) | gq)
      · rw [hUnif]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        exact ⟨Or.inl (O.hPUnif u), fun r => by
          simp only [O.hPUnif u, ↓reduceIte]
          exact ih r q_rem st hSt (hSh r) (by simpa [flatHybPrefPredSum, liftPred] using hP.2 r)⟩
      · rw [hHyb (.inl hmpq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inr (hP.1.resolve_left (by simp [flatHybPrefPredSum, liftPred])), fun a => ?_⟩
        simp only [O.hPInl hmpq, ↓reduceIte]
        have hS := O.hShOut (.inl hmpq) a.1 a.2
        have hNext := hP.2 ⟨O.hRange (.inl hmpq) ▸ a.1,
          (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) _).2 hS⟩
        simp only [flatHybPrefPredSum, liftPred, ↓reduceIte] at hNext
        exact ih _ (q_rem - 1) st hSt (hSh _ hS) hNext
      · rw [hHyb (.inr spq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inl (O.hPInr spq), fun a => ?_⟩
        simp only [O.hPInr spq, ↓reduceIte]
        have hS := O.hShOut (.inr spq) a.1 a.2
        have hNext := hP.2 ⟨O.hRange (.inr spq) ▸ a.1,
          (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) _).2 hS⟩
        simp only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
        exact ih _ q_rem st hSt (hSh _ hS) hNext
      · exact hGame gq mx q_rem st hSt hSh hP ih

private theorem prefixQB_handle
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {handleP : RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {Out : Type} (HL : HandleLoopOps O handleP tStep game cAOut)
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + spec_out) Out}
    {Inv : ℕ → RAMSnapshot r → Prop}
    (hFinP : ∀ snap b,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (cont (b, snap))) P_out 0)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq))) →
      p.1.length ≤ ansG_in gq ∧
        BitCodec.encode (⟨gq, game.decR gq p.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ p.1 ∧
        Inv fuel' p.2)
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ) (snap : RAMSnapshot r)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hP : IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem) (hInv : Inv fuel snap) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (HL.loop oa fuel snap >>= cont))
      P_out q_rem :=
  prefixQB_loop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) O
    (fun st : ℕ × RAMSnapshot r => Inv st.1 st.2)
    (fun oa' st => HL.loop oa' st.1 st.2 >>= cont)
    (fun b st _ => by rw [HL.hPure, pure_bind]; exact hFinP st.2 b)
    (fun u mx st => by rw [HL.hUnif, bind_assoc])
    (fun hq mx st => by rw [HL.hHyb, bind_assoc])
    (fun gq mx q' ⟨fuel, snap⟩ hSt hSh' hP' ih => by
      cases fuel with
      | zero =>
          rw [HL.hZero, pure_bind]
          exact isQueryBoundP_mono_nat (hFinP snap cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          rw [HL.hSucc, bind_assoc, simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p hp => ?_
          obtain ⟨hLen, hSig, hInv'⟩ := hStep fuel' snap hSt gq hqP hgqFit p (O.hLiftSupp _ hp)
          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
          exact ih _ q' (fuel', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns))
    oa q_rem (fuel, snap) hInv hSh hP

/-- Unified 1-stage prefix-query bound covering both `ambEval1` (`adv`) and `ambCoinEval1` (`coin`). -/
private theorem prefixQB_stage1
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {initP handleP finishP : RAMProgram r} {tInit tFin : ℕ} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {cOut : _root_.MainSecurity.WireCodec Bool} {initSnap : RAMSnapshot r} {initBits : List Bool}
    (HL : HandleLoopOps O handleP tStep game cAOut)
    {Inv : ℕ → RAMSnapshot r → Prop} {qFuel q_sub : ℕ}
    (hInit : ∀ p₀, p₀ ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none initP tInit initSnap initBits)) →
      Inv qFuel p₀.2)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq))) →
      p.1.length ≤ ansG_in gq ∧
        BitCodec.encode (⟨gq, game.decR gq p.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ p.1 ∧
        Inv fuel' p.2)
    {oa : List Bool → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hSh : ∀ b, AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (oa b))
    (hSubPref : ∀ b, IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (oa b))
      (flatHybPrefPredSum w ℓ Pt G_in) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
      (liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none initP tInit initSnap initBits) >>=
        fun p₀ => HL.loop (oa p₀.1) qFuel p₀.2 >>= fun (b, snap) =>
          liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none finishP tFin snap (cAOut.encode b)) >>=
            fun p => pure (cOut.decodeOut p.1))) P_out q_sub := by
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₀ hp₀ => ?_
  exact prefixQB_handle HL
    (fun _ _ => by
      rw [simulateQ_bind]
      exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot r => cOut.decodeOut p.1)
        (O.hLiftZero _))
    hStep (oa p₀.1) q_sub qFuel p₀.2 (hSh p₀.1) (hSubPref p₀.1) (hInit p₀ (O.hLiftSupp _ hp₀))

/-- Unified 2-stage prefix-query bound covering both `ambEval2Shared` (`adv`) and `ambCoinEval2` (`coin`). -/
private theorem prefixQB_stage2
    {O : PrefOut w ℓ Pt spec_ph spec_out ansPh ansOut P_out liftPh}
    {r : ℕ} {initP handlePreP resumeP handlePostP chDoneP finishP : RAMProgram r}
    {tInit tRes tCD tFin : ℕ} {tPre tPost : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {cOut : _root_.MainSecurity.WireCodec Bool} {initSnap : RAMSnapshot r}
    {initBits in2Bits : List Bool}
    (stage1 : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ → RAMSnapshot r →
      OracleComp (unifSpec + spec_out) Bool)
    (HL : HandleLoopOps O handlePostP tPost game cAOut)
    (postFuel : ℕ → ℕ)
    (hS1Pure : ∀ b fuel snap, stage1 (pure b) fuel snap =
      liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none chDoneP tCD snap (cAOut.encode b)) >>=
        fun p => liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none finishP tFin p.2
          (cAOut.encode b ++ in2Bits)) >>= fun (outBits, _) => pure (cOut.decodeOut outBits))
    (hS1Unif : ∀ u mx fuel snap,
      stage1 (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inl u)) >>= mx) fuel snap =
        liftM ((unifSpec + spec_out).query (.inl u)) >>= fun r => stage1 (mx r) fuel snap)
    (hS1Hyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx fuel snap,
      stage1 (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inl hq))) >>= mx) fuel snap =
        liftM ((unifSpec + spec_out).query (.inr (O.embH hq))) >>=
          fun a => stage1 (mx (O.hRange hq ▸ a)) fuel snap)
    (hS1Zero : ∀ gq mx snap,
      stage1 (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) 0 snap =
        stage1 (pure cAOut.defaultVal) 0 snap)
    (hS1Succ : ∀ gq mx fuel' snap,
      stage1 (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx)
          (fuel' + 1) snap =
        liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none handlePreP (tPre gq) snap
          (game.encQ gq)) >>= fun p =>
            match p.1 with
            | true :: _ =>
                liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none resumeP tRes p.2 in2Bits) >>=
                  fun p₂ => HL.loop (mx (game.decR gq p₂.1)) (postFuel fuel') p₂.2 >>=
                    fun (b, s) => liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none finishP
                      tFin s (cAOut.encode b ++ in2Bits)) >>=
                        fun (outBits, _) => pure (cOut.decodeOut outBits)
            | [] => stage1 (mx (game.decR gq [])) fuel' p.2
            | false :: rest => stage1 (mx (game.decR gq rest)) fuel' p.2)
    {InvPre InvPost : ℕ → RAMSnapshot r → Prop} {qFuel₁ q_sub : ℕ}
    (hInit : ∀ p₀, p₀ ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none initP tInit initSnap initBits)) →
      InvPre qFuel₁ p₀.2)
    (hPre : ∀ fuel' snap, InvPre (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none handlePreP (tPre gq) snap (game.encQ gq))) →
      match p.1 with
      | true :: _ =>
          ∀ p₂, p₂ ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
            (evalRAMPhase (spec := spec_ph) w RAMMacros.none resumeP tRes p.2 in2Bits)) →
          p₂.1.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq p₂.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ p₂.1 ∧
            InvPost (postFuel fuel') p₂.2
      | [] =>
          ([] : List Bool).length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq []⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ [] ∧
            InvPre fuel' p.2
      | false :: rest =>
          rest.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq rest⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ rest ∧
            InvPre fuel' p.2)
    (hPost : ∀ fuel' snap, InvPost (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := spec_ph) ansPh)
        (evalRAMPhase (spec := spec_ph) w RAMMacros.none handlePostP (tPost gq) snap (game.encQ gq))) →
      p.1.length ≤ ansG_in gq ∧
        BitCodec.encode (⟨gq, game.decR gq p.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ p.1 ∧
        InvPost fuel' p.2)
    {oa : List Bool → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hSh : ∀ b, AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (oa b))
    (hSubPref : ∀ b, IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (oa b))
      (flatHybPrefPredSum w ℓ Pt G_in) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
      (liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none initP tInit initSnap initBits) >>=
        fun p₀ => stage1 (oa p₀.1) qFuel₁ p₀.2)) P_out q_sub := by
  have hFinP : ∀ (snap : RAMSnapshot r) (b : Bool),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (liftPh (evalRAMPhase (spec := spec_ph) w RAMMacros.none finishP tFin snap
          (cAOut.encode b ++ in2Bits)) >>= fun (outBits, _) => pure (cOut.decodeOut outBits))) P_out 0 := fun _ _ => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot r => cOut.decodeOut p.1)
      (O.hLiftZero _)
  have hPure0 : ∀ (b : Bool) (fuel : ℕ) (snap : RAMSnapshot r),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (stage1 (pure b) fuel snap))
        P_out 0 := fun b _ snap => by
    rw [hS1Pure, simulateQ_bind]
    exact isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p _ => hFinP p.2 b
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₀ hp₀ => ?_
  exact prefixQB_loop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) O
    (fun st : ℕ × RAMSnapshot r => InvPre st.1 st.2)
    (fun oa' st => stage1 oa' st.1 st.2)
    (fun b st _ => hPure0 b st.1 st.2) (fun u mx st => hS1Unif u mx st.1 st.2)
    (fun hq mx st => hS1Hyb hq mx st.1 st.2)
    (fun gq mx q' ⟨fuel, snap⟩ hSt hSh' hP' ih => by
      cases fuel with
      | zero => rw [hS1Zero]; exact isQueryBoundP_mono_nat (hPure0 _ 0 snap) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          rw [hS1Succ, simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p hp => ?_
          have hPPost := hPre fuel' snap hSt gq hqP hgqFit p (O.hLiftSupp _ hp)
          rcases hOut : p.1 with _ | ⟨_ | _, rest⟩
          · simp only [hOut] at hPPost ⊢
            have hShAns := shortAnsAt_of_pair_encode_append hPPost.1 hPPost.2.1
            exact ih _ q' (fuel', p.2) hPPost.2.2 (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
          · simp only [hOut] at hPPost ⊢
            have hShAns := shortAnsAt_of_pair_encode_append hPPost.1 hPPost.2.1
            exact ih _ q' (fuel', p.2) hPPost.2.2 (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
          · simp only [hOut] at hPPost ⊢
            rw [simulateQ_bind]
            refine isQueryBoundP_bind_zero_left_c (O.hLiftZero _) fun p₂ hp₂ => ?_
            obtain ⟨hLen2, hSig2, hInvPost⟩ := hPPost p₂ (O.hLiftSupp _ hp₂)
            have hShAns := shortAnsAt_of_pair_encode_append hLen2 hSig2
            exact prefixQB_handle HL (fun s b => hFinP s b) hPost (mx _) q' (postFuel fuel') p₂.2
              (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns) hInvPost)
    (oa p₀.1) q_sub (qFuel₁, p₀.2) (hInit p₀ (O.hLiftSupp _ hp₀)) (hSh p₀.1) (hSubPref p₀.1)

end WithPrefOut

end PrefixQBLoops

private theorem isQueryBoundP_cls0_of_pref_and_chain_gen {ι₀ ι : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {spec : OracleSpec.{0, 0} ι}
    [BitCodec S₀.Domain] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans : spec.Domain → ℕ} {w qWordsMax : ℕ}
    (s0Of : spec.Domain → Option S₀.Domain) (cls0 : spec.Domain → Bool)
    (P_pref : (unifSpec + specAnsAt spec ans).Domain → Prop) [DecidablePred P_pref]
    (hSplit : ∀ q : (unifSpec + specAnsAt spec ans).Domain,
      (liftPred cls0 q = true →
        P_pref q ∨ (match q with | .inl _ => false | .inr s => (s0Of s).isSome) = true) ∧
      (P_pref q → (match q with | .inl _ => false | .inr s => (s0Of s).isSome) = false))
    {α : Type} {qPref qChain wEx : ℕ} {t : OracleComp (unifSpec + specAnsAt spec ans) α}
    (hPref : IsQueryBoundP t P_pref qPref)
    (hChain : AmbPrimWords s0Of ans w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred cls0 q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      have ⟨hOr, hDisj⟩ := hSplit q
      by_cases hC0 : liftPred cls0 q = true
      · rcases hOr hC0 with hP | hCh
        · have hPos : 0 < qPref := hPref.1.resolve_left (not_not.2 hP)
          have hChF := hDisj hP
          refine ⟨Or.inr (by omega), fun a => ?_⟩
          simp only [hC0, ↓reduceIte, show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
          have hP' := hPref.2 a
          simp only [hP, ↓reduceIte] at hP'
          rcases q with u | s
          · exact ih a hP' (hChain a)
          · cases hs : s0Of s with
            | none => simp only [hs] at hChain; exact ih a hP' (hChain a)
            | some _ => simp [hs] at hChF
        · rcases q with u | s
          · simp at hCh
          · cases hs : s0Of s with
            | none => simp [hs] at hCh
            | some _ =>
                simp only [hs] at hChain
                obtain ⟨hq0, _, _, hCont⟩ := hChain
                have hNP : ¬ P_pref (.inr s) := fun hp => by have := hDisj hp; simp [hs] at this
                refine ⟨Or.inr (by omega), fun a => ?_⟩
                simp only [hC0, ↓reduceIte, show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
                exact ih a (by simpa [hNP] using hPref.2 a) (hCont a)
      · refine ⟨Or.inl hC0, fun a => ?_⟩
        rw [ite_eq_right (fun h => absurd h hC0)]
        have hP' : IsQueryBoundP (mx a) P_pref qPref := by
          have h := hPref.2 a
          split_ifs at h with hp
          · exact isQueryBoundP_mono_nat h (Nat.sub_le _ _)
          · exact h
        rcases q with u | s
        · exact ih a hP' (hChain a)
        · cases hs : s0Of s with
          | none => simp only [hs] at hChain; exact ih a hP' (hChain a)
          | some _ =>
              simp only [hs] at hChain
              exact isQueryBoundP_mono_nat (ih a hP' (hChain.2.2.2 a))
                (Nat.add_le_add_left (Nat.sub_le _ _) _)

private theorem flat_mprimOracleLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_chal q_chal_max q_prim c_H : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type} {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx}
    (J : ProbComp (Y × Ctx)) (hJ1 : Prod.fst <$> J =ᵈ oa_ram) (hJ2 : Prod.snd <$> J =ᵈ oa_ctx)
    {prolComp : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Ctx}
    (hProlSim : simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) prolComp =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx))
    {G_ctx : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool}
    {D_ram : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hLeafEq : ∀ p ∈ support J, eqOnAnsAt (spec := W_leaf) bChal
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx p.2)) (D_ram p.1))
    {g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool}
    (hQChal : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal)
    (hQPrim : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) T_linked (q_chal + q_prim) D_linked g')
    (hEqG : eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (g' ()) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (prolComp >>= G_ctx)))
    (hqChalMax : q_chal ≤ q_chal_max) (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram) B_ram := by
  let B_ram := simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (g' ())
  have hQChal' := isQueryBoundP_mono_nat hQChal hqChalMax
  have hQPrim' := isQueryBoundP_mono_nat hQPrim hQ
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal B_ram
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) := by
    have h1 := simMPrimAdv_eqOnAnsAt_of_allCap hPt MP hP hSpqr W_leaf bChal hEqG
    rw [simMPrimAdv_hybToMPrimAdv w ℓ MP W_leaf] at h1
    simpa only [B_ram, prefixAdvAvg, simulateQ_bind, hProlSim] using h1
  refine ⟨B_ram, ?_,
    ⟨g', isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      isQueryBoundP_mono_pred hQPrim' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      targetRAMWithin_mono hTgt hT (Nat.add_le_add hqChalMax hQ) hD, rfl⟩,
    (deqOnAnsAt_prefixAdvAvg_of_joint J hJ1 hJ2 D_ram _ fun p hp =>
      (deqOnAnsAt.of_eqOnAnsAt (hLeafEq p hp)).symm).trans
      (deqOnAnsAt.of_eqOnAnsAt hEqB).symm⟩
  dsimp only [B_ram]
  rw [simMPrimAdv_eq_simPrimAdv]
  exact isQueryBoundP_mono_pred (isQueryBoundP_simPrimAdv_inr
    (fun q : (MPrimGA ℓ Pt).Domain => match q with
      | .inl p => primImpl MP.P p
      | .inr p => sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
    (isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl))
    (by rintro (_ | _) h <;> simp at h ⊢) le_rfl

private theorem flat_mprimCoinLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_prim c_H : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type} {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx}
    (J : ProbComp (Y × Ctx)) (hJ1 : Prod.fst <$> J =ᵈ oa_ram) (hJ2 : Prod.snd <$> J =ᵈ oa_ctx)
    {prolComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Ctx}
    (hProlSim : ∀ rc, simulateQ (simPrimCoin (hybImpl (w := w) MP)) (prolComp rc) = oa_ctx)
    {G_coin : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool}
    {D_ram : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCoinEq : ∀ p ∈ support J, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin p.2 rc) = D_ram p.1 rc)
    {g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool}
    (hQPrim : ∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin
      (mprimAnsBudget ℓ) T_linked q_prim D_linked g')
    (hEqG : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
        (simulateQ (hybToMPrimCoin w ℓ Pt) (prolComp rc >>= fun o => G_coin o rc)))
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc := by
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simMPrimCoin ℓ Pt MP) (g' rc)
  refine ⟨B_ram,
    ⟨g', fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ,
      targetRAMWithin_mono hTgt hT hQ hD, fun _ _ => rfl⟩,
    fun rc hrc => ?_⟩
  have hEqCoin : B_ram rc =
      (oa_ctx >>= fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) := by
    have h1 := simMPrimCoin_eq_of_eqOnAnsAt_allCap hPt MP hP hSpqr (hEqG rc hrc)
    rw [simMPrimCoin_hybToMPrimCoin w ℓ MP, simulateQ_bind, hProlSim rc] at h1
    exact h1
  rw [hEqCoin]
  exact deq_bind_of_joint J hJ1 hJ2 (fun y => D_ram y rc)
    (fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc))
    fun p hp => by rw [hCoinEq p hp rc]

end PrefixQBAndJointClosers

/-! ## §2. Abstract `FlatSessBaseEnv` & Branch-Unified Chain Nodes -/

section FlatChainEngine

/-- Abstract Bank-`0..3` flat prologue + Stage-2 coroutine environment shared by both Model
composition (`A → R_pref → Session`) and CLI (`A → R_adapt → R_pref → Session`). -/
structure FlatSessBaseEnv
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt) {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) where
  hLawPt : LawfulBitCodec Pt
  kPt : ℕ
  hkPt : kPt ≤ 512
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hqInst : q ≤ qInst
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hnMin : sessionWireMin ≤ n
  hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)
  hBaseAq : ∀ y ∈ support oa_ram, MakesAtMostQueries (A_sm_ram y) q
  hBaseFit : ∀ y ∈ support oa_ram, MainSecurity.AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram y)
  r_base : ℕ
  hr_base : r_base + 4096 < immCapC
  Ctx : Type
  ctxOf : Ctx → PrefixCtx
  dfltCtx : Ctx
  initP0 : Ctx → (ℕ → ℕ) → (Fin r_base → ℕ) → Prop
  hInitP0_pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_base → ℕ}, initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂
  hInitP0_ctx : ∀ (o : Ctx) (m : ℕ → ℕ) (r : Fin r_base → ℕ), initP0 o m r →
    unpackWords w m (ctxSlotAddr w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n))) 768 =
      BitCodec.encode (ctxOf o)
  baseSkel_adv : SubSkel r_base
  baseSkel_coin : SubSkel r_base
  baseCodeLenMax : ℕ
  prolCodeLenMax : ℕ
  baseInstrBits : ℕ
  prolInstrBits : ℕ
  hBaseCallers_adv : baseSkel_adv.numCallers ≤ 1
  hBaseCallers_coin : baseSkel_coin.numCallers ≤ 1
  hBaseCodeLen_adv : baseSkel_adv.codeLen ≤ baseCodeLenMax
  hBaseCodeLen_coin : baseSkel_coin.codeLen ≤ baseCodeLenMax
  hCodeLenTotal : prolCodeLenMax + baseCodeLenMax < 3 * 2 ^ 193
  hBaseInstr_adv : baseSkel_adv.instrBitsBound ≤ baseInstrBits
  hBaseInstr_coin : baseSkel_coin.instrBitsBound ≤ baseInstrBits
  hDescBase : natFieldBits r_base + prolInstrBits + baseInstrBits ≤ D_base
  baseSub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    AdvSubWhere (G := SessG ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (initP0 o) 0
  baseSub_coin : ∀ o : Ctx,
    AdvSubWhere (G := SessG ℓ) (hybCoinTopEnv w ℓ Pt).AE
      (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n) (fun _ => True)
      Unit r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) (initP0 o) 0
  hBaseMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx), SubMatchesSkel baseSkel_adv (baseSub_adv W_leaf bChal o)
  hBaseMatch_coin : ∀ o : Ctx, SubMatchesSkel baseSkel_coin (baseSub_coin o)
  hBaseInstrDflt_adv :
    (baseSub_adv (CkaG Pt) ckaAnsBudget dfltCtx).instrBitsBound ≤ baseSkel_adv.instrBitsBound
  hBaseInstrDflt_coin : (baseSub_coin dfltCtx).instrBitsBound ≤ baseSkel_coin.instrBitsBound
  hBaseAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx), (baseSub_adv W_leaf bChal o).aInLen = 0
  hBaseAIn_coin : ∀ o : Ctx, (baseSub_coin o).aInLen = 0
  baseTime : Ctx → ℕ
  hBaseTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx), (baseSub_adv W_leaf bChal o).timeBudget ≤ baseTime o
  hBaseTime_coin : ∀ o : Ctx, (baseSub_coin o).timeBudget ≤ baseTime o
  stage2PrefBound : Ctx → ℕ → Prop
  hBasePref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx) (q_sub : ℕ), stage2PrefBound o q_sub →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_adv W_leaf bChal o).comp ())) (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBasePref_coin : ∀ (o : Ctx) (q_sub : ℕ), stage2PrefBound o q_sub →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_coin o).comp ())) (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBaseNoChain_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_adv W_leaf bChal o).comp ()))
      (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessG ℓ).Domain =>
        match d with | .inl (.inr _) => true | _ => false) q' = true) 0
  hBaseNoChain_coin : ∀ (o : Ctx),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_coin o).comp ()))
      (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessG ℓ).Domain =>
        match d with | .inl (.inr _) => true | _ => false) q' = true) 0
  Q_P_tot : ℕ
  hQP_le_cPref : Q_P_tot ≤ c_pref
  hQP_le_Tki : Q_P_tot ≤ T_ki
  prol_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (d : ℕ) (_hd : d ≤ 8) (callerBase : ℕ) (_hCB : callerBase ≤ 58)
    (_chainExtraTime : ℕ),
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum Unit Ctx 0 r_base w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) d initP0 false
  prol_coin : ∀ (d : ℕ) (_hd : d ≤ 8) (callerBase : ℕ) (_hCB : callerBase ≤ 58)
    (_chainExtraTime : ℕ),
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne (BitVec 256 × BitVec 256)
      Ctx 512 r_base w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) d initP0 true
  hProl_adv_numCallers : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).numCallers = 1
  hProl_coin_numCallers : ∀ d hd callerBase hCB chainExtraTime,
    (prol_coin d hd callerBase hCB chainExtraTime).numCallers = 1
  hProl_adv_callerBase : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).callerBase = callerBase
  hProl_coin_callerBase : ∀ d hd callerBase hCB chainExtraTime,
    (prol_coin d hd callerBase hCB chainExtraTime).callerBase = callerBase
  hProl_adv_codeLen : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).codeLen ≤ prolCodeLenMax
  hProl_coin_codeLen : ∀ d hd callerBase hCB chainExtraTime,
    (prol_coin d hd callerBase hCB chainExtraTime).codeLen ≤ prolCodeLenMax
  hProl_adv_instrBits : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).instrBitsBound ≤ prolInstrBits
  hProl_coin_instrBits : ∀ d hd callerBase hCB chainExtraTime,
    (prol_coin d hd callerBase hCB chainExtraTime).instrBitsBound ≤ prolInstrBits
  hProl_adv_subTime : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime o,
    baseTime o + chainExtraTime ≤ (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).subTime o
  hProl_coin_subTime : ∀ d hd callerBase hCB chainExtraTime o,
    baseTime o + chainExtraTime ≤ (prol_coin d hd callerBase hCB chainExtraTime).subTime o
  hProl_adv_totalBudget : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    (prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).totalBudget + 18 * Q_P_tot + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + chainExtraTime + 1000
  hProl_coin_totalBudget : ∀ d hd callerBase hCB chainExtraTime,
    (prol_coin d hd callerBase hCB chainExtraTime).totalBudget + 18 * Q_P_tot + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) + chainExtraTime + 1000
  hProl_adv_noChal : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) 0
  hProl_adv_noChain : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (fun q' => liftPred (fun d' : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d' with | .inl (.inr _) => true | _ => false) q' = true) 0
  hProl_coin_noChain : ∀ d hd callerBase hCB chainExtraTime rc,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((prol_coin d hd callerBase hCB chainExtraTime).comp rc))
      (fun q' => liftPred (fun d' : (HybS0 w ℓ Pt).Domain =>
        match d' with | .inr _ => true | _ => false) q' = true) 0
  hProl_adv_pref : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime
    (K : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (K o))
        (flatHybPrefPredSum w ℓ Pt W_leaf) q_sub) →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp () >>= K))
      (flatHybPrefPredSum w ℓ Pt W_leaf) Q_P_tot
  hProl_coin_pref : ∀ d hd callerBase hCB chainExtraTime
    (K : Ctx → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (K o))
        (flatHybPrefPredCoin w ℓ Pt) q_sub) →
    ∀ rc, IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((prol_coin d hd callerBase hCB chainExtraTime).comp rc >>= K))
      (flatHybPrefPredCoin w ℓ Pt) Q_P_tot
  oa_ctx : ProbComp Ctx
  J : ProbComp ((PrefixCtx × St) × Ctx)
  hJ1 : Prod.fst <$> J =ᵈ oa_ram
  hJ2 : Prod.snd <$> J =ᵈ oa_ctx
  hJ_ctx : ∀ p ∈ support J, ctxOf p.2 = p.1.1
  hProlSim_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
      ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()) =
    (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx)
  hProlSim_coin : ∀ d hd callerBase hCB chainExtraTime rc,
    simulateQ (simPrimCoin (hybImpl (w := w) MP))
      ((prol_coin d hd callerBase hCB chainExtraTime).comp rc) = oa_ctx
  hStage2Eq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) p, p ∈ support J →
    eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ)) ((baseSub_adv W_leaf bChal p.2).comp ()))
      (A_sm_ram p.1)
  hStage2Eq_coin : ∀ p, p ∈ support J →
    eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ)) ((baseSub_coin p.2).comp ()))
      (A_sm_ram p.1)

section WithBaseEnv

variable
  {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
  {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}

abbrev FlatSessBaseEnv.slotW
    (_E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram) : ℕ :=
  sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)

abbrev FlatSessBaseEnv.P_args
    (_E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram) : SessPrimArgs ℓ Pt :=
  ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩

theorem FlatSessBaseEnv.hPtLe
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
  fun p => (E.hPtEq p).le.trans E.hkPt

/-- Bundled stage-input wiring shared by `flatChainStep1`, `flatChainStep2`,
`flatChainCloseCoin1`, and `flatChainCloseCoin2`. -/
structure FlatStageIn
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    (j : Fin 8) (Arg In : Type) [BitCodec Arg] [BitCodec In]
    (initDepth slotAddr slotBits : ℕ) where
  toIn : E.Ctx → Arg → In
  toInY : PrefixCtx → Arg → In
  hToInEq : ∀ p ∈ support E.J, ∀ x, toIn p.2 x = toInY p.1.1 x
  inMode : StageInMode
  hFits : StageInFits w E.slotW j.val inMode
  hSmall : StageInSmall w E.slotW inMode
  hCodeLe : stageInCodeLen w inMode ≤ 60
  hStepLe : stageInStepBound w inMode ≤ 30000
  hSpec : ∀ (o : E.Ctx) (x : Arg) (c : RAMCfg (linkRegs rChain E.r_base)),
    InitBelow w (E.initP0 o) initDepth c →
    unpackWords w c.data.mem slotAddr slotBits = BitCodec.encode x →
    stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x)
  hLen4096 : ∀ (o : E.Ctx) (x : Arg), (BitCodec.encode (toIn o x)).length ≤ 4096

section WithE

variable (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
  (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)

private theorem hFits_qPrim
    {c_chain : ℕ} (hc : c_chain ≤ 3 * sessionCostSum ℓ qep qInst) :
    Fits w (E.Q_P_tot + c_chain) ∧ E.Q_P_tot + c_chain ≤ c_pref + sessionPrimCap ℓ qep qInst := by
  obtain ⟨G_geom, hTH_bank, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hBankLtPow : bankSz w < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_lo; omega)
  exact ⟨by have := E.hQP_le_Tki; unfold Fits; omega,
    by unfold sessionPrimCap; have := E.hQP_le_cPref; omega⟩

/-- Shared ambient properties unifying the `adv` and `coin` branches of every chain stage. -/
private structure FlatAmbProps
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_out ansOut mode clsP) where
  hLiftSupp : AmbEnvLiftSupp AE
  hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW') [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
      (flatHybPrefPredSum w ℓ Pt W) 0
  hLiftWords : ∀ {ιW' : Type} {W : OracleSpec.{0, 0} ιW'}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
    bW ≤ 512 → 258 + wEx / 2 ≤ flatHybQWordsMax ℓ qep qInst n →
    SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG →
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w
      (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X)) qP wEx
  hSem : SessAmbAdvSem AE E.P_args.impl (hybImpl (w := w) MP)

private theorem flatAmbProps_adv
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) : FlatAmbProps E (hybAmbEnv_adv w ℓ Pt W_leaf bChal) :=
  { hLiftSupp := ambEnvLiftSupp_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
      (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal
    hLiftZero := fun W _ _ ansW _ X => isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X
    hLiftWords := hybAmbLiftWords_adv w ℓ W_leaf bChal (flatHybQWordsMax ℓ qep qInst n)
    hSem := flatHybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal }

private theorem flatAmbProps_coin : FlatAmbProps E (hybCoinTopEnv w ℓ Pt).AE :=
  { hLiftSupp := ambEnvLiftSupp_l3Coin (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
      (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)
    hLiftZero := fun W _ _ ansW _ X => isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X
    hLiftWords := hybAmbLiftWords_coin w ℓ (flatHybQWordsMax ℓ qep qInst n)
    hSem := (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem }

/-- Single-branch inductive chain state shared between the `adv` and `coin` branches. -/
structure FlatSessBranch
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_out ansOut mode clsP)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (SemEq : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  hd_le : d ≤ 8
  skel : SubSkel E.r_base
  hCallers : skel.numCallers ≤ 1 + 6 * d
  hCodeLen : skel.codeLen ≤ E.baseCodeLenMax + d * stageCodeSlack
  hInstrBits : skel.instrBitsBound ≤ E.baseInstrBits + extraBits
  sub : ∀ o : E.Ctx, AdvSubWhere (G := G) AE ansG n_G qPred aIn E.r_base w E.slotW (E.initP0 o) d
  hMatch : ∀ o : E.Ctx, SubMatchesSkel skel (sub o)
  hInstr_dflt : (sub E.dfltCtx).instrBitsBound ≤ skel.instrBitsBound
  hAIn : ∀ o : E.Ctx, (sub o).aInLen = outInLen
  hTime : ∀ o : E.Ctx, (sub o).timeBudget ≤
    E.baseTime o + 154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hPref : ∀ (o : E.Ctx) (q_sub : ℕ), E.stage2PrefBound o q_sub → ∀ a : aIn,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG)) ((sub o).comp a))
      (flatHybPrefPredSum w ℓ Pt G) q_sub
  hAW : ∀ (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG) w
      (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG)) ((sub o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hQGame : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → ∀ a : aIn,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) ((sub p.2).comp a)))
      (fun q' => q'.isRight = true) q_game
  hEq : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → ∀ a : aIn,
    SemEq (simulateQ (simPrimAdv (hybImpl (w := w) MP) G) ((sub p.2).comp a)) (A_sem p.1 a)

/-- Paired `adv`/`coin` inductive tight-relocation flat chain node at depth `d ≤ 8`. -/
structure FlatSessChainNodeGen
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (SemEq : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) where
  adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ),
    FlatSessBranch E (hybAmbEnv_adv w ℓ Pt W_leaf bChal) G ansG n_G qPred aIn outInLen
      d q_game c_acc nIOCoeff quadCoeff extraBits SemEq A_sem
  coin : FlatSessBranch E (hybCoinTopEnv w ℓ Pt).AE G ansG n_G qPred aIn outInLen
    d q_game c_acc nIOCoeff quadCoeff extraBits SemEq A_sem

abbrev FlatSessChainNode
    {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) :=
  FlatSessChainNodeGen E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
    extraBits (eqOnAnsAt (spec := G) ansG) A_sem

abbrev FlatSessChainNodeHonest
    {ιG : Type} (G : OracleSpec.{0, 0} ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool) :=
  FlatSessChainNodeGen E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
    extraBits (eqOnHonest G ansG ansPred) A_sem

section WithEImp

variable {E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
  (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram}

private def FlatSessBranch.map
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_out ansOut mode clsP}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {outInLen d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' extraBits extraBits' : ℕ}
    {SemEq SemEq' : OracleComp (unifSpec + G) Bool → OracleComp (unifSpec + G) Bool → Prop}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (B : FlatSessBranch E AE G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits SemEq A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (he : extraBits ≤ extraBits') (hSem : ∀ {C₁ C₂}, SemEq C₁ C₂ → SemEq' C₁ C₂) :
    FlatSessBranch E AE G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff'
      extraBits' SemEq' A_sem :=
  { B with
    hInstrBits := le_trans B.hInstrBits (Nat.add_le_add_left he _)
    hTime := fun o => by
      have h0 := B.hTime o
      have := Nat.mul_le_mul_left 154000 hc
      have := Nat.mul_le_mul_right ((q + 3) * (sessionIOBound ℓ qep n + 1)) hn
      have := Nat.mul_le_mul_right (2 ^ 40 * (q + 3) ^ 2) hqd
      omega
    hAW := fun o a =>
      ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _) (B.hAW o a)
    hEq := fun p hp a => hSem (B.hEq p hp a) }

def FlatSessChainNode.toHonest
    {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    FlatSessChainNodeHonest E G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff
      quadCoeff extraBits A_sem :=
  ⟨fun W_leaf _ _ bChal =>
      (N.adv W_leaf bChal).map le_rfl le_rfl le_rfl le_rfl (eqOnHonest_of_eqOnAnsAt ansPred),
   N.coin.map le_rfl le_rfl le_rfl le_rfl (eqOnHonest_of_eqOnAnsAt ansPred)⟩

def FlatSessChainNode.mono
    {ιG : Type} {G : OracleSpec.{0, 0} ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {outInLen d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' extraBits extraBits' : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (he : extraBits ≤ extraBits') :
    FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff'
      extraBits' A_sem :=
  ⟨fun W_leaf _ _ bChal => (N.adv W_leaf bChal).map hc hn hqd he id,
   N.coin.map hc hn hqd he id⟩

end WithEImp

private def mkBaseBranch
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      spec_out ansOut mode clsP}
    (skel : SubSkel E.r_base) (hCallers : skel.numCallers ≤ 1)
    (hCodeLen : skel.codeLen ≤ E.baseCodeLenMax) (hInstr : skel.instrBitsBound ≤ E.baseInstrBits)
    (sub : ∀ o : E.Ctx, AdvSubWhere (G := SessG ℓ) AE (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit E.r_base w E.slotW (E.initP0 o) 0)
    (hMatch : ∀ o, SubMatchesSkel skel (sub o)) (hAIn : ∀ o, (sub o).aInLen = 0)
    (hTime : ∀ o, (sub o).timeBudget ≤ E.baseTime o)
    (hPref : ∀ o q_sub, E.stage2PrefBound o q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
          (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
          ((sub o).comp ())) (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub)
    (hNoChain : ∀ o,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
          (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
          ((sub o).comp ()))
        (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessG ℓ).Domain =>
          match d with | .inl (.inr _) => true | _ => false) q' = true) 0)
    (hEq : ∀ p ∈ support E.J,
      eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ)) ((sub p.2).comp ())) (A_sm_ram p.1)) :
    FlatSessBranch E AE (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0
      (eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)) (fun y () => A_sm_ram y) where
  hd_le := Nat.zero_le _
  skel := skel
  hCallers := hCallers
  hCodeLen := by simpa using hCodeLen
  hInstrBits := by simpa using hInstr
  sub := fun o =>
    advSubWhere_withTightBits (sub o) skel.instrBitsBound
      fun basePC qUpPC hDonePC midPrimPC faultPC h1 h2 h3 h4 h5 => by
        rw [(hMatch o).2.2.2.2.2]
        rw [(hMatch o).2.2.1] at h1
        exact skel.hInstrBits basePC qUpPC hDonePC midPrimPC faultPC h1 h2 h3 h4 h5
  hMatch := hMatch
  hInstr_dflt := le_rfl
  hAIn := hAIn
  hTime := fun o => by dsimp only [advSubWhere_withTightBits]; simpa using hTime o
  hPref := fun o q_sub hQ () => hPref o q_sub hQ
  hAW := fun o () => by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred (hNoChain o)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  hQGame := fun p hp () => by
    dsimp only [advSubWhere_withTightBits]
    have hEq' := hEq p hp
    unfold eqOnAnsAt at hEq'
    rw [hEq']
    have hy : p.1 ∈ support oa_ram := by
      rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]
      exact Set.mem_image_of_mem Prod.fst hp
    exact isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsAt
      (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => true)
      (isQueryBoundP_mono_pred (E.hBaseAq p.1 hy) (by rintro (_ | _) h <;> exact h) le_rfl))
      (by rintro (_ | _) h <;> exact h) le_rfl
  hEq := fun p hp () => hEq p hp

/-- Base `d = 0` `FlatSessChainNode` (`extraBits = 0`). -/
noncomputable def flatChainBase :
    FlatSessChainNode E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y) where
  adv := fun W_leaf _ _ bChal =>
    mkBaseBranch E E.baseSkel_adv E.hBaseCallers_adv E.hBaseCodeLen_adv E.hBaseInstr_adv
      (E.baseSub_adv W_leaf bChal) (E.hBaseMatch_adv W_leaf bChal) (E.hBaseAIn_adv W_leaf bChal)
      (E.hBaseTime_adv W_leaf bChal) (E.hBasePref_adv W_leaf bChal)
      (E.hBaseNoChain_adv W_leaf bChal) (E.hStage2Eq_adv W_leaf bChal)
  coin :=
    mkBaseBranch E E.baseSkel_coin E.hBaseCallers_coin E.hBaseCodeLen_coin E.hBaseInstr_coin
      E.baseSub_coin E.hBaseMatch_coin E.hBaseAIn_coin E.hBaseTime_coin E.hBasePref_coin
      E.hBaseNoChain_coin E.hStage2Eq_coin

/-! ## §3. Arithmetic, Buffer & Cost Helpers -/

private theorem flatChain_bufProps {L : ℕ}
    (hBuf : ∀ L', L' ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) →
      wordsFor w L' ≤ E.slotW ∧ Fits w (L' + 2) ∧ 1 + wordsFor w (L' + 2) ≤ bankSz w)
    (hL : L ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3)) :
    wordsFor w L ≤ E.slotW ∧ Fits w L ∧ Fits w (L + 1) ∧
      wordsFor w L ≤ bankSz w ∧ wordsFor w (L + 1) ≤ bankSz w := by
  obtain ⟨hS, hF2, hB2⟩ := hBuf L hL
  refine ⟨hS,
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hF2),
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) L) (Nat.le_of_lt hF2),
    le_trans (wordsFor_mono w (Nat.le_add_right L 2)) (le_trans (Nat.le_add_left _ 1) hB2),
    le_trans (wordsFor_mono w (Nat.add_le_add_left (by decide : 1 ≤ 2) L))
      (le_trans (Nat.le_add_left _ 1) hB2)⟩

private theorem flatChain_ansIn_buf {nAns_in : ℕ} (h : nAns_in ≤ 2 ^ 28 * (q + 3)) :
    nAns_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3) :=
  le_trans h (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29))
    (Nat.le_add_left _ _))

private theorem q_lt_pow64_and_immCapC_flat {q qF : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqF : qF ≤ 2 * (q + 3)) :
    qF < 2 ^ 64 ∧ qF < immCapC := by
  unfold immCapC
  exact ⟨by omega, by omega⟩

private theorem twelve_mul_wordsFor_le_flat {w L : ℕ} (hw : 64 ≤ w) :
    12 * wordsFor w L ≤ L + 12 := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have h1 : (L + w - 1) / w ≤ L / 64 + 1 := by
    rcases L with _ | L'
    · rw [Nat.zero_add]
      have : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · rw [show L' + 1 + w - 1 = L' + w by omega, Nat.add_div_right L' (by omega)]
      exact Nat.add_le_add_right
        (le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left hw (by decide))) 1
  omega

private theorem refuseStep_time_le_flat {w ℓ qep q n n_red nAns_sess subC subT : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hnR : n_red ≤ sessionIOBound ℓ qep n) (hnA : nAns_sess ≤ sessionIOBound ℓ qep n)
    (hSubC : subC ≤ 1) :
    2 + stageInStepBound w (.constBits []) +
      stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ +
      passAInStepBound .unitAIn + 1 + subT +
      q * (n_red + 21 * w +
        stagePhaseCost w subC n_red nAns_sess
          (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget ⟨0, 1, 512, 0⟩ + 25) +
      (stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
    subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
  have hCtCap : sessRefuseCtCap ℓ < 268435456 := by
    unfold sessRefuseCtCap
    have : ℓ < 1000000 := hℓ
    have h27 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    omega
  have hWFCt : wordsFor w (sessRefuseCtCap ℓ) ≤ 4194304 := by
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have hPhS : ∀ T₀, stagePhaseCost w subC n_red nAns_sess T₀ ⟨0, 1, 512, 0⟩ =
      2 * T₀ + (4 * n_red + 22 * nAns_sess + 46 * w + 2 * (subC + 6) + 200) + 20 := fun T₀ => by
    unfold stagePhaseCost stageGameQueryGlue
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
  have hPh16 : stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ = 52 := by
    unfold stagePhaseCost
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  have hIn : stageInStepBound w (.constBits []) = 4 := by
    dsimp only [stageInStepBound]
    rw [packBits_nil]
    rfl
  have hStepEq : (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget =
      64 * (n_red + nAns_sess) + 32 * sessRefuseCtCap ℓ +
        q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) + 512 := rfl
  have hqW : q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) ≤ 33554500 * q := by
    rw [Nat.mul_comm 33554500]
    exact Nat.mul_le_mul_left q (by omega)
  have hMul := Nat.mul_le_mul (show q ≤ q + 3 by omega) (show n_red + 21 * w +
      stagePhaseCost w subC n_red nAns_sess
        (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget ⟨0, 1, 512, 0⟩ + 25 ≤
      283 * (sessionIOBound ℓ qep n + 1) + 68719476736 * (q + 3) by rw [hPhS, hStepEq]; omega)
  have h9 : 9 ≤ (q + 3) ^ 2 :=
    le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
  have hDist : (q + 3) * (283 * (sessionIOBound ℓ qep n + 1) + 68719476736 * (q + 3)) =
      283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 68719476736 * (q + 3) ^ 2 := by ring
  rw [hDist] at hMul
  have hQ2 : 68719476736 * (q + 3) ^ 2 + 151 ≤ 1 * (2 ^ 40 * (q + 3) ^ 2) := by
    calc _ ≤ 68719476736 * (q + 3) ^ 2 + 21 * (q + 3) ^ 2 := by gcongr; omega
      _ = (68719476736 + 21) * (q + 3) ^ 2 := by ring
      _ ≤ (1 * 2 ^ 40) * (q + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  rw [hIn, show passAInStepBound .unitAIn = 0 from rfl, hPh16]
  omega

include E in
private theorem flatStage_timeBank_and_wTime
    {qF c_map tBudget : ℕ} (hqF : qF ≤ q + 2) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (htB : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
      2048 * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 2048) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  obtain ⟨_, hTH_bank, hwTH, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hqInst := E.hqInst
  have hℓ1 : ℓ < 1000000 := E.hℓ
  clear E
  generalize sessionIOBound ℓ qep n = nIO0 at htB hParts
  generalize sessionTimeH ℓ qep qInst T_ki n = T_H0 at hTH_bank hwTH hParts
  generalize sessionCostSum ℓ qep qInst = C_S at hcMap hParts hCSLB
  have hQuadEll : 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * C_S := by
    have h1 : 8 * 2 ^ 40 * (q + 3) ^ 2 ≤ 100000 * (102405120 * (qInst + 3) ^ 2) :=
      calc _ ≤ (8 * 2 ^ 40) * (qInst + 3) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ (100000 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    have h2 : 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * (323989504 * (qInst + 3)) :=
      calc _ = (2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
        _ ≤ 16777216000000 * (qInst + 3) :=
            Nat.mul_le_mul (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hℓ1))
              (by norm_num)) (by omega)
        _ ≤ (100000 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact le_trans (Nat.add_le_add h1 h2)
      (le_trans (by ring : _ = _).le (Nat.mul_le_mul_left 100000 hCSLB))
  have hIO : 2048 * (qF + 1) * (nIO0 + 1) ≤ 16384 * ((qInst + 3) * (nIO0 + 1)) := by
    rw [Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 2048 (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by decide))
  have hLeTH : tBudget ≤ T_H0 := by omega
  exact ⟨le_trans hLeTH (Nat.le_of_lt hTH_bank), lt_of_le_of_lt (Nat.mul_le_mul_left w hLeTH) hwTH⟩

private theorem flatChain_stagePhaseCost_le {w subC n_out nAns_out T₀ : ℕ} {qs : PhaseQSpec}
    (hw : w ≤ 192) (hSubC : subC ≤ 49) (hb : qs.bPrimWords ≤ 512) :
    stagePhaseCost w subC n_out nAns_out T₀ qs ≤
      2 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra +
        qs.qGame * stageGameQueryGlue w subC n_out nAns_out + 20 := by
  unfold stagePhaseCost
  have := Nat.mul_le_mul_left qs.qPrim
    (show stagePrimQueryGlue w subC qs.bPrimWords ≤ 20000 by unfold stagePrimQueryGlue; omega)
  omega

private theorem flatChain_coinPhaseCost_le {w c T₀ : ℕ} {qs : CoinPhaseQSpec}
    (hw : w ≤ 192) (hc : c ≤ 55) (hb : qs.bPrimWords ≤ 512) :
    coinPhaseCost w c T₀ qs ≤ 3 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra + 20 := by
  unfold coinPhaseCost
  have := Nat.mul_le_mul_left qs.qPrim
    (show 36 * qs.bPrimWords + 2 * w + 2 * (c + 1) + 200 ≤ 20000 by omega)
  omega

private theorem subMatchesSkel_withTightBits_both {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n_in : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {d : ℕ}
    {sub₁ : AdvSubWhere AE ansG n_in qPred aIn r_A w slotWords initP₁ d}
    {sub₂ : AdvSubWhere AE ansG n_in qPred aIn r_A w slotWords initP₂ d}
    {b₁ b₂ : ℕ} {hb₁ hb₂} (h : SubMatchesSkel (skelOfAdvSub sub₁) sub₂) :
    SubMatchesSkel (skelOfAdvSub (advSubWhere_withTightBits sub₁ b₁ hb₁))
      (advSubWhere_withTightBits sub₂ b₂ hb₂) := h

private theorem flatChain_timeAcc_step
    {baseT subT c_acc c_map nIOCoeff dNIO quadCoeff dQuad j q nIO ℓ : ℕ}
    (hT0 : subT ≤ baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) :
    subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
      dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
    baseT + 154000 * (c_acc + c_map) + (nIOCoeff + dNIO) * ((q + 3) * (nIO + 1)) +
      (quadCoeff + dQuad) * (2 ^ 40 * (q + 3) ^ 2) + (j + 1) * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by
  calc _ ≤ (baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
          quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
          154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
          dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by gcongr
    _ = _ := by ring

private theorem flatChain_phase_wEx_bounds {ℓ qep q qInst n qF c_map wEx : ℕ}
    (hqInst : q ≤ qInst) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst) (hqF : qF ≤ q + 2)
    (hwEx : wEx ≤ 64 * c_map + 4 * (qF + 1) * (sessionIOBound ℓ qep n + 1)) :
    (258 + wEx / 2 ≤ flatHybQWordsMax ℓ qep qInst n) ∧
    (wEx ≤ 64 * c_map + 4 * ((q + 3) * (sessionIOBound ℓ qep n + 1))) :=
  ⟨le_trans (Nat.add_le_add_left (Nat.div_le_div_right (by rw [← Nat.mul_assoc 4]; exact hwEx)) 258)
     (flatHybQWordsMax_phase_le hqInst hcMap hqF le_rfl),
   le_trans (by rw [← Nat.mul_assoc 4]; exact hwEx)
     (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) _)⟩

private theorem flatChain_awAcc_step {c_acc c_map j q nIO wEx : ℕ}
    (hwEx : wEx ≤ 64 * c_map + 4 * ((q + 3) * (nIO + 1))) :
    64 * c_acc + 4 * j * ((q + 3) * (nIO + 1)) + wEx ≤
      64 * (c_acc + c_map) + 4 * (j + 1) * ((q + 3) * (nIO + 1)) := by
  calc _ ≤ 64 * c_acc + 4 * j * ((q + 3) * (nIO + 1)) +
          (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
    _ = _ := by ring

private theorem flatChain_wEx36_le {qF q nIO c_map wEx : ℕ} (hqF : qF ≤ q + 2)
    (hwEx : wEx ≤ 64 * c_map + 4 * (qF + 1) * (nIO + 1)) :
    36 * wEx ≤ 2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
  have h1 : (qF + 1) * (nIO + 1) ≤ (q + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  calc 36 * wEx ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (nIO + 1))) := by
        rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
    _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
    _ = _ := by ring

private theorem flatChain_scale_tSum {m tSum c_map qIn q ℓ kIO qF nIO c0 aC aQ aIO a0 : ℕ}
    (hqF : qF ≤ q + 2)
    (hT : tSum ≤ 65536 * c_map + qIn * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + kIO * (qF + 1) * (nIO + 1) + c0)
    (h1 : m * 65536 = aC) (h2 : m * qIn = aQ) (h3 : m * kIO = aIO) (h4 : m * c0 = a0) :
    m * tSum ≤ aC * c_map + aQ * (2 ^ 40 * (q + 3) ^ 2) +
      m * 2 ^ 24 * (q + 2) * (ℓ + 1) + aIO * ((q + 3) * (nIO + 1)) + a0 := by
  subst h1 h2 h3 h4
  have hQF : (qF + 1) * (nIO + 1) ≤ (q + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  calc m * tSum ≤ m * (65536 * c_map + qIn * 2 ^ 40 * (q + 3) ^ 2 +
          2 ^ 24 * (q + 2) * (ℓ + 1) + kIO * ((qF + 1) * (nIO + 1)) + c0) := by
        rw [← Nat.mul_assoc kIO]; exact Nat.mul_le_mul_left m hT
    _ ≤ m * (65536 * c_map + qIn * 2 ^ 40 * (q + 3) ^ 2 +
          2 ^ 24 * (q + 2) * (ℓ + 1) + kIO * ((q + 3) * (nIO + 1)) + c0) := by gcongr
    _ = _ := by ring

private theorem flatChain_childQ_le {qF q nIO x a b : ℕ}
    (hqF : qF ≤ q + 3) (hx : x ≤ a * (nIO + 1) + b * 2 ^ 28 * (q + 3)) :
    qF * x ≤ a * ((q + 3) * (nIO + 1)) + b * 2 ^ 28 * (q + 3) ^ 2 :=
  le_trans (Nat.mul_le_mul hqF hx) (by ring : _ = _).le

private theorem flatChain_outQ_le {w subC n_out nAns_out q nIO k m_out m_ans : ℕ}
    (hw : w ≤ 192) (hSubC : subC ≤ 49)
    (hnO : n_out ≤ m_out * nIO + 2 ^ 28 * (q + 3))
    (hnA : nAns_out ≤ m_ans * nIO + 2 ^ 28 * (q + 3)) :
    (k * (q + 3)) * stageGameQueryGlue w subC n_out nAns_out ≤
      (k * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) +
        (k * 27) * 2 ^ 28 * (q + 3) ^ 2 := by
  unfold stageGameQueryGlue
  have hmO := Nat.mul_le_mul_left m_out (Nat.le_add_right nIO 1)
  have hmA := Nat.mul_le_mul_left m_ans (Nat.le_add_right nIO 1)
  have hAdd : 4 * (m_out * (nIO + 1)) + 22 * (m_ans * (nIO + 1)) =
      (4 * m_out + 22 * m_ans) * (nIO + 1) := by ring
  have h28 : 26 * (2 ^ 28 * (q + 3)) + 2 ^ 28 * (q + 3) = 27 * 2 ^ 28 * (q + 3) := by ring
  have hConst : 46 * w + 2 * (subC + 6) + 200 ≤ 2 ^ 28 * (q + 3) := by omega
  exact le_trans (Nat.mul_le_mul_left _ (by
    rw [← hAdd, ← h28]
    omega :
    4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200 ≤
      (4 * m_out + 22 * m_ans) * (nIO + 1) + 27 * 2 ^ 28 * (q + 3))) (by ring : _ = _).le

private theorem flatChain_qF_phase_le {qF A B C D E F G : ℕ}
    (h : B ≤ C + D + E + F + 20) :
    qF * (A + B + G) ≤ qF * (A + G + 20) + qF * C + qF * D + qF * E + qF * F :=
  le_trans (Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left h A) G))
    (by ring : _ = _).le

private theorem flatChain_guardB_le {d c_acc q_ex : ℕ}
    (hqInst : q ≤ qInst) (hd8 : d ≤ 8) (hcAcc : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hqEx : q_ex ≤ 2 * (q + 3)) :
    18 * E.Q_P_tot + 2895 * c_acc +
      3 * (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1))) + 4 * q_ex ≤
      18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst) := by
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hDMul : (4 * d) * ((q + 3) * (sessionIOBound ℓ qep n + 1)) ≤
      32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  unfold guardChainB0
  clear * - hcAcc hqEx hCSLB hqInst hDMul
  omega

private theorem flatChain_progLen_lt_immCapC {c0 pC pL cL baseMax prolMax d uSum extra : ℕ}
    (hd : d ≤ 8) (hc0 : c0 ≤ 58) (hpC : pC = 1) (hpL : pL ≤ prolMax)
    (hcL : cL ≤ baseMax + d * stageCodeSlack) (hTot : prolMax + baseMax < 3 * 2 ^ 193)
    (hu : uSum ≤ 5 * sessProgBitsCap + 40000) (hEx : extra ≤ 2000) :
    extra + 2 * (c0 + pC) + pL + cL + uSum < immCapC := by
  have hd8 := Nat.mul_le_mul_right stageCodeSlack hd
  have hNum : 8 * stageCodeSlack + 5 * sessProgBitsCap + 3 * 2 ^ 193 + 100000 < immCapC := by
    norm_num [stageCodeSlack, sessProgBitsCap, immCapC]
  omega

private theorem flatChainClose_time_le
    {ℓ qep q qInst T_ki n w d prolTB Q_P_tot c_acc c_map nIOCoeff quadCoeff stageCost
      aC aQ a28 aL aN aConst : ℕ}
    (hqInst : q ≤ qInst) (hℓ : ℓ < 1000000)
    (hcAcc : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (haC : aC ≤ 220000) (hnIO : nIOCoeff + aN + 84 ≤ 16234)
    (hQuad : quadCoeff + aQ ≤ 73) (ha28 : a28 ≤ 64)
    (hEll : 2 * d + aL ≤ 17) (haConst : aConst ≤ 50000)
    (hPTB : prolTB + 18 * Q_P_tot + 16 ≤
      T_ki + q * (84 * (sessionIOBound ℓ qep n + 1) + 1600) +
        (154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
          quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) + 1000)
    (hStage : stageCost ≤
      aC * c_map + aQ * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 +
        aL * 2 ^ 24 * (q + 2) * (ℓ + 1) + aN * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + aConst)
    (hSlackLe : guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
      16384 * sessionCostSum ℓ qep qInst + 150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) :
    8 + prolTB + stageCost + (18 * Q_P_tot + guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst)) +
      abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤ sessionTimeH ℓ qep qInst T_ki n := by
  let nIO := sessionIOBound ℓ qep n
  let CS := sessionCostSum ℓ qep qInst
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hQ2Le : (q + 3) ^ 2 ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQM_nIO : (q + 3) * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  have hProlQ : q * (84 * (nIO + 1) + 1600) ≤ 84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right q 3)
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1600 (by omega : 0 < q + 3)) _)) (by ring : _ = _).le
  have hCMul : 154000 * c_acc + aC * c_map ≤ 660000 * CS :=
    calc _ ≤ 220000 * (c_acc + c_map) := by
            rw [Nat.mul_add]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_right _ haC)
      _ ≤ 220000 * (3 * CS) := Nat.mul_le_mul_left _ hcAcc
      _ = 660000 * CS := by ring
  have hTotalNIO : (nIOCoeff + aN + 84) * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) ≤
      16384 * ((qInst + 3) * (nIO + 1)) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul hnIO hQM_nIO) _) (by ring : _ = _).le
  have h9 : 9 ≤ (qInst + 3) ^ 2 :=
    le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
  have hQPart : (quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 +
      1600 * (q + 3) ^ 2 + (8 + 1000 + aConst + 2 ^ 21) ≤
      896480 * (102405120 * (qInst + 3) ^ 2) := by
    have hQT : (quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 +
        1600 * (q + 3) ^ 2 ≤ (73 * 2 ^ 40 + 64 * 2 ^ 28 + 1600) * (qInst + 3) ^ 2 :=
      calc _ ≤ 73 * (2 ^ 40 * (q + 3) ^ 2) + 64 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 := by gcongr
        _ = (73 * 2 ^ 40 + 64 * 2 ^ 28 + 1600) * (q + 3) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hQ2Le
    have hC2 : 8 + 1000 + aConst + 2 ^ 21 ≤ 300000 * (qInst + 3) ^ 2 := by
      have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
      exact le_trans (by clear * - haConst h21; omega : 8 + 1000 + aConst + 2 ^ 21 ≤ 300000 * 9)
        (Nat.mul_le_mul_left 300000 h9)
    calc _ ≤ (73 * 2 ^ 40 + 64 * 2 ^ 28 + 301600) * (qInst + 3) ^ 2 :=
          le_trans (Nat.add_le_add hQT hC2) (by ring : _ = _).le
      _ ≤ (896480 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  have hLPart : d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + aL * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
      896480 * (323989504 * (qInst + 3)) :=
    calc _ = ((2 * d + aL) * 2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
      _ ≤ 285212672000000 * (qInst + 3) :=
        Nat.mul_le_mul (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hEll)
          (Nat.succ_le_of_lt hℓ)) (by norm_num)) (by omega)
      _ ≤ (896480 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  have hSlackCS : _ ≤ 896480 * CS :=
    le_trans (Nat.add_le_add hQPart hLPart)
      (le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left _ hCSLB))
  have hPTB' := le_trans hPTB
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hProlQ _) _) _)
  have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hPTB' 8) hStage) hSlackLe
  have hSum : 8 + prolTB + stageCost + (18 * Q_P_tot + guardChainB0 ℓ qep qInst n (31 * CS)) +
      abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤
      T_ki + (154000 * c_acc + aC * c_map) + 16384 * CS +
        ((quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
          (8 + 1000 + aConst + 2 ^ 21) +
          (d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + aL * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
        ((nIOCoeff + aN + 84) * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1))) := by
    have hL : 8 + prolTB + stageCost + (18 * Q_P_tot + guardChainB0 ℓ qep qInst n (31 * CS)) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 =
        8 + (prolTB + 18 * Q_P_tot + 16) + stageCost +
          (guardChainB0 ℓ qep qInst n (31 * CS) +
            abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n)) := by ring
    rw [hL]
    exact le_trans h1 (by ring : _ = _).le
  have hFin : T_ki + (154000 * c_acc + aC * c_map) + 16384 * CS + _ + _ ≤
      T_ki + 1572864 * CS + 16384 * ((qInst + 3) * (nIO + 1)) + 8192 :=
    le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hCMul T_ki) _)
      hSlackCS) hTotalNIO)
      (by
        have : T_ki + 660000 * CS + 16384 * CS + 896480 * CS + 16384 * ((qInst + 3) * (nIO + 1)) =
            T_ki + 1572864 * CS + 16384 * ((qInst + 3) * (nIO + 1)) := by ring
        rw [this]
        exact Nat.le_add_right _ 8192)
  exact le_trans (le_trans hSum hFin) hParts

/-! ## §4. Branch-Unified Stage Combinators (`flatChainRefuse`, `flatChainStep1`, `flatChainStep2`) -/

private theorem flatChain_mkBoth
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {aIn outIn : Type} [BitCodec aIn] [BitCodec outIn]
    {inLen outLen d d' q1 q2 c1 c2 n1 n2 qd1 qd2 e1 e2 : ℕ}
    {Sem1 : OracleComp (unifSpec + G_in) Bool → OracleComp (unifSpec + G_in) Bool → Prop}
    {Sem2 : OracleComp (unifSpec + G_out) Bool → OracleComp (unifSpec + G_out) Bool → Prop}
    {A1 : PrefixCtx × St → aIn → OracleComp (unifSpec + G_in) Bool}
    {A2 : PrefixCtx × St → outIn → OracleComp (unifSpec + G_out) Bool}
    (N : FlatSessChainNodeGen E G_in ansG_in n_in qPredIn aIn inLen d q1 c1 n1 qd1 e1 Sem1 A1)
    (f : ∀ {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
        spec_out ansOut mode clsP},
      FlatAmbProps E AE →
      FlatSessBranch E AE G_in ansG_in n_in qPredIn aIn inLen d q1 c1 n1 qd1 e1 Sem1 A1 →
      FlatSessBranch E AE G_out ansG_out n_out qPredOut outIn outLen d' q2 c2 n2 qd2 e2 Sem2 A2) :
    Nonempty (FlatSessChainNodeGen E G_out ansG_out n_out qPredOut outIn outLen d' q2 c2 n2 qd2 e2 Sem2 A2) :=
  ⟨⟨fun W_leaf _ _ bChal => f (flatAmbProps_adv E W_leaf bChal) (N.adv W_leaf bChal),
    f (flatAmbProps_coin E) N.coin⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Stage-`0` tight-relocation `refuseCorrB0` node (`extraBits = 1,367,000`). -/
theorem flatChainRefuse
    (N₀ : FlatSessChainNode E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y)) :
    Nonempty (FlatSessChainNodeHonest E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0
      (SessHonestAns (ℓ := ℓ) (sessRefuseCtCap ℓ) w)
      1 q 0 283 1 1367000 (fun y () => refuseCorrB0 (A_sm_ram y))) := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, nIO, nAns, q⟩
  let R_ref := refuseCorrB0Transducer M
  have hrRef : R_ref.r ≤ 256 := by
    dsimp only [R_ref, refuseCorrB0Transducer]
    unfold Session.RefuseCorrB0Compile.rRefuse
    omega
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hnAnsLe : nAns ≤ nIO := by dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hnAnsPos : 1 ≤ nAns := by
    dsimp only [nAns]
    unfold sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack
    omega
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst le_rfl hnAnsLe hnAnsPos hTH_bank hwTH
  have hSlotN : wordsFor w nIO ≤ E.slotW :=
    (hBuf nIO (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
      (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _)))).1
  have hQFit : Fits w q := by
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
    have := E.hq32
    unfold Fits
    omega
  have hQSm : q < immCapC :=
    lt_of_lt_of_le (by have := E.hq32; omega : q < 2 ^ 32) (by unfold immCapC; decide)
  have hDesc : ramProgramBits R_ref.initP + ramProgramBits R_ref.handleP +
      ramProgramBits R_ref.finishP < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB
    unfold OracleRAMTransducer.descBits at h0
    norm_num at h0
    omega
  have hRelocRef := refuseCorrB0Transducer_relocBitsTight_le M hRefB
  have hNEPrim := shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe
  have hJMem : ∀ p ∈ support E.J, p.1 ∈ support oa_ram := fun p hp => by
    rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]
    exact Set.mem_image_of_mem Prod.fst hp
  have hNumC : 5 * 1048576 + 10000 ≤ stageCodeSlack := by norm_num [stageCodeSlack]
  have uI := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.initP
  have uH := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.handleP
  have uF := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.finishP
  have hQMaxW : 258 + (⟨0, 0, 512, 0⟩ : PhaseQSpec).wPrimExtra / 2 ≤ flatHybQWordsMax ℓ qep qInst n := by
    have hP : 3 ≤ (qInst + 3) * (nIO + 1) :=
      Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ nIO + 1)
    unfold flatHybQWordsMax guardQWordsMax
    dsimp only [PhaseQSpec.wPrimExtra, nIO] at hP ⊢
    omega
  let wsRef := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  refine flatChain_mkBoth E N₀ fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 3 < immCapC := fun o =>
      lt_of_lt_of_le (by rw [(B.hMatch o).1]; have := B.hCallers; omega : _ < 2 ^ 32)
        (by unfold immCapC; decide)
    let S_ref := fun o : E.Ctx =>
      refuseCorrB0_step1Spec _ AP.hLiftSupp E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB
        (B.sub o) hSlotN (E.hInitP0_pres o) (B.hAIn o) hQFit hQSm hRefStepB hwRefStep
    let next := fun o : E.Ctx =>
      step1AdvSubTight ⟨0, by decide⟩ G_geom (B.sub o) (hCall o) R_ref hrRef wsRef 0 id
        (.constBits []) .unitAIn q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_ref o)
    have hSim : ∀ p ∈ support E.J, _ := fun p hp =>
      refuseCorrB0_sim_eqOnHonest (P := E.P_args) AP.hSem M hRefB (hCall p.2)
        (S_ref p.2) (E.hBaseAq p.1 (hJMem p hp)) (E.hBaseFit p.1 (hJMem p hp)) (B.hEq p hp ())
    exact
      { hd_le := by decide
        skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by
          change (B.sub E.dfltCtx).numCallers + 3 ≤ 1 + 6 * 1
          rw [(B.hMatch E.dfltCtx).1]
          have := B.hCallers
          omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub,
            step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
          rw [packBits_nil, (B.hMatch E.dfltCtx).2.2.1]
          simp only [List.length_nil]
          have := B.hCodeLen
          omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits,
            stageInCodeLen, passAInCodeLen, R_ref]
          rw [packBits_nil]
          simp only [List.length_nil]
          have := B.hInstr_dflt
          have := B.hInstrBits
          omega
        sub := next
        hMatch := fun o =>
          subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (B.hMatch E.dfltCtx)
            (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_ref E.dfltCtx) (S_ref o))
        hInstr_dflt := le_rfl
        hAIn := fun _ => rfl
        hTime := fun o => by
          have hT0 := B.hTime o
          have hC := B.hCallers
          rw [← (B.hMatch o).1] at hC
          simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0 ⊢
          exact le_trans (refuseStep_time_le_flat G_geom.hw_lo G_geom.hw_hi E.hℓ le_rfl hnAnsLe (by omega))
            (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _) (Nat.le_add_right _ _))
        hPref := fun o q_sub hSub () => by
          dsimp only [next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub, ambEval1]
          exact prefixQB_stage1 (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero (fun _ => nAns)
              R_ref.handleP (stepFuel w R_ref.tStep R_ref.tStepK wsRef.game) wsRef.game wsRef.cAOut)
            (fun p₀ hp₀ => (support_restrictAnsAt_evalRAMPhase_of_halts ((S_ref o).hInit ()).1 p₀ hp₀).2)
            (fun f' s hI gq hqP hgq p hp =>
              support_restrictAnsAt_evalRAMPhase_of_halts ((S_ref o).hStep f' s hI gq hqP hgq).1 p hp)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o () =>
          ambPrimWords_mono (by simp) (by simp)
            (hybStep1_chainWords_restrictAnsAt AP.hLiftWords (S_ref o) le_rfl le_rfl le_rfl hQMaxW
              (B.hAW o) ())
        hQGame := fun p hp () => (hSim p hp).2
        hEq := fun p hp () => (hSim p hp).1 }

/-- Parametric 1-stage tight-relocation `FlatSessChainNodeHonest → FlatSessChainNode` combinator. -/
theorem flatChainStep1
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn) (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map tBudget outInLen : ℕ}
    {R : OracleRAMTransducer}
    (SI : FlatStageIn E j outIn In (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) outInLen)
    (paMode : PassAInMode)
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn aIn paMode.bitLen ansPredIn j.val qF
      c_acc nIOCoeff quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hkIOLe : k_io ≤ 2048) (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 1024)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w (sessionIOBound ℓ qep n) qF qOut c_map tBudget E.P_args.impl R qPredIn qPredOut ansPredIn
      (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (extraBits + c_reloc + 167000)
      (fun y x_out =>
        runAdv E.P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y) (SI.toInY y.1 x_out))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn, _, _, _⟩ := flatChain_bufProps E hBuf hnInBuf
  obtain ⟨hSlotOut, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, _, hFitTotOut, hBufOut, _⟩ := flatChain_bufProps E hBuf hTotOutBuf
  have hPassAFits : PassAFitsProp w E.slotW paMode := by
    cases paMode with
    | unitAIn => trivial
    | slotAIn aLen =>
        obtain ⟨hS, hF, _, _, _⟩ := flatChain_bufProps E hBuf
          (le_trans hPassALe (le_trans (le_trans (by norm_num : 256 ≤ 2 ^ 29 * 3)
            (Nat.mul_le_mul_left _ (by omega))) (Nat.le_add_left _ _)))
        exact ⟨hF, hS⟩
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat (qF := qF) E.hq32 (by omega)
  obtain ⟨hTBank1, hwTime1⟩ := flatStage_timeBank_and_wTime E hqFLe hcMapLe
    (le_trans htBLe (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqInLe)) _) _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkIOLe))) (by decide : 1024 ≤ 2048)))
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen SI.toIn SI.inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut SI.hFits SI.hSmall SI.hSpec SI.hLen4096
      E.hInitP0_pres hPassAFits (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hPaStep : passAInStepBound paMode ≤ 5400 := by
    cases paMode with
    | unitAIn => simp [passAInStepBound]
    | slotAIn aLen =>
        change aLen ≤ 256 at hPassALe
        clear hPow64 hwTime1
        simp [passAInStepBound]
        omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP +
      ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have uI := stageUnitLen2_le_desc E.r_base j hr' R'.initP
  have uH := stageUnitLen2_le_desc E.r_base j hr' R'.handleP
  have uF := stageUnitLen2_le_desc E.r_base j hr' R'.finishP
  have hSC := stage_codeLen_le hProgB'
  have hReloc' : relocTransducer1BitsTight R' ≤ c_reloc := hReloc
  let dNIO := 2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)
  let dQuad := 2 * quad_in + 1
  have hTimeStep : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      2 + stageInStepBound w SI.inMode + stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound paMode + 1 + subT +
        qF * (n_in + 21 * w + stagePhaseCost w subC n_out nAns_out tStep Q_step + 25) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
    intro subC subT hSubC
    have hw192 : w ≤ 192 := G_geom.hw_hi
    have hjLt := j.isLt
    have hInStepLe := SI.hStepLe
    clear hPow64 hwTime1 hTBank1 hQF64 hQFSm hPassAFits hBufOut hFitTotOut hSlotOut hFitIn hSlotIn
      hBuf G_geom hMakeS hStepPred hProgB' uI uH uF hSC hReloc'
    let gGlue := stageGameQueryGlue w subC n_out nAns_out
    have hCI := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tInit) hw192 (by omega) hbI
    have hCS := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tStep) hw192 (by omega) hbS
    have hCF := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tFin) hw192 (by omega) hbF
    have hMulS := flatChain_qF_phase_le (qF := qF) (A := n_in + 21 * w) (G := 25) hCS
    have hGGlueSum : Q_init.qGame * gGlue + qF * (Q_step.qGame * gGlue) + Q_fin.qGame * gGlue ≤
        (4 * (q + 3)) * gGlue :=
      le_trans (show _ = (Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame) * gGlue by ring).le
        (Nat.mul_le_mul_right gGlue (by have := Nat.mul_le_mul hqFLe hQGS; omega))
    have hPGlueSum : 20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
      le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 20000 hQP)
    have hTSum2 : 2 * tInit + qF * (2 * tStep) + 2 * tFin ≤
        131072 * c_map + (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) +
          2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + (2 * k_io) * ((q + 3) * (nIO + 1)) + 2048 :=
      le_trans (by ring : _ = 2 * (tInit + qF * tStep + tFin)).le
        (flatChain_scale_tSum (m := 2) hqFLe (le_trans hTBnd htBLe) (by norm_num) rfl rfl (by norm_num))
    have hWEx36 : 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra ≤
        2304 * c_map + 144 * ((q + 3) * (nIO + 1)) :=
      le_trans (by exact (by ring : _ = _).le) (flatChain_wEx36_le hqFLe hwEx)
    have hChildQ : qF * (n_in + 21 * w + 25 + 20) ≤
        m_in * ((q + 3) * (nIO + 1)) + 2 * 2 ^ 28 * (q + 3) ^ 2 :=
      flatChain_childQ_le (by omega)
        (by dsimp only [nIO] at hnInSplit ⊢; have := Nat.mul_le_mul_left m_in (Nat.le_add_right (sessionIOBound ℓ qep n) 1); omega)
    have hOutQ : (4 * (q + 3)) * gGlue ≤
        (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) + 108 * 2 ^ 28 * (q + 3) ^ 2 :=
      flatChain_outQ_le (k := 4) hw192 (by omega) hnOutSplit hnAnsOutSplit
    have h9 : 9 ≤ (q + 3) ^ 2 :=
      le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
    have hNIOCombine : (2 * k_io) * ((q + 3) * (nIO + 1)) + 144 * ((q + 3) * (nIO + 1)) +
        m_in * ((q + 3) * (nIO + 1)) + (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) =
        dNIO * ((q + 3) * (nIO + 1)) := by dsimp only [dNIO]; ring
    have hQuadCombine : (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 =
        dQuad * (2 ^ 40 * (q + 3) ^ 2) := by dsimp only [dQuad]; ring
    dsimp only [gGlue] at hGGlueSum hOutQ hMulS ⊢
    omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hInCodeLe := SI.hCodeLe
  refine flatChain_mkBoth E N fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 3 < immCapC := fun o => by
      have := (B.hMatch o).1; have := B.hCallers; have := j.isLt; unfold immCapC; omega
    let S_b := fun o : E.Ctx => hMakeS _ AP.hLiftSupp o (B.sub o) (B.hAIn o)
    let next := fun o : E.Ctx =>
      step1AdvSubTight j G_geom (B.sub o) (hCall o) R' hr' ws outInLen (SI.toIn o) SI.inMode paMode
        qF Q_init Q_step Q_fin (S_b o)
    have hSim := fun p (hp : p ∈ support E.J) x_out =>
      step1_sim_eqOnAnsAt_runAdv (P := E.P_args) AP.hSem hNEOut (hCall p.2) (S_b p.2) hStepPred
        htI htS htF hQP hSpec.hQOutSem (B.hQGame p hp) (B.hEq p hp) x_out (SI.hLen4096 p.2 x_out)
    exact
      { hd_le := j.isLt
        skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by
          change (B.sub E.dfltCtx).numCallers + 3 ≤ 1 + 6 * (j.val + 1)
          rw [(B.hMatch E.dfltCtx).1]
          clear hPow64 hwTime1
          have := B.hCallers
          omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub,
            step1CodeLen, step1RawBridgeOff]
          rw [(B.hMatch E.dfltCtx).2.2.1, Nat.add_mul, Nat.one_mul]
          have hCL := B.hCodeLen
          clear * - hCL uI uH uF hSC hInCodeLe hPaCode
          omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step1AdvSubTight, advSubWhere_withTightBits]
          have hD := B.hInstr_dflt
          have hI := B.hInstrBits
          clear * - hD hI hReloc' hInCodeLe hPaCode
          omega
        sub := next
        hMatch := fun o =>
          subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (B.hMatch E.dfltCtx)
            (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_b E.dfltCtx) (S_b o))
        hInstr_dflt := le_rfl
        hAIn := fun _ => rfl
        hTime := fun o =>
          le_trans (hTimeStep _ (B.sub o).timeBudget (by rw [(B.hMatch o).1]; exact B.hCallers))
            (flatChain_timeAcc_step (B.hTime o))
        hPref := fun o q_sub hSub x_out => by
          dsimp only [next, step1AdvSubTight, advSubWhere_withTightBits, step1AdvSub, ambEval1]
          exact prefixQB_stage1 (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero ansG_out
              R'.handleP (stepFuel w R'.tStep R'.tStepK ws.game) ws.game ws.cAOut)
            (fun p₀ hp₀ => (support_restrictAnsAt_evalRAMPhase_of_halts ((S_b o).hInit x_out).1 p₀ hp₀).2)
            (fun f' s hI gq hqP hgq p hp =>
              support_restrictAnsAt_evalRAMPhase_of_halts ((S_b o).hStep f' s hI gq hqP hgq).1 p hp)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o x_out =>
          ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
            (hybStep1_chainWords_restrictAnsAt AP.hLiftWords (S_b o) hbI hbS hbF hqMax (B.hAW o) x_out)
        hQGame := fun p hp x_out => (hSim p hp x_out).2
        hEq := fun p hp x_out => by rw [← SI.hToInEq p hp x_out]; exact (hSim p hp x_out).1 }

/-- Shared-fuel 2-stage tight-relocation `FlatSessChainNode → FlatSessChainNode` combinator. -/
theorem flatChainStep2
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {In : Type} [BitCodec In] (dIn : In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map : ℕ} {R : TwoStageRAMTransducer}
    (SI : FlatStageIn E j Unit In (j.val + 1) (upGQSlot w E.slotW (j.val + 1)) 0)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w (sessionIOBound ℓ qep n)
      qF qOut c_map (sessPhaseTimeMulti ℓ q qF c_map (sessionIOBound ℓ qep n)) E.P_args.impl R
      qPredIn qPredOut (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + 2444) (quadCoeff + 5) (extraBits + c_reloc + 230000)
      (fun y () =>
        runAdv2 E.P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y) (SI.toInY y.1 ()))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn, _, _, _⟩ := flatChain_bufProps E hBuf hnInBuf
  obtain ⟨hSlotAnsIn, _, _, _, _⟩ := flatChain_bufProps E hBuf (flatChain_ansIn_buf hnAnsInSplit)
  obtain ⟨hSlotOut, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, _, hFitTotOut, hBufOut, _⟩ := flatChain_bufProps E hBuf hTotOutBuf
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat (qF := qF) E.hq32 (by omega)
  obtain ⟨hTBank, hwTime⟩ :=
    flatStage_timeBank_and_wTime (tBudget := sessPhaseTimeMulti ℓ q qF c_map nIO) E hqFLe hcMapLe
      (by unfold sessPhaseTimeMulti
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1100 ≤ 2048))))
            (by decide : 1024 ≤ 2048))
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', hMakeS, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessAdv2Spec_to_step2Spec_ctx E.hLawPt hLawOut dIn j G_geom 0 SI.toIn SI.inMode
      hSlotIn hFitIn hAnsInLe hSlotAnsIn hSlotOut hAnsOutLe hFitTotOut hBufOut
      SI.hFits SI.hSmall SI.hSpec SI.hLen4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64)
      hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
      ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have u1 := stageUnitLen2_le_desc E.r_base j hr' R'.initP
  have u2 := stageUnitLen2_le_desc E.r_base j hr' R'.handlePreP
  have u3 := stageUnitLen2_le_desc E.r_base j hr' R'.resumeP
  have u4 := stageUnitLen2_le_desc E.r_base j hr' R'.handlePostP
  have u5 := stageUnitLen2_le_desc E.r_base j hr' R'.chDoneP
  have u6 := stageUnitLen2_le_desc E.r_base j hr' R'.finishP
  have hSC := stage_codeLen_le hProgB'
  have hReloc' : relocTransducer2BitsTight R' ≤ c_reloc := hReloc
  have hTimeStep2 : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      4 + stageInStepBound w SI.inMode + stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound .unitAIn + 1 + subT +
        qF * (n_in + 21 * w + max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
          (stagePhaseCost w subC n_out nAns_out tPost Q_post) + nAns_in + 45) +
        (stagePhaseCost w subC n_out nAns_out tRes Q_res + stagePhaseCost w subC n_out nAns_out tCD Q_cd + 30) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + 2444 * ((q + 3) * (nIO + 1)) +
        5 * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
    intro subC subT hSubC
    have hw192 : w ≤ 192 := G_geom.hw_hi
    have hjLt := j.isLt
    have hInStepLe := SI.hStepLe
    clear hPow64 hwTime hTBank hQF64 hQFSm hBufOut hFitTotOut hSlotOut hSlotAnsIn hFitIn hSlotIn
      hBuf G_geom hMakeS hProgB' u1 u2 u3 u4 u5 u6 hSC hReloc'
    let gGlue := stageGameQueryGlue w subC n_out nAns_out
    have hCI  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tInit) hw192 (by omega) hbI
    have hCPr := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tPre) hw192 (by omega) hbPr
    have hCR  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tRes) hw192 (by omega) hbR
    have hCPo := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tPost) hw192 (by omega) hbPo
    have hCCD := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tCD) hw192 (by omega) hbC
    have hCF  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tFin) hw192 (by omega) hbF
    have hMaxPP : max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
        (stagePhaseCost w subC n_out nAns_out tPost Q_post) ≤
        2 * max tPre tPost + 20000 * (Q_pre.qPrim + Q_post.qPrim) +
          36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra) + 2 * gGlue + 20 := by
      refine max_le ?_ ?_
      · have hG := Nat.mul_le_mul_right gGlue hQGPr; have := Nat.le_max_left tPre tPost; dsimp only [gGlue] at hG ⊢; omega
      · have hG := Nat.mul_le_mul_right gGlue hQGPo; have := Nat.le_max_right tPre tPost; dsimp only [gGlue] at hG ⊢; omega
    have hMPP := flatChain_qF_phase_le (qF := qF) (A := n_in + 21 * w) (G := nAns_in + 45) hMaxPP
    have hGGlueSum : Q_init.qGame * gGlue + qF * (2 * gGlue) + Q_res.qGame * gGlue +
        Q_cd.qGame * gGlue + Q_fin.qGame * gGlue ≤ (6 * (q + 3)) * gGlue :=
      le_trans (show _ = (Q_init.qGame + qF * 2 + Q_res.qGame + Q_cd.qGame + Q_fin.qGame) * gGlue by ring).le
        (Nat.mul_le_mul_right gGlue (by omega))
    have hPGlueSum : 20000 * Q_init.qPrim + qF * (20000 * (Q_pre.qPrim + Q_post.qPrim)) +
        20000 * Q_res.qPrim + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
      le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 20000 hQP)
    have hTSum2 : 2 * tInit + qF * (2 * max tPre tPost) + 2 * tRes + 2 * tCD + 2 * tFin ≤
        131072 * c_map + 4 * (2 ^ 40 * (q + 3) ^ 2) +
          2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 2200 * ((q + 3) * (nIO + 1)) + 2048 :=
      le_trans (by ring : _ = 2 * (tInit + qF * max tPre tPost + tRes + tCD + tFin)).le
        (flatChain_scale_tSum (m := 2) hqFLe (by unfold sessPhaseTimeMulti at hTBnd; exact hTBnd)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hWEx36 : 36 * Q_init.wPrimExtra + qF * (36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra)) +
          36 * Q_res.wPrimExtra + 36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra ≤
        2304 * c_map + 144 * ((q + 3) * (nIO + 1)) :=
      le_trans (by exact (by ring : _ = _).le) (flatChain_wEx36_le hqFLe hwEx)
    have hChildQ : qF * (n_in + 21 * w + (nAns_in + 45) + 20) ≤
        4 * ((q + 3) * (nIO + 1)) + 3 * 2 ^ 28 * (q + 3) ^ 2 :=
      flatChain_childQ_le (by omega) (by dsimp [nIO] at hnInSplit ⊢; omega)
    have hOutQ : (6 * (q + 3)) * gGlue ≤ 96 * ((q + 3) * (nIO + 1)) + 162 * 2 ^ 28 * (q + 3) ^ 2 :=
      flatChain_outQ_le (k := 6) (m_out := 4) (m_ans := 0) hw192 (by omega) hnOutSplit
        (by simpa using hnAnsOutSplit)
    have h9 : 9 ≤ (q + 3) ^ 2 :=
      le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
    have hAssoc : n_in + 21 * w + max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
        (stagePhaseCost w subC n_out nAns_out tPost Q_post) + nAns_in + 45 =
        (n_in + 21 * w) + max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
        (stagePhaseCost w subC n_out nAns_out tPost Q_post) + (nAns_in + 45) := by omega
    rw [hAssoc]
    dsimp only [passAInStepBound, gGlue] at hGGlueSum hOutQ hMPP ⊢
    omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hInCodeLe := SI.hCodeLe
  refine flatChain_mkBoth E N fun AP B => by
    have hCall : ∀ o : E.Ctx, (B.sub o).numCallers + 6 < immCapC := fun o => by
      have := (B.hMatch o).1; have := B.hCallers; have := j.isLt; unfold immCapC; omega
    let S_b := fun o : E.Ctx => hMakeS _ AP.hLiftSupp o (B.sub o) (B.hAIn o)
    let next := fun o : E.Ctx =>
      step2AdvSubSharedTight j G_geom (B.sub o) (hCall o) R' hr' ws 0 (SI.toIn o) SI.inMode .unitAIn
        qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_b o)
    have hSim := fun p (hp : p ∈ support E.J) =>
      step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args) AP.hSem hNEOut (hCall p.2) (S_b p.2)
        htI htPr htR htPo htC htF hQP hSpec.hQOutSem (B.hQGame p hp ()) (B.hEq p hp ()) () (SI.hLen4096 p.2 ())
    exact
      { hd_le := j.isLt
        skel := skelOfAdvSub (next E.dfltCtx)
        hCallers := by
          change (B.sub E.dfltCtx).numCallers + 6 ≤ 1 + 6 * (j.val + 1)
          rw [(B.hMatch E.dfltCtx).1]
          clear hPow64 hwTime
          have := B.hCallers
          omega
        hCodeLen := by
          dsimp only [skelOfAdvSub, next, step2AdvSubSharedTight, advSubWhere_withTightBits,
            step2AdvSubShared, step2AdvSubCore, step2CodeLen, step2RawBridgeOff, passAInCodeLen]
          rw [(B.hMatch E.dfltCtx).2.2.1, Nat.add_mul, Nat.one_mul]
          have hCL := B.hCodeLen
          clear * - hCL u1 u2 u3 u4 u5 u6 hSC hInCodeLe
          omega
        hInstrBits := by
          dsimp only [skelOfAdvSub, next, step2AdvSubSharedTight, advSubWhere_withTightBits, passAInCodeLen]
          have hD := B.hInstr_dflt
          have hI := B.hInstrBits
          clear * - hD hI hReloc' hInCodeLe
          omega
        sub := next
        hMatch := fun o =>
          subMatchesSkel_withTightBits_both (subMatchesSkel_step2Shared_congr (B.hMatch E.dfltCtx)
            (B.hMatch o) (hCall E.dfltCtx) (hCall o) (S_b E.dfltCtx) (S_b o))
        hInstr_dflt := le_rfl
        hAIn := fun _ => rfl
        hTime := fun o => by
          have hT1 := hTimeStep2 (B.sub o).numCallers (B.sub o).timeBudget
            (by rw [(B.hMatch o).1]; exact B.hCallers)
          dsimp only [next, step2AdvSubSharedTight, advSubWhere_withTightBits,
            step2AdvSubShared, step2AdvSubCore, R', tighten2]
          simp only [↓reduceIte]
          exact le_trans hT1 (flatChain_timeAcc_step (B.hTime o))
        hPref := fun o q_sub hSub () => by
          dsimp only [next, step2AdvSubSharedTight, advSubWhere_withTightBits, step2AdvSubShared,
            step2AdvSubCore, ambEval2Shared]
          simp only [↓reduceIte]
          exact prefixQB_stage2
            (resumeP := R'.resumeP) (chDoneP := R'.chDoneP) (finishP := R'.finishP)
            (tRes := R'.tRes) (tCD := R'.tCD) (tFin := R'.tFin)
            (in2Bits := ws.cIn₂.encode ()) (cOut := ws.cOut)
            (InvPre := fun f s => f ≤ qF ∧ InvPre f s)
            (InvPost := fun f s => ∃ fi, f ≤ fi ∧ InvPost fi s)
            (fun oa' fuel snap =>
              ambStage1LoopShared _ w RAMMacros.none R'.handlePreP (stepFuel w R'.tPre R'.tPreK ws.game)
                R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut oa' fuel snap >>=
                fun fr => ambStage2Cont _ R' w RAMMacros.none ws fr.1 fr.2)
            (prefixQB_loop_adv_ops AP.hLiftSupp AP.hLiftZero ansG_out R'.handlePostP
              (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut)
            id
            (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_pure, bind_assoc, pure_bind, ambStage2Cont, ambPostCont])
            (fun _ _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
            (fun hq _ _ _ => by rcases hq with _ | _ <;> simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, prefOut_adv])
            (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_pure, OracleComp.construct_query_bind])
            (fun gq mx fuel' snap => by
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
              congr 1; funext p; rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp only [pure_bind, ambStage2Cont, ambPostCont, prefixQB_loop_adv_ops, id]; rfl)
            (fun p₀ hp₀ => ⟨le_rfl, (support_restrictAnsAt_evalRAMPhase_of_halts ((S_b o).hInit ()).1 p₀ hp₀).2⟩)
            (fun fuel' snap ⟨hFLe, hI⟩ gq hqP hgq p hp => by
              have hP := support_restrictAnsAt_evalRAMPhase_of_halts ((S_b o).hPre fuel' snap hI gq hqP hgq).1 p hp
              rcases hOut : p.1 with _ | ⟨_ | _, rest⟩
              · simp only [hOut] at hP ⊢
                exact ⟨hP.1, by simpa using hP.2.1, Nat.le_of_succ_le hFLe, hP.2.2⟩
              · simp only [hOut] at hP ⊢
                exact ⟨hP.1, hP.2.1, Nat.le_of_succ_le hFLe, hP.2.2⟩
              · simp only [hOut] at hP ⊢
                intro p₂ hp₂
                obtain ⟨h1, h2, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hP.1 p₂ hp₂
                exact ⟨h1, h2, qF, Nat.le_of_succ_le hFLe, h3⟩)
            (fun f' s ⟨fi, hLe, hI'⟩ gq' hqP' hgq' p₃ hp₃ => by
              cases fi with
              | zero => omega
              | succ fi' =>
                  obtain ⟨h1, h2, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
                    ((S_b o).hPost fi' s hI' gq' hqP' hgq').1 p₃ hp₃
                  exact ⟨h1, h2, fi', Nat.le_of_succ_le_succ hLe, h3⟩)
            (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _)
        hAW := fun o () =>
          ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
            (hybStep2Shared_chainWords_restrictAnsAt AP.hLiftWords (S_b o)
              hbI hbPr hbR hbPo hbC hbF hqMax (B.hAW o) ())
        hQGame := fun p hp () => (hSim p hp).2
        hEq := fun p hp () => by rw [← SI.hToInEq p hp ()]; exact (hSim p hp).1 }

/-! ## §5. Leaf Closers (`flatChainCloseAdv`, `flatChainCloseCoin1`, `flatChainCloseCoin2`) -/

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem isQueryBoundP_capInrChal_chal_only_flat {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  induction X using OracleComp.inductionOn generalizing q_chal with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u)) :
              OracleComp _ _) >>= fun r => capInrChal q_chal (mx r))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [liftPred]), fun r => by
          simpa only [show liftPred (clsPredTwoSum 1) (.inl u) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] using ih r q_chal⟩
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl pq))) :
              OracleComp _ _) >>= fun a => capInrChal q_chal (mx a))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun a => by
          simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inl pq)) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] using ih a.1 q_chal⟩
      · cases q_chal with
        | zero => simp [capInrChal]
        | succ q' =>
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
                (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
                ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf))
                  (.inr (.inr wq))) : OracleComp _ _) >>= fun a => capInrChal q' (mx a))) _ _
            rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
            rw [isQueryBoundP_qbind_c]
            exact ⟨Or.inr (Nat.succ_pos q'), fun a => by
              simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inr wq)) = true from rfl,
                ↓reduceIte, Nat.add_sub_cancel] using ih a.1 q'⟩

/-- Top-level guarded tight-relocation oracle-leaf closer (`D_linked ≤ D_base + extraBits + 1407300`). -/
theorem flatChainCloseAdv
    {D_H : ℕ}
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : FlatSessChainNode E W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hLawW : LawfulBitCodec W_leaf.Domain) (hNEW : ShortAnsNonemptyAt W_leaf bChal)
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool, BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hTotWBuf : n_W + nAns_W ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hWCase :
      (q_chal ≤ q + 3 ∧ n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hqChalMax : q_chal ≤ q_chal_max) (hcAccLe : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 16050) (hqdLe : quadCoeff ≤ 72)
    (hDTarget : D_base + extraBits + 1407300 ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w
        (sessionTimeH ℓ qep qInst T_ki n) D_H q_chal_max (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram fun y => A_sem y ()) B_ram := by
  let B := N.adv W_leaf bChal
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotQA1, _, hFitQA, _, hBufQA⟩ := flatChain_bufProps E hBuf hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * E.slotW :=
    le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _, _, _⟩ := flatChain_bufProps E hBuf (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by clear hPow64; have := B.hCallers; have := B.hd_le; omega
  let chainExtraTime := 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
    quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_adv W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_adv_numCallers W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_adv_callerBase W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_adv_instrBits W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_adv_codeLen W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := hFits_qPrim E hcAccLe
  have hq2 : q_chal ≤ 2 * (q + 3) := by
    rcases hWCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
    · exact h1
  have hFitQChal : Fits w q_chal := lt_of_lt_of_le (q_lt_pow64_and_immCapC_flat E.hq32 hq2).1 hPow64
  have hCallersFit : B.skel.numCallers + prol.numCallers + 1 < 2 ^ 64 := by rw [hProlNC]; clear hPow64; omega
  have hProgLenSmall : 1120 + 2 * (B.skel.numCallers + prol.numCallers) + prol.codeLen + B.skel.codeLen < immCapC := by
    simpa only [Nat.add_zero] using flatChain_progLen_lt_immCapC (uSum := 0) (extra := 1120)
      B.hd_le hCallerLe58 hProlNC hProlCL B.hCodeLen E.hCodeLenTotal (Nat.zero_le _) (by decide)
  have hPrefRaw := E.hProl_adv_pref W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
    (fun o => (B.sub o).comp ()) (fun o q_sub hSub => B.hPref o q_sub hSub ())
  have hAWProl0 : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (prol.comp ())) 0 0 :=
    hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred
      (E.hProl_adv_noChain W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  have hAWRaw : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (B.sub o).comp ())) c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]
    exact ambPrimWords_mono (by omega) (by dsimp only [nIO]; omega)
      (ambPrimWords_bind_add hAWProl0 fun o _ => B.hAW o ())
  have hQBPrim := isQueryBoundP_cls0_of_pref_and_chain_gen
    (hybChainOfSum w ℓ Pt W_leaf) (clsPredTwoSum 0) (flatHybPrefPredSum w ℓ Pt W_leaf)
    (fun q => by rcases q with _ | ((_ | _) | _) <;> simp [liftPred, clsPredTwoSum, flatHybPrefPredSum, hybChainOfSum]) hPrefRaw hAWRaw
  have hPrefCap := E.hProl_adv_pref W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime
    (fun o => capInrChal q_chal ((B.sub o).comp ()))
    (fun o q_sub hSub => isQueryBoundP_mono_pred (isQueryBoundP_capInrChal_hyb q_chal _
      (isQueryBoundP_mono_pred (B.hPref o q_sub hSub ()) (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)).1
      (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)
  have hChalCap : IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (prol.comp () >>= fun o => capInrChal q_chal ((B.sub o).comp ())))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) q_chal := by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_zero_left_c (E.hProl_adv_noChal W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime)
      fun o _ => isQueryBoundP_capInrChal_chal_only_flat q_chal _
  have hAWCap : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((B.sub o).comp ()))) c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]
    exact ambPrimWords_mono (by omega) (by dsimp only [nIO]; omega)
      (ambPrimWords_bind_add hAWProl0 fun o _ => hybChainWords_capInrChal q_chal _ (B.hAW o ()))
  let B_exec := 31 * sessionCostSum ℓ qep qInst
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show B_exec ≤ 6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) by dsimp only [B_exec]; omega)
  have hQLenEq : w * (flatHybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [flatHybQWordsMax_add_one]
  let B₀ := 18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n B_exec
  have hGuardB : HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) (isScannedL3Adv ℓ)
      (guardQLenMax w ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((B.sub o).comp ()))) B₀ := by
    have h0 := hybCompGuardBudget_of_chain_pref_chal_adv W_leaf bChal (isScannedL3Adv ℓ) G_geom.hw_lo
      hAWCap (isQueryBoundP_mono_pred hPrefCap (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl) hChalCap
    rw [hQLenEq] at h0
    exact hybCompGuardBudget_mono (flatChain_guardB_le E E.hqInst B.hd_le hcAccLe hq2) h0
  have hSubTime : ∀ o, (B.sub o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (B.hTime o) (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le)
      (E.hProl_adv_subTime W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseAdvSub W_leaf bChal .l3Adv (guardClass0Spec_l3Adv ℓ Pt W_leaf bChal) E.hPtEq E.hkPt G_geom B.hd_le hLawW
      (shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybS0Cap E.hPtLe) hNEW)
      (shortAnsNonemptyAt_mprim_leaf E.hPtLe MP E.hP E.hSpqr hNEW)
      hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA prol B.skel B.sub hProlBase B.hMatch B.hAIn hSubTime
      (E.Q_P_tot + c_acc) q_chal hFitQPrim hFitQChal hCallersFit E.hr_base hEllFit hProgLenSmall hAbortFit
      (E.hProl_adv_noChal W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime) hQBPrim hGuardB
  have hT_le : 8 + prol.totalBudget + (q_chal * topChalStepCost w (B.skel.numCallers + prol.numCallers) n_W nAns_W + 10) +
      B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤ sessionTimeH ℓ qep qInst T_ki n := by
    have hTopChal : q_chal * topChalStepCost w (B.skel.numCallers + prol.numCallers) n_W nAns_W + 10 ≤
        0 * 0 + 1 * (2 ^ 40 * (q + 3) ^ 2) + 0 * 2 ^ 28 * (q + 3) ^ 2 +
          0 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 96 * ((q + 3) * (nIO + 1)) + 10 := by
      have hwNW := twelve_mul_wordsFor_le_flat (L := n_W) G_geom.hw_lo
      have hwQA := twelve_mul_wordsFor_le_flat (L := n_W + nAns_W) G_geom.hw_lo
      have hSC := B.hCallers
      have hd8 := B.hd_le
      unfold topChalStepCost
      rcases hWCase with ⟨hqC, hnW, hnAW⟩ | ⟨hqC, hnW, hnAW⟩
      · have hM := Nat.mul_le_mul hqC (show 90 + 2 * (B.skel.numCallers + prol.numCallers + 1) +
            12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤
            96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3) by rw [hProlNC]; dsimp [nIO] at hnW hnAW ⊢; omega)
        have hR : (q + 3) * (96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3)) ≤
            96 * ((q + 3) * (nIO + 1)) + 2 ^ 40 * (q + 3) ^ 2 :=
          le_trans (by ring : _ = 96 * ((q + 3) * (nIO + 1)) + 25 * 2 ^ 28 * (q + 3) ^ 2).le
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
        omega
      · have hM := Nat.mul_le_mul hqC (show 90 + 2 * (B.skel.numCallers + prol.numCallers + 1) +
            12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤ 2 ^ 23 * (q + 3) by rw [hProlNC]; omega)
        have hR : 2 * (q + 3) * (2 ^ 23 * (q + 3)) ≤ 2 ^ 40 * (q + 3) ^ 2 :=
          le_trans (by ring : _ = 2 ^ 24 * (q + 3) ^ 2).le (Nat.mul_le_mul_right _ (by norm_num))
        omega
    exact flatChainClose_time_le (c_map := 0) (aC := 0) (aQ := 1) (a28 := 0) (aL := 0) (aN := 96) (aConst := 10)
      E.hqInst E.hℓ (by simpa using hcAccLe) (by decide) (by omega) (by omega) (by decide)
      (by have := B.hd_le; omega) (by decide)
      (E.hProl_adv_totalBudget W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime) hTopChal hSlackLe
  have hD_le : natFieldBits E.r_base + prol.instrBitsBound + B.skel.instrBitsBound +
      500 * (515 + 2 * (B.skel.numCallers + prol.numCallers)) + 800 + 1090000 ≤ D_H := by
    have hIB := B.hInstrBits
    have hDescB := E.hDescBase
    rw [hProlNC]
    clear * - hIB hProlIB hDescB hCallerLe58 hDTarget
    linarith
  exact flat_mprimOracleLeaf_close (G_ctx := fun o => capInrChal q_chal ((B.sub o).comp ()))
    E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_adv W_leaf bChal d B.hd_le B.skel.numCallers hCallerLe58 chainExtraTime)
    (fun p hp => (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP) (B.hQGame p hp ())).trans (B.hEq p hp ()))
    (isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    (isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    hTgt hEqG hqChalMax hT_le hQ_le hD_le

/-- Shared coin-closer guard & prologue bundle (`flatChainCloseCoin1`/`2`). -/
private theorem flatChain_coinClose_guard
    (G_geom : BankGeom w E.slotW)
    (j : Fin 8) (cBase : ℕ) (hCallerLe58 : cBase ≤ 58) (chainExtraTime c_acc c_map : ℕ)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (body : E.Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool)
    (hBodyPref : ∀ (o : E.Ctx) (q_sub : ℕ), E.stage2PrefBound o q_sub → ∀ rc,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (body o rc))
        (flatHybPrefPredCoin w ℓ Pt) q_sub)
    (hBodyAW : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (flatHybQWordsMax ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (body o rc))
        (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (sessionIOBound ℓ qep n + 1)))) :
    let prol := E.prol_coin (j.val + 1) j.isLt cBase hCallerLe58 chainExtraTime
    let B₀ := 18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst)
    (26 * ℓ + 20000 < 2 ^ w) ∧
    (∀ o < 15 * bankSz w,
      Fits w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * guardQLenMax w ℓ qep qInst n + 9 * ℓ + 2 ^ 23 + 8))) ∧
    (guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) ≤
      16384 * sessionCostSum ℓ qep qInst + 150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21) ∧
    (∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o => body o rc))
        (fun q' => liftPred (clsPredOne 0) q' = true) (E.Q_P_tot + (c_acc + c_map))) ∧
    (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) (isScannedL3Coin ℓ) (guardQLenMax w ℓ qep qInst n)
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o => body o rc)) B₀) := by
  intro prol B₀
  let nIO := sessionIOBound ℓ qep n
  have hPref : ∀ rc, IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (prol.comp rc >>= fun o => body o rc)) (flatHybPrefPredCoin w ℓ Pt) E.Q_P_tot := fun rc =>
    E.hProl_coin_pref (j.val + 1) j.isLt cBase hCallerLe58 chainExtraTime (fun o => body o rc)
      (fun o q_sub hSub => hBodyPref o q_sub hSub rc) rc
  have hAWCoin : ∀ rc, AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (prol.comp rc >>= fun o => body o rc))
      (c_acc + c_map) (64 * (c_acc + c_map) + 4 * (j.val + 1) * ((q + 3) * (nIO + 1))) := fun rc => by
    rw [simulateQ_bind]
    have hAWProl0 := hybChainWords_zero_coin_of_noChain (qWordsMax := flatHybQWordsMax ℓ qep qInst n)
      (isQueryBoundP_mono_pred (E.hProl_coin_noChain (j.val + 1) j.isLt cBase hCallerLe58 chainExtraTime rc)
        (by rintro (_ | (_ | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
    exact ambPrimWords_mono (Nat.zero_add _).le (Nat.zero_add _).le
      (ambPrimWords_bind_add hAWProl0 fun o _ => hBodyAW o rc)
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show 31 * sessionCostSum ℓ qep qInst ≤ 6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) by omega)
  have hQLenEq : w * (flatHybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [flatHybQWordsMax_add_one]
  refine ⟨hEllFit, hAbortFit, hSlackLe,
    fun rc => isQueryBoundP_cls0_of_pref_and_chain_gen (hybChainOfId w ℓ Pt) (clsPredOne 0) (flatHybPrefPredCoin w ℓ Pt)
      (fun q => by rcases q with _ | (_ | _) <;> simp [liftPred, clsPredOne, flatHybPrefPredCoin, hybChainOfId])
      (hPref rc) (hAWCoin rc), fun rc _ => ?_⟩
  have h0 := hybCompGuardBudget_of_chain_pref_coin (isScannedL3Coin ℓ) G_geom.hw_lo
    (hAWCoin rc) (isQueryBoundP_mono_pred (hPref rc) (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
  rw [hQLenEq] at h0; refine hybCompGuardBudget_mono ?_ h0
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst; have hqInst := E.hqInst; have hj8 := j.isLt
  have hDMul : (4 * (j.val + 1)) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  dsimp only [B₀, guardChainB0, nIO] at hDMul ⊢; clear * - hcAccLe hCSLB hqInst hDMul; omega

/-- Top-level guarded tight-relocation 1-stage PRG distinguisher closer. -/
theorem flatChainCloseCoin1
    {D_H : ℕ}
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ} {R : OracleRAMTransducer}
    (SI : FlatStageIn E j (BitVec 256 × BitVec 256) In j.val (topSlot28 w E.slotW) 512)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc
      nIOCoeff quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn ansPredIn (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1434000 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y) (SI.toInY y.1 rc')) rc =ᵈ
          B_ram rc := by
  let B := N.coin
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn, _, _, _⟩ := flatChain_bufProps E hBuf hnInBuf
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat (qF := qF) E.hq32 (by omega)
  obtain ⟨hTBank1, hwTime1⟩ := flatStage_timeBank_and_wTime (tBudget := sessPhaseTimeStd ℓ q qF c_map nIO) E hqFLe hcMapLe
    (by unfold sessPhaseTimeStd; exact Nat.add_le_add
          (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2048))))
          (by decide : 1024 ≤ 2048))
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom SI.toIn SI.inMode hSlotIn hFitIn SI.hFits SI.hSmall
      SI.hSpec SI.hLen4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by have h1 := B.hCallers; have h2 := j.isLt; clear * - h1 h2; omega
  let chainExtraTime := 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
    quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_coin_numCallers (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_coin_callerBase (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_coin_instrBits (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_coin_codeLen (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := hFits_qPrim E hcAccLe
  have hCallersFit : B.skel.numCallers + prol.numCallers + 3 < 2 ^ 64 := by rw [hProlNC]; clear * - hCallerLe58; omega
  have hCBLe : B.skel.numCallers + prol.numCallers ≤ 50 := by rw [hProlNC]; have h1 := B.hCallers; have h2 := j.isLt; clear * - h1 h2; omega
  have hProgLenSmall : 1120 + 2 * (B.skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + B.skel.codeLen + stageInCodeLen w SI.inMode +
      stageUnitLen E.r_base j hr' R'.initP + stageUnitLen E.r_base j hr' R'.handleP +
      stageUnitLen E.r_base j hr' R'.finishP < immCapC := by
    have uI := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.initP
    have uH := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handleP
    have uF := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.finishP
    have hInCodeLe := SI.hCodeLe
    have hL := flatChain_progLen_lt_immCapC (uSum := stageInCodeLen w SI.inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handleP + stageUnitLen E.r_base j hr' R'.finishP) (extra := 1126)
      (Nat.le_of_lt j.isLt) hCallerLe58 hProlNC hProlCL B.hCodeLen E.hCodeLenTotal
      (by clear * - uI uH uF hProgB' hInCodeLe; omega) (by decide)
    dsimp only [prol]
    clear * - hL
    omega
  obtain ⟨hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_guard E G_geom j B.skel.numCallers hCallerLe58 chainExtraTime c_acc c_map hcAccLe
      (fun o rc => ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (B.sub o).comp (SI.toIn o rc) qF)
      (fun o q_sub hSub rc => by
        dsimp only [ambCoinEval1]
        exact prefixQB_stage1 (prefixQB_loop_coin_ops (Pt := Pt) (w := w) (ℓ := ℓ) R'.handleP
            (stepFuel w R'.tStep R'.tStepK ws.game) ws.game ws.cAOut)
          (fun p₀ hp₀ => support_restrictAnsAt_evalRAMPhase_of_halts (S_c1.hInit o rc).1 p₀ hp₀)
          (fun f' s hI gq hqP hgq p hp =>
            support_restrictAnsAt_evalRAMPhase_of_halts (S_c1.hStep o f' s hI gq hgq hqP).1 p hp)
          (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _))
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin1_chainWords_restrictAnsAt S_c1 hbI hbS hbF hqMax o (B.hAW o ()) rc))
  have hSubTime : ∀ o, (B.sub o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (B.hTime o) (le_trans (by dsimp only [chainExtraTime, nIO]; simp only [Nat.add_assoc]; exact le_rfl)
      (E.hProl_coin_subTime (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin1Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol B.skel B.sub hProlBase B.hMatch B.hAIn hSubTime
      R' hr' ws SI.toIn SI.inMode qF Q_init Q_step Q_fin S_c1 (E.Q_P_tot + (c_acc + c_map))
      hFitQPrim hCallersFit E.hr_base hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  refine flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime)
    (fun p hp rc => by
      rw [← SI.hToInEq p hp rc]
      exact coin1_sim_eq_runCoin (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c1 hStepPred htI htS htF hQP p.2 (B.hEq p hp ()) rc)
    hQPrim hTgt hEqG ?_ hQ_le ?_
  · let cBase := B.skel.numCallers + prol.numCallers
    have hC55 : cBase + 2 ≤ 55 := by dsimp only [cBase]; clear * - hCBLe; omega
    have hStage1 : 1 + stageInStepBound w SI.inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
        coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35 ≤
        218912 * c_map + 24 * (2 ^ 40 * (q + 3) ^ 2) + 22 * 2 ^ 28 * (q + 3) ^ 2 +
          3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 3300 * ((q + 3) * (nIO + 1)) + 33148 := by
      dsimp only [R', tighten1]
      have hInStepLe := SI.hStepLe
      have hCI := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tInit) G_geom.hw_hi hC55 hbI
      have hCS := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tStep) G_geom.hw_hi hC55 hbS
      have hCF := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tFin) G_geom.hw_hi hC55 hbF
      have hMS := flatChain_qF_phase_le (qF := qF) (A := 21 * n_in) (F := 0) (G := 20) (by simpa using hCS)
      have hPSum : 20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
        le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 20000 hQP)
      have hTSum : 3 * tInit + qF * (3 * tStep) + 3 * tFin ≤
          196608 * c_map + 24 * (2 ^ 40 * (q + 3) ^ 2) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1) +
            3072 * ((q + 3) * (nIO + 1)) + 3072 :=
        le_trans (by ring : _ = 3 * (tInit + qF * tStep + tFin)).le
          (flatChain_scale_tSum (m := 3) hqFLe (by unfold sessPhaseTimeStd at hTBnd; exact hTBnd)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      have hWSum : 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra ≤
          2304 * c_map + 144 * ((q + 3) * (nIO + 1)) :=
        le_trans (by exact (by ring : _ = _).le) (flatChain_wEx36_le hqFLe hwEx)
      have hChildQ : qF * (21 * n_in + 20 + 20) ≤ 84 * ((q + 3) * (nIO + 1)) + 22 * 2 ^ 28 * (q + 3) ^ 2 :=
        flatChain_childQ_le (by omega) (by dsimp [nIO] at hnInSplit ⊢; omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hMS
      omega
    exact flatChainClose_time_le (c_map := c_map) (aC := 218912) (aQ := 24) (a28 := 22) (aL := 3)
      (aN := 3300) (aConst := 33148) E.hqInst E.hℓ hcAccLe (by decide) (by omega) (by omega)
      (by decide) (by have := j.isLt; omega) (by decide)
      (E.hProl_coin_totalBudget (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime) hStage1 hSlackLe
  · have hIB := B.hInstrBits
    have hDescB := E.hDescBase
    have hReloc' : relocTransducer1BitsCoinTight R' ≤ c_reloc := hReloc
    have hInCodeLe := SI.hCodeLe
    dsimp only [prol] at hCBLe ⊢
    clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget
    omega

set_option maxRecDepth 4096 in
/-- Top-level guarded tight-relocation 2-stage PRG distinguisher closer. -/
theorem flatChainCloseCoin2
    {D_H : ℕ}
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In] (dIn : (BitVec 256 × BitVec 256) → In) (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ} {R : TwoStageRAMTransducer}
    (SI : FlatStageIn E j (BitVec 256 × BitVec 256) In j.val (topSlot28 w E.slotW) 512)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1478500 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin2 E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y) (SI.toInY y.1 rc')) rc =ᵈ
          B_ram rc := by
  let B := N.coin
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn, _, _, _⟩ := flatChain_bufProps E hBuf hnInBuf
  obtain ⟨hSlotAnsIn, _, hFitAnsIn1, _, _⟩ := flatChain_bufProps E hBuf (flatChain_ansIn_buf hnAnsInSplit)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat (qF := qF) E.hq32 (by omega)
  obtain ⟨hTBank, hwTime⟩ := flatStage_timeBank_and_wTime (tBudget := sessPhaseTimePrg2 ℓ q qF c_map nIO) E hqFLe hcMapLe
    (by unfold sessPhaseTimePrg2; exact Nat.add_le_add
          (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _) _) le_rfl)
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', S_c2, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessCoin2Spec_to_coin2Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom SI.toIn SI.inMode hSlotIn hFitIn hAnsInLe hSlotAnsIn
      hFitAnsIn1 SI.hFits SI.hSmall SI.hSpec SI.hLen4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64)
      hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
      ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hCallerLe58 : B.skel.numCallers ≤ 58 := by have h1 := B.hCallers; have h2 := j.isLt; clear * - h1 h2; omega
  let chainExtraTime := 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
    quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_coin_numCallers (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_coin_callerBase (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_coin_instrBits (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_coin_codeLen (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := hFits_qPrim E hcAccLe
  have hCallersFit : B.skel.numCallers + prol.numCallers + 6 < 2 ^ 64 := by rw [hProlNC]; clear * - hCallerLe58; omega
  have hCBLe : B.skel.numCallers + prol.numCallers ≤ 50 := by rw [hProlNC]; have h1 := B.hCallers; have h2 := j.isLt; clear * - h1 h2; omega
  have hProgLenSmall : 1220 + 2 * (B.skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + B.skel.codeLen + stageInCodeLen w SI.inMode +
      stageUnitLen E.r_base j hr' R'.initP + stageUnitLen E.r_base j hr' R'.handlePreP +
      stageUnitLen E.r_base j hr' R'.resumeP + stageUnitLen E.r_base j hr' R'.handlePostP +
      stageUnitLen E.r_base j hr' R'.chDoneP + stageUnitLen E.r_base j hr' R'.finishP < immCapC := by
    have u1 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.initP
    have u2 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handlePreP
    have u3 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.resumeP
    have u4 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handlePostP
    have u5 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.chDoneP
    have u6 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.finishP
    have hInCodeLe := SI.hCodeLe
    have hL := flatChain_progLen_lt_immCapC (uSum := stageInCodeLen w SI.inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handlePreP + stageUnitLen E.r_base j hr' R'.resumeP +
        stageUnitLen E.r_base j hr' R'.handlePostP + stageUnitLen E.r_base j hr' R'.chDoneP +
        stageUnitLen E.r_base j hr' R'.finishP) (extra := 1232)
      (Nat.le_of_lt j.isLt) hCallerLe58 hProlNC hProlCL B.hCodeLen E.hCodeLenTotal
      (by clear * - u1 u2 u3 u4 u5 u6 hProgB' hInCodeLe; omega) (by decide)
    dsimp only [prol]
    clear * - hL
    omega
  obtain ⟨hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_guard E G_geom j B.skel.numCallers hCallerLe58 chainExtraTime c_acc c_map hcAccLe
      (fun o rc => ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (B.sub o).comp (SI.toIn o rc) qF qF)
      (fun o q_sub hSub rc => by
        dsimp only [ambCoinEval2]
        exact prefixQB_stage2
          (resumeP := R'.resumeP) (chDoneP := R'.chDoneP) (finishP := R'.finishP)
          (tRes := R'.tRes) (tCD := R'.tCD) (tFin := R'.tFin)
          (in2Bits := ws.cIn₂.encode ()) (cOut := ws.cOut)
          (InvPre := InvPre o) (InvPost := InvPost o)
          (fun oa' fuel snap =>
            ambCoinStage1Loop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none R'.handlePreP
              (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut oa' fuel snap >>=
              ambCoinEval2Cont R' (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none ws qF)
          (prefixQB_loop_coin_ops (Pt := Pt) (w := w) (ℓ := ℓ) R'.handlePostP
            (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut)
          (fun _ => qF)
          (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_pure, bind_assoc, pure_bind, ambCoinEval2Cont])
          (fun _ _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
          (fun hq _ _ _ => by rcases hq with _ | _ <;> simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, prefOut_coin, id])
          (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_pure, OracleComp.construct_query_bind])
          (fun gq mx fuel' snap => by
            simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
            congr 1; funext p; rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp only [pure_bind, ambCoinEval2Cont, prefixQB_loop_coin_ops])
          (fun p₀ hp₀ => support_restrictAnsAt_evalRAMPhase_of_halts (S_c2.hInit o rc).1 p₀ hp₀)
          (fun fuel' snap hI gq hqP hgq p hp => by
            have hP := support_restrictAnsAt_evalRAMPhase_of_halts (S_c2.hPre o fuel' snap hI gq hgq hqP).1 p hp
            rcases hOut : p.1 with _ | ⟨_ | _, rest⟩
            · simp only [hOut] at hP ⊢; exact ⟨hP.1, by simpa using hP.2.1, hP.2.2⟩
            · simp only [hOut] at hP ⊢; exact ⟨hP.1, hP.2.1, hP.2.2⟩
            · simp only [hOut] at hP ⊢
              exact fun p₂ hp₂ => support_restrictAnsAt_evalRAMPhase_of_halts hP.1 p₂ hp₂)
          (fun f' s hI' gq' hqP' hgq' p₃ hp₃ =>
            support_restrictAnsAt_evalRAMPhase_of_halts (S_c2.hPost o f' s hI' gq' hgq' hqP').1 p₃ hp₃)
          (fun _ => (B.sub o).hShort _) (fun _ => B.hPref o q_sub hSub _))
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin2_chainWords_restrictAnsAt S_c2 hbI hbPr hbR hbPo hbC hbF hqMax o (B.hAW o ()) rc))
  have hSubTime : ∀ o, (B.sub o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (B.hTime o) (le_trans (by dsimp only [chainExtraTime, nIO]; simp only [Nat.add_assoc]; exact le_rfl)
      (E.hProl_coin_subTime (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin2Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol B.skel B.sub hProlBase B.hMatch B.hAIn hSubTime
      R' hr' ws SI.toIn SI.inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2
      (E.Q_P_tot + (c_acc + c_map)) hFitQPrim hCallersFit E.hr_base hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  refine flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime)
    (fun p hp rc => by
      rw [← SI.hToInEq p hp rc]
      exact coin2_sim_eq_runCoin2 (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c2 htI htPr htR htPo htC htF hQP p.2 (B.hEq p hp ()) rc)
    hQPrim hTgt hEqG ?_ hQ_le ?_
  · let cBase := B.skel.numCallers + prol.numCallers
    have hC55 : cBase + 5 ≤ 55 := by dsimp only [cBase]; clear * - hCBLe; omega
    have hStage2 : 3 + stageInStepBound w SI.inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
        (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
        25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd + coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20 ≤
        218912 * c_map + 6 * (2 ^ 40 * (q + 3) ^ 2) + 54 * 2 ^ 28 * (q + 3) ^ 2 +
          3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 6456 * ((q + 3) * (nIO + 1)) + 36282 := by
      dsimp only [R', tighten2]
      have hInStepLe := SI.hStepLe
      have hCI  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tInit) G_geom.hw_hi hC55 hbI
      have hCPr := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tPre) G_geom.hw_hi hC55 hbPr
      have hCR  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tRes) G_geom.hw_hi hC55 hbR
      have hCPo := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tPost) G_geom.hw_hi hC55 hbPo
      have hCCD := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tCD) G_geom.hw_hi hC55 hbC
      have hCF  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tFin) G_geom.hw_hi hC55 hbF
      have hMPr := flatChain_qF_phase_le (qF := qF) (A := 21 * n_in) (F := 0) (G := 11 * nAns_in + 45) (by simpa using hCPr)
      have hMPo := flatChain_qF_phase_le (qF := qF) (A := 21 * n_in) (F := 0) (G := 20) (by simpa using hCPo)
      have hPSum : 20000 * Q_init.qPrim + qF * (20000 * Q_pre.qPrim) + 20000 * Q_res.qPrim +
            qF * (20000 * Q_post.qPrim) + 20000 * Q_cd.qPrim + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
        le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 20000 hQP)
      have hTSum : 3 * tInit + qF * (3 * tPre) + 3 * tRes + qF * (3 * tPost) + 3 * tCD + 3 * tFin ≤
          196608 * c_map + 6 * (2 ^ 40 * (q + 3) ^ 2) + 3 * 2 ^ 24 * (q + 2) * (ℓ + 1) +
            6144 * ((q + 3) * (nIO + 1)) + 6144 :=
        le_trans (by ring : _ = 3 * (tInit + qF * tPre + tRes + qF * tPost + tCD + tFin)).le
          (flatChain_scale_tSum (m := 3) hqFLe (by unfold sessPhaseTimePrg2 at hTBnd; exact hTBnd)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      have hWSum : 36 * Q_init.wPrimExtra + qF * (36 * Q_pre.wPrimExtra) + 36 * Q_res.wPrimExtra +
            qF * (36 * Q_post.wPrimExtra) + 36 * Q_cd.wPrimExtra + 36 * Q_fin.wPrimExtra ≤
          2304 * c_map + 144 * ((q + 3) * (nIO + 1)) :=
        le_trans (by exact (by ring : _ = _).le) (flatChain_wEx36_le hqFLe hwEx)
      have hChildQ : qF * (42 * n_in + 11 * nAns_in + 105) ≤
          168 * ((q + 3) * (nIO + 1)) + 54 * 2 ^ 28 * (q + 3) ^ 2 :=
        flatChain_childQ_le (by omega) (by dsimp [nIO] at hnInSplit ⊢; omega)
      have hJoin : qF * (21 * n_in + (11 * nAns_in + 45) + 20) + qF * (21 * n_in + 20 + 20) =
          qF * (42 * n_in + 11 * nAns_in + 105) := by ring
      have hAssoc : 21 * n_in + coinPhaseCost w (cBase + 5) tPre Q_pre + 11 * nAns_in + 45 =
          21 * n_in + coinPhaseCost w (cBase + 5) tPre Q_pre + (11 * nAns_in + 45) := by omega
      rw [hAssoc]
      simp only [Nat.mul_zero, Nat.add_zero] at hMPr hMPo
      omega
    exact flatChainClose_time_le (c_map := c_map) (aC := 218912) (aQ := 6) (a28 := 54) (aL := 3)
      (aN := 6456) (aConst := 36282) E.hqInst E.hℓ hcAccLe (by decide) (by omega) (by omega)
      (by decide) (by have := j.isLt; omega) (by decide)
      (E.hProl_coin_totalBudget (j.val + 1) j.isLt B.skel.numCallers hCallerLe58 chainExtraTime) hStage2 hSlackLe
  · have hIB := B.hInstrBits
    have hDescB := E.hDescBase
    have hReloc' : relocTransducer2BitsCoinTight R' ≤ c_reloc := hReloc
    have hInCodeLe := SI.hCodeLe
    dsimp only [prol] at hCBLe ⊢
    clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget
    omega

end WithE

end WithBaseEnv

end FlatChainEngine

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3
