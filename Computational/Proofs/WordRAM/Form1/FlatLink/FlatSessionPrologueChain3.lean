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
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2 -- proof-setup: allow-public-import flatHybPrefPredSum, flatHybPrefPredCoin appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain, ctxSlotAddr appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, capInrChal, topSlot28 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, StageInSmall appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import IsSavedMemBelow, PassAInMode, StageInFits, StageInMode, stageInBits, upGQSlot appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, clsPredOne, clsPredTwoSum, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import sessionChainSlotWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, SessAdv2Spec, SessCoin1Spec, SessCoin2Spec, eqOnHonest appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim -- proof-setup: allow-public-import HybCompGuardBudget, hybTargetMap_adv, hybTargetMap_coin appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbPrimWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Link.TransducerCompose
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import SessHonestAns appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck -- proof-setup: allow-public-import stageCodeSlack appear in public signatures

/-!
# Abstract `FlatSessBaseEnv` & Tight-Relocation `8`-Hop Chain Engine (`FlatSessionPrologueChain3`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 3 of the shared tight-relocation Session chain engine:
* `FlatSessBaseEnv`, `FlatSessChainNodeHonest`, `FlatSessChainNode` (tracking exact accumulated
  tight relocation + glue bits `extraBits`).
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
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum eqOnAnsAt
  natFieldBits ramProgramBits restrictAnsAt specAnsAt unpackWords wordsFor)
open SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  mprim_shortAnsNonempty prefixChainSlot_ext shortAnsNonemptyAt_mprim shortAnsNonemptyAt_mprim_leaf)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQSpec SubMatchesSkel SubSkel
  TopPrologue ambCoinEval1 ambCoinEval2 capInrChal coinPhaseCost isQueryBoundP_mono_pred
  isQueryBoundP_restrictAnsAt shortAnsNonemptyAt_sum skelOfAdvSub topChalStepCost topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  PhaseQSpec StageInSmall Step1Spec ambEval1 ambEval2Shared passAInCodeLen stageGameQueryGlue stageInCodeLen
  stagePhaseCost stagePrimQueryGlue stageUnitLen stageUnitLen2_le_desc step1AdvSub step1CodeLen
  step1RawBridgeOff step2AdvSubCore step2AdvSubShared step2CodeLen step2RawBridgeOff)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode StageInFits
  StageInMode passAInStepBound stageInBits stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum linkRegs packBits_nil wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv simPrimCoin)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PassAFitsProp
  isQueryBoundP_simPrimAdv_inr refuseBounds_sessionChain sessAdv1Spec_to_step1Spec_ctx
  sessAdv2Spec_to_step2Spec_ctx sessionChainGeom_of_widthOK sessionChainSlotWords
  sessionCostSum_ge_quad_and_lin sessionTimeH_ge_parts shortAnsNonemptyAt_of_falseAnsGame
  stageUnitLen_le_two_bits subMatchesSkel_step1_congr subMatchesSkel_step2Shared_congr)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessCoin1Spec SessCoin2Spec coin1_sim_eq_runCoin coin2_sim_eq_runCoin2
  eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP eqOnHonest eqOnHonest_of_eqOnAnsAt
  refuseCorrB0_sim_eqOnHonest refuseCorrB0_step1Spec sessCoin1Spec_to_coin1Spec
  sessCoin2Spec_to_coin2Spec sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimeStd
  sessRefuseCtCap step1_sim_eqOnAnsAt_runAdv step2Shared_sim_eqOnAnsAt_runAdv2 tighten1 tighten2)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybBase HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget shortAnsAt_hybBase_iff
  shortAnsNonemptyAt_hybS0Cap)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (HybCompGuardBudget
  hybAmbLiftWords_adv hybAmbLiftWords_coin hybChainOfId hybChainOfSum hybChainWords_capInrChal
  hybChainWords_zero_coin_of_noChain hybChainWords_zero_of_noChain hybCoin1_chainWords_restrictAnsAt
  hybCoin2_chainWords_restrictAnsAt hybCompGuardBudget_mono
  hybCompGuardBudget_of_chain_pref_chal_adv hybCompGuardBudget_of_chain_pref_coin
  hybGuardCloseAdvSub hybGuard_isQueryBoundP_one hybStep1_chainWords_restrictAnsAt
  hybStep2Shared_chainWords_restrictAnsAt hybTargetMap_adv hybTargetMap_coin
  isQueryBoundP_capInrChal_hyb restrictImpl_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams SessHonestAns
  refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords ambPrimWords_bind_add
  ambPrimWords_mono chainGuard_fits_and_slack_le guardChainB0 guardQLenMax guardQWordsMax)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprim_shortAnsAt_allCap sessPrimAllCapBudget sessPrimImpl_shortAnsAt_allCapBudget
  shortAnsNonemptyAt_sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardClass0Spec GuardKind
  abortOnceCost guardClass0Spec_l3Adv guardClass0Spec_l3Coin isScannedL3Adv isScannedL3Coin)
open Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck (sessProgBitsCap stageCodeSlack
  stage_codeLen_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight
  relocTransducer2BitsTight step1AdvSubTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (step2AdvSubSharedTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  hybGuardCloseCoin1Tight hybGuardCloseCoin2Tight refuseCorrB0Transducer_relocBitsTight_le
  relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2 (
  flatCoin1_prefixQB flatCoin2_prefixQB flatHybAdv_liftSupp flatHybAdv_sem flatHybCoin_liftSupp
  flatHybCoin_sem flatHybPrefPredCoin flatHybPrefPredSum flatHybQWordsMax flatHybQWordsMax_add_one
  flatHybQWordsMax_phase_le flatStep1_prefixQB flatStep2Shared_prefixQB flat_mprimCoinLeaf_close
  flat_mprimOracleLeaf_close isQueryBoundP_bind_zero_left_c
  isQueryBoundP_cls0_of_pref_and_chain_adv_flat isQueryBoundP_cls0_of_pref_and_chain_coin_flat
  isQueryBoundP_flatHybLiftComp_adv_pref_zero isQueryBoundP_flatHybLiftComp_coin_pref_zero
  isQueryBoundP_qbind_c)

/-! ## §3. Abstract `FlatSessBaseEnv` & Tight-Relocation `8`-Hop Chain Combinators -/

section FlatChainEngine

/-- Abstract Bank-`0..3` flat prologue + Stage-2 coroutine environment shared by both Model
composition (`A → R_pref → Session`) and CLI (`A → R_adapt → R_pref → Session`).
Plugs directly into the `Fin 8` Banked Session Chain (Banks `4..11`) with zero changes to
`Fin 8` and tight site-aware description-bit accounting (`D_base + extraBits`). -/
structure FlatSessBaseEnv
    {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {w n qep q qInst T_ki D_base c_pref : ℕ}
    {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St))
    (A_sm_ram : PrefixCtx × St → SessAdv ℓ) where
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
  hBaseFit : ∀ y ∈ support oa_ram,
    MainSecurity.AllGameQueriesFit (sessionIOBound ℓ qep n) (A_sm_ram y)
  r_base : ℕ
  hr_base : r_base + 4096 < immCapC
  Ctx : Type
  ctxOf : Ctx → PrefixCtx
  dfltCtx : Ctx
  initP0 : Ctx → (ℕ → ℕ) → (Fin r_base → ℕ) → Prop
  hInitP0_pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_base → ℕ},
    initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 o m₂ r₂
  hInitP0_ctx : ∀ (o : Ctx) (m : ℕ → ℕ) (r : Fin r_base → ℕ),
    initP0 o m r →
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
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    SubMatchesSkel baseSkel_adv (baseSub_adv W_leaf bChal o)
  hBaseMatch_coin : ∀ o : Ctx, SubMatchesSkel baseSkel_coin (baseSub_coin o)
  hBaseInstrDflt_adv :
    (baseSub_adv (CkaG Pt) ckaAnsBudget dfltCtx).instrBitsBound ≤ baseSkel_adv.instrBitsBound
  hBaseInstrDflt_coin :
    (baseSub_coin dfltCtx).instrBitsBound ≤ baseSkel_coin.instrBitsBound
  hBaseAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).aInLen = 0
  hBaseAIn_coin : ∀ o : Ctx, (baseSub_coin o).aInLen = 0
  baseTime : Ctx → ℕ
  hBaseTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    (baseSub_adv W_leaf bChal o).timeBudget ≤ baseTime o
  hBaseTime_coin : ∀ o : Ctx, (baseSub_coin o).timeBudget ≤ baseTime o
  stage2PrefBound : Ctx → ℕ → Prop
  hBasePref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx) (q_sub : ℕ),
    stage2PrefBound o q_sub →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_adv W_leaf bChal o).comp ()))
      (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBasePref_coin : ∀ (o : Ctx) (q_sub : ℕ),
    stage2PrefBound o q_sub →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_coin o).comp ()))
      (flatHybPrefPredSum w ℓ Pt (SessG ℓ)) q_sub
  hBaseNoChain_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : Ctx),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => sessionGameAnsBound ℓ qep n)))
        ((baseSub_adv W_leaf bChal o).comp ()))
      (fun q' => liftPred (fun d : (HybS0 w ℓ Pt + SessG ℓ).Domain =>
        match d with | .inl (.inr _) => true | _ => false) q' = true) 0
  hBaseNoChain_coin : ∀ (o : Ctx),
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessG ℓ)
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
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_base w
      (sessionChainSlotWords w ℓ q (sessionIOBound ℓ qep n)) d initP0 true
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
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) 0
  hProl_adv_noChain : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime,
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp ()))
      (fun q' => liftPred (fun d' : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d' with | .inl (.inr _) => true | _ => false) q' = true) 0
  hProl_coin_noChain : ∀ d hd callerBase hCB chainExtraTime rc,
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((prol_coin d hd callerBase hCB chainExtraTime).comp rc))
      (fun q' => liftPred (fun d' : (HybS0 w ℓ Pt).Domain =>
        match d' with | .inr _ => true | _ => false) q' = true) 0
  hProl_adv_pref : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) d hd callerBase hCB chainExtraTime
    (K : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (K o))
        (flatHybPrefPredSum w ℓ Pt W_leaf) q_sub) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        ((prol_adv W_leaf bChal d hd callerBase hCB chainExtraTime).comp () >>= K))
      (flatHybPrefPredSum w ℓ Pt W_leaf) Q_P_tot
  hProl_coin_pref : ∀ d hd callerBase hCB chainExtraTime
    (K : Ctx → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool),
    (∀ o q_sub, stage2PrefBound o q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (K o))
        (flatHybPrefPredCoin w ℓ Pt) q_sub) →
    ∀ rc, IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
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
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
        ((baseSub_adv W_leaf bChal p.2).comp ()))
      (A_sm_ram p.1)
  hStage2Eq_coin : ∀ p, p ∈ support J →
    eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessG ℓ))
        ((baseSub_coin p.2).comp ()))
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

theorem FlatSessBaseEnv.geom_bounds
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram) :
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let slotWords := sessionChainSlotWords w ℓ q nIO
    Nonempty (BankGeom w slotWords) ∧
    wordsFor w (nIO + nAns + 2) ≤ slotWords ∧
    Fits w (nIO + nAns + 2) ∧
    wordsFor w 768 ≤ slotWords ∧
    wordsFor w 512 ≤ 2 * slotWords ∧
    1 + wordsFor w 512 ≤ 4 * bankSz w ∧
    nAns ≤ nIO ∧
    1 ≤ nAns := by
  intro nIO nAns slotWords
  obtain ⟨G_geom, _, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hSlotLo : wordsFor w (2 * nIO + 4096) ≤ slotWords :=
    le_trans (wordsFor_mono w (by have : 4096 ≤ 2 ^ 29 * (q + 3) := le_trans (by decide : 4096 ≤ 2 ^ 29 * 3) (Nat.mul_le_mul_left _ (by omega)); omega))
      (Nat.le_add_right _ 16)
  obtain ⟨_, hSlotG, hSlot768, hSlot512, hBank512, hFitTot⟩ := prefixChainSlot_ext E.hWin E.hW hSlotLo
  exact ⟨⟨G_geom⟩, hSlotG, hFitTot, hSlot768, hSlot512, hBank512,
    by dsimp only [nAns, nIO]; unfold sessionIOBound; omega,
    by dsimp only [nAns]; unfold sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega⟩

private theorem FlatSessBaseEnv.hFits_qPrim
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {c_chain : ℕ} (hc : c_chain ≤ 3 * sessionCostSum ℓ qep qInst) :
    Fits w (E.Q_P_tot + c_chain) ∧ E.Q_P_tot + c_chain ≤ c_pref + sessionPrimCap ℓ qep qInst := by
  obtain ⟨G_geom, hTH_bank, _, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hBankLtPow : bankSz w < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_lo; omega)
  exact ⟨by have := E.hQP_le_Tki; unfold Fits; omega,
    by unfold sessionPrimCap; have := E.hQP_le_cPref; omega⟩

/-- Shared structural payload of `FlatSessChainNodeHonest` and `FlatSessChainNode`. -/
structure FlatSessChainNodeCore
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ) where
  hd_le : d ≤ 8
  skel_adv : SubSkel E.r_base
  skel_coin : SubSkel E.r_base
  hCallers_adv : skel_adv.numCallers ≤ 1 + 6 * d
  hCallers_coin : skel_coin.numCallers ≤ 1 + 6 * d
  hCodeLen_adv : skel_adv.codeLen ≤ E.baseCodeLenMax + d * stageCodeSlack
  hCodeLen_coin : skel_coin.codeLen ≤ E.baseCodeLenMax + d * stageCodeSlack
  hInstrBits_adv : skel_adv.instrBitsBound ≤ E.baseInstrBits + extraBits
  hInstrBits_coin : skel_coin.instrBitsBound ≤ E.baseInstrBits + extraBits
  sub_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    AdvSubWhere (G := G) (hybAmbEnv_adv w ℓ Pt W_leaf bChal) ansG n_G qPred aIn E.r_base w E.slotW
      (E.initP0 o) d
  sub_coin : ∀ o : E.Ctx,
    AdvSubWhere (G := G) (hybCoinTopEnv w ℓ Pt).AE ansG n_G qPred aIn E.r_base w E.slotW
      (E.initP0 o) d
  hMatch_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    SubMatchesSkel skel_adv (sub_adv W_leaf bChal o)
  hMatch_coin : ∀ o : E.Ctx, SubMatchesSkel skel_coin (sub_coin o)
  hInstr_adv_dflt : (sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).instrBitsBound ≤ skel_adv.instrBitsBound
  hInstr_coin_dflt : (sub_coin E.dfltCtx).instrBitsBound ≤ skel_coin.instrBitsBound
  hAIn_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).aInLen = outInLen
  hAIn_coin : ∀ o : E.Ctx, (sub_coin o).aInLen = outInLen
  hTime_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx),
    (sub_adv W_leaf bChal o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hTime_coin : ∀ o : E.Ctx,
    (sub_coin o).timeBudget ≤
      E.baseTime o + 154000 * c_acc +
        nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) +
        d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  hPref_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (q_sub : ℕ),
    E.stage2PrefBound o q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_adv W_leaf bChal o).comp a))
        (flatHybPrefPredSum w ℓ Pt G) q_sub
  hPref_coin : ∀ (o : E.Ctx) (q_sub : ℕ),
    E.stage2PrefBound o q_sub →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
          ((sub_coin o).comp a))
        (flatHybPrefPredSum w ℓ Pt G) q_sub
  hAW_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_adv W_leaf bChal o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hAW_coin : ∀ (o : E.Ctx) (a : aIn),
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG))
        ((sub_coin o).comp a))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (sessionIOBound ℓ qep n + 1)))
  hQGame_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_adv W_leaf bChal p.2).comp a)))
        (fun q' => q'.isRight = true) q_game
  hQGame_coin : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G) ansG)
          (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
            ((sub_coin p.2).comp a)))
        (fun q' => q'.isRight = true) q_game

/-- Inductive tight-relocation flat chain node at depth `d ≤ 8` with `eqOnHonest` semantic
agreement and exact accumulated tight stage bits `extraBits`. -/
structure FlatSessChainNodeHonest
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    (d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool)
    extends FlatSessChainNodeCore E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff
      quadCoeff extraBits where
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_adv W_leaf bChal p.2).comp a))
        (A_sem p.1 a)
  hEq_coin : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      eqOnHonest G ansG ansPred
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_coin p.2).comp a))
        (A_sem p.1 a)

/-- Inductive tight-relocation flat chain node at depth `d ≤ 8` with full `eqOnAnsAt` semantic
agreement and exact accumulated tight stage bits `extraBits`. -/
structure FlatSessChainNode
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (outInLen : ℕ)
    (d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ)
    (A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool)
    extends FlatSessChainNodeCore E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff
      quadCoeff extraBits where
  hEq_adv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_adv W_leaf bChal p.2).comp a))
        (A_sem p.1 a)
  hEq_coin : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J →
    ∀ a : aIn,
      eqOnAnsAt (spec := G) ansG
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) G)
          ((sub_coin p.2).comp a))
        (A_sem p.1 a)

@[expose] def FlatSessChainNode.toHonest
    {E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {outInLen d q_game c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (ansPred : (gq : G.Domain) → G.Range gq → Prop) :
    FlatSessChainNodeHonest E G ansG n_G qPred aIn outInLen ansPred d q_game c_acc nIOCoeff
      quadCoeff extraBits A_sem :=
  { toFlatSessChainNodeCore := N.toFlatSessChainNodeCore
    hEq_adv := fun W_leaf _ _ bChal p hp a => eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_adv W_leaf bChal p hp a)
    hEq_coin := fun p hp a => eqOnHonest_of_eqOnAnsAt ansPred (N.hEq_coin p hp a) }

@[expose] def FlatSessChainNode.mono
    {E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn]
    {outInLen d q_game c_acc c_acc' nIOCoeff nIOCoeff' quadCoeff quadCoeff' extraBits extraBits' : ℕ}
    {A_sem : PrefixCtx × St → aIn → OracleComp (unifSpec + G) Bool}
    (N : FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hc : c_acc ≤ c_acc') (hn : nIOCoeff ≤ nIOCoeff') (hqd : quadCoeff ≤ quadCoeff')
    (he : extraBits ≤ extraBits') :
    FlatSessChainNode E G ansG n_G qPred aIn outInLen d q_game c_acc' nIOCoeff' quadCoeff'
      extraBits' A_sem :=
  have hTMono : ∀ {t baseT : ℕ},
      t ≤ baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
          quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) →
      t ≤ baseT + 154000 * c_acc' + nIOCoeff' * ((q + 3) * (sessionIOBound ℓ qep n + 1)) +
          quadCoeff' * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by
    intro t baseT h0
    have := Nat.mul_le_mul_left 154000 hc
    have := Nat.mul_le_mul_right ((q + 3) * (sessionIOBound ℓ qep n + 1)) hn
    have := Nat.mul_le_mul_right (2 ^ 40 * (q + 3) ^ 2) hqd; omega
  { N with
    hInstrBits_adv := le_trans N.hInstrBits_adv (Nat.add_le_add_left he _)
    hInstrBits_coin := le_trans N.hInstrBits_coin (Nat.add_le_add_left he _)
    hTime_adv := fun W_leaf _ _ bChal o => hTMono (N.hTime_adv W_leaf bChal o)
    hTime_coin := fun o => hTMono (N.hTime_coin o)
    hAW_adv := fun W_leaf _ _ bChal o a =>
      ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _)
        (N.hAW_adv W_leaf bChal o a)
    hAW_coin := fun o a =>
      ambPrimWords_mono hc (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hc) _)
        (N.hAW_coin o a) }

theorem flatChainBase_qGame
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {p : (PrefixCtx × St) × E.Ctx} (hp : p ∈ support E.J)
    {C : OracleComp (unifSpec + SessG ℓ) Bool}
    (hEq : eqOnAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) C (A_sm_ram p.1)) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)) C)
      (fun q' => q'.isRight = true) q := by
  unfold eqOnAnsAt at hEq; rw [hEq]
  have hy : p.1 ∈ support oa_ram := by
    rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]; exact Set.mem_image_of_mem Prod.fst hp
  exact isQueryBoundP_mono_pred (isQueryBoundP_restrictAnsAt (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => true)
    (isQueryBoundP_mono_pred (E.hBaseAq p.1 hy) (by rintro (_ | _) h <;> exact h) le_rfl))
    (by rintro (_ | _) h <;> exact h) le_rfl

/-- Base `d = 0` `FlatSessChainNode` (`extraBits = 0`). -/
@[expose] noncomputable def flatChainBase
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram) :
    FlatSessChainNode E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y) where
  hd_le := Nat.zero_le _
  skel_adv := E.baseSkel_adv
  skel_coin := E.baseSkel_coin
  hCallers_adv := E.hBaseCallers_adv
  hCallers_coin := E.hBaseCallers_coin
  hCodeLen_adv := by simpa using E.hBaseCodeLen_adv
  hCodeLen_coin := by simpa using E.hBaseCodeLen_coin
  hInstrBits_adv := by simpa using E.hBaseInstr_adv
  hInstrBits_coin := by simpa using E.hBaseInstr_coin
  sub_adv := fun W_leaf _ _ bChal o => E.baseSub_adv W_leaf bChal o
  sub_coin := E.baseSub_coin
  hMatch_adv := fun W_leaf _ _ bChal o => E.hBaseMatch_adv W_leaf bChal o
  hMatch_coin := E.hBaseMatch_coin
  hInstr_adv_dflt := E.hBaseInstrDflt_adv
  hInstr_coin_dflt := E.hBaseInstrDflt_coin
  hAIn_adv := fun W_leaf _ _ bChal o => E.hBaseAIn_adv W_leaf bChal o
  hAIn_coin := E.hBaseAIn_coin
  hTime_adv := fun W_leaf _ _ bChal o => by simpa using E.hBaseTime_adv W_leaf bChal o
  hTime_coin := fun o => by simpa using E.hBaseTime_coin o
  hPref_adv := fun W_leaf _ _ bChal o q_sub hQ () => E.hBasePref_adv W_leaf bChal o q_sub hQ
  hPref_coin := fun o q_sub hQ () => E.hBasePref_coin o q_sub hQ
  hAW_adv := fun W_leaf _ _ bChal o () => by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred (E.hBaseNoChain_adv W_leaf bChal o)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  hAW_coin := fun o () => by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred (E.hBaseNoChain_coin o)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  hQGame_adv := fun W_leaf _ _ bChal p hp () => flatChainBase_qGame E hp (E.hStage2Eq_adv W_leaf bChal p hp)
  hQGame_coin := fun p hp () => flatChainBase_qGame E hp (E.hStage2Eq_coin p hp)
  hEq_adv := fun W_leaf _ _ bChal p hp () => E.hStage2Eq_adv W_leaf bChal p hp
  hEq_coin := fun p hp () => E.hStage2Eq_coin p hp

private theorem q_lt_pow64_and_immCapC_flat {q qF : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqF : qF ≤ 2 * (q + 3)) :
    qF < 2 ^ 64 ∧ qF < immCapC := by
  unfold immCapC; exact ⟨by omega, by omega⟩

private theorem le_bufBound_of_le_768_flat {a ℓ q nIO : ℕ} (ha : a ≤ 768) :
    a ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) :=
  le_trans ha (le_trans (le_trans (by norm_num : 768 ≤ 2 ^ 29 * 3) (Nat.mul_le_mul_left _ (by omega)))
    (Nat.le_add_left _ _))

private theorem twelve_mul_wordsFor_le_flat {w L : ℕ} (hw : 64 ≤ w) :
    12 * wordsFor w L ≤ L + 12 := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have h1 : (L + w - 1) / w ≤ L / 64 + 1 := by
    rcases L with _ | L'
    · rw [Nat.zero_add]; have : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega); omega
    · rw [show L' + 1 + w - 1 = L' + w by omega, Nat.add_div_right L' (by omega)]
      exact Nat.add_le_add_right (le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left hw (by decide))) 1
  omega

private theorem passAFits_of_le_256_flat {w slotWords : ℕ} (paMode : PassAInMode)
    (hLe : paMode.bitLen ≤ 256)
    (hSlot : ∀ a ≤ 256, Fits w a ∧ wordsFor w a ≤ slotWords) :
    PassAFitsProp w slotWords paMode := by
  cases paMode with | unitAIn => trivial | slotAIn aLen => exact hSlot aLen hLe

private theorem refuseStep_time_le_flat {w ℓ qep q n n_red nAns_sess subC subT : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hnR : n_red ≤ sessionIOBound ℓ qep n) (hnA : nAns_sess ≤ sessionIOBound ℓ qep n) (hSubC : subC ≤ 1) :
    2 + stageInStepBound w (.constBits []) +
      stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ +
      passAInStepBound .unitAIn + 1 + subT +
      q * (n_red + 21 * w +
        stagePhaseCost w subC n_red nAns_sess
          (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget ⟨0, 1, 512, 0⟩ + 25) +
      (stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
    subT + 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) := by
  have hCtCap : sessRefuseCtCap ℓ < 268435456 := by
    unfold sessRefuseCtCap; have : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
    have h27 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [h27]; omega
  have hWFCt : wordsFor w (sessRefuseCtCap ℓ) ≤ 4194304 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have hPhS_gen : ∀ T₀ : ℕ, stagePhaseCost w subC n_red nAns_sess T₀ ⟨0, 1, 512, 0⟩ =
      2 * T₀ + (4 * n_red + 22 * nAns_sess + 46 * w + 2 * (subC + 6) + 200) + 20 := fun T₀ => by
    unfold stagePhaseCost stageGameQueryGlue; simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
  have hPh16 : stagePhaseCost w subC n_red nAns_sess 16 ⟨0, 0, 512, 0⟩ = 52 := by
    unfold stagePhaseCost; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  have hIn : stageInStepBound w (.constBits []) = 4 := by dsimp only [stageInStepBound]; rw [packBits_nil]; rfl
  have hStepEq : (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget =
      64 * (n_red + nAns_sess) + 32 * sessRefuseCtCap ℓ +
        q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) + 512 := rfl
  have hqW : q * (64 + 8 * wordsFor w (sessRefuseCtCap ℓ)) ≤ 33554500 * q := by
    rw [Nat.mul_comm 33554500]; exact Nat.mul_le_mul_left q (by omega)
  have hMul := Nat.mul_le_mul_left q (show n_red + 21 * w +
      stagePhaseCost w subC n_red nAns_sess
        (RefuseParams.mk (sessRefuseCtCap ℓ) w n_red nAns_sess q).stepBudget ⟨0, 1, 512, 0⟩ + 25 ≤
      283 * (sessionIOBound ℓ qep n + 1) + 68719476736 * (q + 3) by rw [hPhS_gen, hStepEq]; omega)
  have hDist : q * (283 * (sessionIOBound ℓ qep n + 1) + 68719476736 * (q + 3)) =
      283 * (q * (sessionIOBound ℓ qep n + 1)) + 68719476736 * (q * (q + 3)) := by ring
  rw [hDist] at hMul
  have hQ1 : 283 * (q * (sessionIOBound ℓ qep n + 1)) ≤ 283 * ((q + 3) * (sessionIOBound ℓ qep n + 1)) :=
    Nat.mul_le_mul_left 283 (Nat.mul_le_mul_right _ (by omega))
  have hq2 : q * (q + 3) ≤ (q + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h9 : 9 ≤ (q + 3) ^ 2 := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
  have hQ2 : 68719476736 * (q * (q + 3)) + 151 ≤ 1 * (2 ^ 40 * (q + 3) ^ 2) := by
    calc 68719476736 * (q * (q + 3)) + 151 ≤ 68719476736 * (q + 3) ^ 2 + 21 * (q + 3) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hq2) (by omega)
      _ = (68719476736 + 21) * (q + 3) ^ 2 := by ring
      _ ≤ (1 * 2 ^ 40) * (q + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 1 * (2 ^ 40 * (q + 3) ^ 2) := by ring
  rw [hIn, show passAInStepBound .unitAIn = 0 from rfl, hPh16]; omega

private theorem flatStage_timeBank_and_wTime
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {qF c_map tBudget : ℕ} (hqF : qF ≤ q + 2) (hcMap : c_map ≤ sessionCostSum ℓ qep qInst)
    (htB : tBudget ≤ 65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
      2048 * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 2048) :
    tBudget ≤ bankSz w ∧ w * tBudget < 2 ^ w := by
  obtain ⟨_, hTH_bank, hwTH, _⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hqInst := E.hqInst; have hℓ1 : ℓ < 1000000 := by norm_num at *; exact E.hℓ
  clear E
  generalize sessionIOBound ℓ qep n = nIO0 at htB hParts
  generalize sessionTimeH ℓ qep qInst T_ki n = T_H0 at hTH_bank hwTH hParts
  generalize sessionCostSum ℓ qep qInst = C_S at hcMap hParts hCSLB
  have hQuadEll : 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * C_S := by
    have h1 : 8 * 2 ^ 40 * (q + 3) ^ 2 ≤ 100000 * (102405120 * (qInst + 3) ^ 2) :=
      calc _ ≤ (8 * 2 ^ 40) * (qInst + 3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ (100000 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    have h2 : 2 ^ 24 * (q + 2) * (ℓ + 1) ≤ 100000 * (323989504 * (qInst + 3)) :=
      calc _ = (2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
        _ ≤ 16777216000000 * (qInst + 3) :=
          Nat.mul_le_mul (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hℓ1)) (by norm_num)) (by omega)
        _ ≤ (100000 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact le_trans (Nat.add_le_add h1 h2) (le_trans (by ring : _ = _).le (Nat.mul_le_mul_left 100000 hCSLB))
  have hIO : 2048 * (qF + 1) * (nIO0 + 1) ≤ 16384 * ((qInst + 3) * (nIO0 + 1)) := by
    rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 2048 (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by decide))
  have hLeTH : tBudget ≤ T_H0 := by omega
  exact ⟨le_trans hLeTH (Nat.le_of_lt hTH_bank), lt_of_le_of_lt (Nat.mul_le_mul_left w hLeTH) hwTH⟩

private theorem subMatchesSkel_withTightBits_both {ιP ιA ιG ιOut₁ ιOut₂ : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out₁ : OracleSpec ιOut₁} {spec_out₂ : OracleSpec ιOut₂}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out₁.Domain] [BitCodec (Σ q : spec_out₁.Domain, spec_out₁.Range q)]
    [BitCodec spec_out₂.Domain] [BitCodec (Σ q : spec_out₂.Domain, spec_out₂.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut₁ : spec_out₁.Domain → ℕ} {ansOut₂ : spec_out₂.Domain → ℕ}
    {mode₁ mode₂ : CapMode}
    {clsP₁ : Fin 4 → spec_out₁.Domain → Bool} {clsP₂ : Fin 4 → spec_out₂.Domain → Bool}
    {AE₁ : AmbEnv Prim bPrim Prim_amb bAmb spec_out₁ ansOut₁ mode₁ clsP₁}
    {AE₂ : AmbEnv Prim bPrim Prim_amb bAmb spec_out₂ ansOut₂ mode₂ clsP₂}
    {ansG : G.Domain → ℕ} {n_in : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP₁ initP₂ : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {d : ℕ}
    {sub₁ : AdvSubWhere AE₁ ansG n_in qPred aIn r_A w slotWords initP₁ d}
    {sub₂ : AdvSubWhere AE₂ ansG n_in qPred aIn r_A w slotWords initP₂ d}
    {b₁ b₂ : ℕ} {hb₁ hb₂} (h : SubMatchesSkel (skelOfAdvSub sub₁) sub₂) :
    SubMatchesSkel
      (skelOfAdvSub (Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.advSubWhere_withTightBits sub₁ b₁ hb₁))
      (Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.advSubWhere_withTightBits sub₂ b₂ hb₂) := h

private theorem flatChain_stagePhaseCost_le {w subC n_out nAns_out T₀ : ℕ} {qs : PhaseQSpec}
    (hw : w ≤ 192) (hSubC : subC ≤ 49) (hb : qs.bPrimWords ≤ 512) :
    stagePhaseCost w subC n_out nAns_out T₀ qs ≤
      2 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra +
        qs.qGame * stageGameQueryGlue w subC n_out nAns_out + 20 := by
  unfold stagePhaseCost
  have := Nat.mul_le_mul_left qs.qPrim (show stagePrimQueryGlue w subC qs.bPrimWords ≤ 20000 by unfold stagePrimQueryGlue; omega)
  omega

private theorem flatChain_coinPhaseCost_le {w c T₀ : ℕ} {qs : CoinPhaseQSpec}
    (hw : w ≤ 192) (hc : c ≤ 55) (hb : qs.bPrimWords ≤ 512) :
    coinPhaseCost w c T₀ qs ≤ 3 * T₀ + 20000 * qs.qPrim + 36 * qs.wPrimExtra + 20 := by
  unfold coinPhaseCost
  have := Nat.mul_le_mul_left qs.qPrim (show 36 * qs.bPrimWords + 2 * w + 2 * (c + 1) + 200 ≤ 20000 by omega)
  omega

private theorem flatChain_timeAcc_step
    {baseT subT c_acc c_map nIOCoeff dNIO quadCoeff dQuad j q nIO ℓ : ℕ}
    (hT0 : subT ≤ baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) :
    subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
      dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
    baseT + 154000 * (c_acc + c_map) + (nIOCoeff + dNIO) * ((q + 3) * (nIO + 1)) +
      (quadCoeff + dQuad) * (2 ^ 40 * (q + 3) ^ 2) + (j + 1) * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by
  have : (baseT + 154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
        quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
        154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) =
      baseT + 154000 * (c_acc + c_map) + (nIOCoeff + dNIO) * ((q + 3) * (nIO + 1)) +
        (quadCoeff + dQuad) * (2 ^ 40 * (q + 3) ^ 2) + (j + 1) * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by ring
  omega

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
  have : 64 * c_acc + 4 * j * ((q + 3) * (nIO + 1)) + (64 * c_map + 4 * ((q + 3) * (nIO + 1))) =
      64 * (c_acc + c_map) + 4 * (j + 1) * ((q + 3) * (nIO + 1)) := by ring
  omega

private theorem flatChain_wEx36_le {qF q nIO c_map wEx : ℕ} (hqF : qF ≤ q + 2)
    (hwEx : wEx ≤ 64 * c_map + 4 * (qF + 1) * (nIO + 1)) :
    36 * wEx ≤ 2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by
  have h1 : (qF + 1) * (nIO + 1) ≤ (q + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  calc 36 * wEx ≤ 36 * (64 * c_map + 4 * ((qF + 1) * (nIO + 1))) := by
        rw [← Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 36 hwEx
    _ ≤ 36 * (64 * c_map + 4 * ((q + 3) * (nIO + 1))) := by gcongr
    _ = 2304 * c_map + 144 * ((q + 3) * (nIO + 1)) := by ring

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

private theorem flatChain_progLen_lt_immCapC {c0 pC pL cL baseMax prolMax d uSum extra : ℕ}
    (hd : d ≤ 8) (hc0 : c0 ≤ 58) (hpC : pC = 1) (hpL : pL ≤ prolMax)
    (hcL : cL ≤ baseMax + d * stageCodeSlack) (hTot : prolMax + baseMax < 3 * 2 ^ 193)
    (hu : uSum ≤ 5 * sessProgBitsCap + 40000) (hEx : extra ≤ 2000) :
    extra + 2 * (c0 + pC) + pL + cL + uSum < immCapC := by
  have hd8 : d * stageCodeSlack ≤ 8 * stageCodeSlack := Nat.mul_le_mul_right _ hd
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
  let nIO := sessionIOBound ℓ qep n; let CS := sessionCostSum ℓ qep qInst
  have hParts := sessionTimeH_ge_parts ℓ qep qInst T_ki n
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst
  have hQ2Le : (q + 3) ^ 2 ≤ (qInst + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQM_nIO : (q + 3) * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  have hProlQ : q * (84 * (nIO + 1) + 1600) ≤ 84 * ((q + 3) * (nIO + 1)) + 1600 * (q + 3) ^ 2 :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right q 3)
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1600 (by omega : 0 < q + 3)) _)) (by ring : _ = _).le
  have hCMul : 154000 * c_acc + aC * c_map ≤ 660000 * CS := by
    calc _ ≤ 220000 * (c_acc + c_map) := by
            rw [Nat.mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_right _ haC)
      _ ≤ 220000 * (3 * CS) := Nat.mul_le_mul_left _ hcAcc
      _ = 660000 * CS := by ring
  have hTotalNIO : (nIOCoeff + aN + 84) * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1)) ≤
      16384 * ((qInst + 3) * (nIO + 1)) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul hnIO hQM_nIO) _) (by ring : _ = _).le
  have h9 : 9 ≤ (qInst + 3) ^ 2 := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
  have hQPart : (quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 +
      1600 * (q + 3) ^ 2 + (8 + 1000 + aConst + 2 ^ 21) ≤ 896480 * (102405120 * (qInst + 3) ^ 2) := by
    have hC2 : 8 + 1000 + aConst + 2 ^ 21 ≤ 300000 * (qInst + 3) ^ 2 := by
      have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
      exact le_trans (by clear * - haConst h21; omega : 8 + 1000 + aConst + 2 ^ 21 ≤ 300000 * 9)
        (Nat.mul_le_mul_left 300000 h9)
    have hQT : (quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 ≤
        (73 * 2 ^ 40 + 64 * 2 ^ 28 + 1600) * (qInst + 3) ^ 2 :=
      calc _ ≤ 73 * (2 ^ 40 * (q + 3) ^ 2) + 64 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 := by gcongr
        _ = (73 * 2 ^ 40 + 64 * 2 ^ 28 + 1600) * (q + 3) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hQ2Le
    calc _ ≤ (73 * 2 ^ 40 + 64 * 2 ^ 28 + 301600) * (qInst + 3) ^ 2 :=
          le_trans (Nat.add_le_add hQT hC2) (by ring : _ = _).le
      _ ≤ (896480 * 102405120) * (qInst + 3) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  have hLPart : d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + aL * 2 ^ 24 * (q + 2) * (ℓ + 1) ≤
      896480 * (323989504 * (qInst + 3)) :=
    calc _ = ((2 * d + aL) * 2 ^ 24 * (ℓ + 1)) * (q + 2) := by ring
      _ ≤ 285212672000000 * (qInst + 3) :=
        Nat.mul_le_mul (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hEll) (Nat.succ_le_of_lt hℓ)) (by norm_num)) (by omega)
      _ ≤ (896480 * 323989504) * (qInst + 3) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  have hSlackCS : _ ≤ 896480 * CS :=
    le_trans (Nat.add_le_add hQPart hLPart) (le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left _ hCSLB))
  have hPTB' := le_trans hPTB (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hProlQ _) _) _)
  have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hPTB' 8) hStage) hSlackLe
  have hSum : 8 + prolTB + stageCost + (18 * Q_P_tot + guardChainB0 ℓ qep qInst n (31 * CS)) +
      abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤
      T_ki + (154000 * c_acc + aC * c_map) + 16384 * CS +
        ((quadCoeff + aQ) * (2 ^ 40 * (q + 3) ^ 2) + a28 * 2 ^ 28 * (q + 3) ^ 2 + 1600 * (q + 3) ^ 2 +
          (8 + 1000 + aConst + 2 ^ 21) + (d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) + aL * 2 ^ 24 * (q + 2) * (ℓ + 1))) +
        ((nIOCoeff + aN + 84) * ((q + 3) * (nIO + 1)) + 150 * ((qInst + 3) * (nIO + 1))) := by
    have hL : 8 + prolTB + stageCost + (18 * Q_P_tot + guardChainB0 ℓ qep qInst n (31 * CS)) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 =
        8 + (prolTB + 18 * Q_P_tot + 16) + stageCost +
          (guardChainB0 ℓ qep qInst n (31 * CS) + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n)) := by ring
    rw [hL]; exact le_trans h1 (by ring : _ = _).le
  have hFin : T_ki + (154000 * c_acc + aC * c_map) + 16384 * CS + _ + _ ≤
      T_ki + 1572864 * CS + 16384 * ((qInst + 3) * (nIO + 1)) + 8192 :=
    le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hCMul T_ki) _) hSlackCS) hTotalNIO)
      (by have : T_ki + 660000 * CS + 16384 * CS + 896480 * CS + 16384 * ((qInst + 3) * (nIO + 1)) =
            T_ki + 1572864 * CS + 16384 * ((qInst + 3) * (nIO + 1)) := by ring
          rw [this]; exact Nat.le_add_right _ 8192)
  exact le_trans (le_trans hSum hFin) hParts

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Stage-`0` tight-relocation `refuseCorrB0` node (`extraBits = 1,367,000`). -/
theorem flatChainRefuse
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    (N₀ : FlatSessChainNode E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0 0 q 0 0 0 0 (fun y () => A_sm_ram y)) :
    Nonempty (FlatSessChainNodeHonest E (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n)
      (sessionIOBound ℓ qep n) (fun _ => True) Unit 0
      (SessHonestAns (ℓ := ℓ) (sessRefuseCtCap ℓ) w)
      1 q 0 283 1 1367000 (fun y () => refuseCorrB0 (A_sm_ram y))) := by
  let nIO := sessionIOBound ℓ qep n; let nAns := sessionGameAnsBound ℓ qep n
  let M : RefuseParams := ⟨sessRefuseCtCap ℓ, w, nIO, nAns, q⟩
  let R_ref := refuseCorrB0Transducer M; have hrRef : R_ref.r ≤ 256 := by dsimp only [R_ref, refuseCorrB0Transducer]; unfold Session.RefuseCorrB0Compile.rRefuse; omega
  obtain ⟨G_geom, hTH_bank, hwTH, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hnAnsLe : nAns ≤ nIO := E.geom_bounds.2.2.2.2.2.2.1
  have hnAnsPos : 1 ≤ nAns := E.geom_bounds.2.2.2.2.2.2.2
  obtain ⟨hRefB, hRefStepB, hwRefStep⟩ :=
    refuseBounds_sessionChain E.hWin E.hℓ E.hqInst le_rfl hnAnsLe hnAnsPos hTH_bank hwTH
  have hSlotN : wordsFor w nIO ≤ E.slotW :=
    (hBuf nIO (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
      (le_trans (Nat.le_add_right _ (256 * ℓ)) (Nat.le_add_right _ _)))).1
  have hQFit : Fits w q := by
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
    have := E.hq32; unfold Fits; omega
  have hQSm : q < immCapC := lt_of_lt_of_le (by have := E.hq32; omega : q < 2 ^ 32) (by unfold immCapC; decide)
  have hCallOf : ∀ {c s : ℕ}, c = s → s ≤ 1 + 6 * 0 → c + 3 < immCapC := fun {c _} hEq hLe =>
    lt_of_lt_of_le (by omega : c + 3 < 2 ^ 32) (by unfold immCapC; decide)
  have hCallAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx), (N₀.sub_adv W_leaf bChal o).numCallers + 3 < immCapC :=
    fun W_leaf _ _ bChal o => hCallOf (N₀.hMatch_adv W_leaf bChal o).1 N₀.hCallers_adv
  have hCallCoin : ∀ o : E.Ctx, (N₀.sub_coin o).numCallers + 3 < immCapC :=
    fun o => hCallOf (N₀.hMatch_coin o).1 N₀.hCallers_coin
  have hDesc : ramProgramBits R_ref.initP + ramProgramBits R_ref.handleP + ramProgramBits R_ref.finishP < 1048576 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hRefB; unfold OracleRAMTransducer.descBits at h0; norm_num at h0; omega
  have hRelocRef := refuseCorrB0Transducer_relocBitsTight_le M hRefB
  have hNEPrim := shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe
  have hJMem : ∀ p ∈ support E.J, p.1 ∈ support oa_ram := fun p hp => by
    rw [← OracleComp.support_eq_of_evalDistEq E.hJ1, support_map]; exact Set.mem_image_of_mem Prod.fst hp
  let S_coin := fun o : E.Ctx =>
    refuseCorrB0_step1Spec (hybCoinTopEnv w ℓ Pt).AE (flatHybCoin_liftSupp w ℓ)
      E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB (N₀.sub_coin o) hSlotN
      (E.hInitP0_pres o) (N₀.hAIn_coin o) hQFit hQSm hRefStepB hwRefStep
  let S_adv := fun {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    refuseCorrB0_step1Spec (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (flatHybAdv_liftSupp w ℓ W_leaf bChal) E.hLawPt hNEPrim ⟨0, by decide⟩ M G_geom hRefB
      (N₀.sub_adv W_leaf bChal o) hSlotN (E.hInitP0_pres o) (N₀.hAIn_adv W_leaf bChal o)
      hQFit hQSm hRefStepB hwRefStep
  let wsRef := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  let nextCoin := fun o : E.Ctx =>
    step1AdvSubTight ⟨0, by decide⟩ G_geom (N₀.sub_coin o) (hCallCoin o) R_ref hrRef wsRef 0 id
      (.constBits []) .unitAIn q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_coin o)
  let nextAdv := fun {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    step1AdvSubTight ⟨0, by decide⟩ G_geom (N₀.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o)
      R_ref hrRef wsRef 0 id (.constBits []) .unitAIn q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (S_adv W_leaf bChal o)
  let skelAdv₁ := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin₁ := skelOfAdvSub (nextCoin E.dfltCtx)
  have hNumC : 5 * 1048576 + 10000 ≤ stageCodeSlack := by norm_num [stageCodeSlack]
  have uI := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.initP
  have uH := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.handleP
  have uF := stageUnitLen2_le_desc E.r_base ⟨0, by decide⟩ hrRef R_ref.finishP
  have hCodeOf : ∀ {c₀ s₀ : ℕ}, c₀ = s₀ → s₀ ≤ E.baseCodeLenMax + 0 * stageCodeSlack →
      step1CodeLen E.r_base ⟨0, by decide⟩ R_ref hrRef c₀ w (.constBits []) .unitAIn ≤ E.baseCodeLenMax + 1 * stageCodeSlack := by
    intro c₀ s₀ hEq hLe
    dsimp only [step1CodeLen, step1RawBridgeOff, stageInCodeLen, passAInCodeLen]
    rw [packBits_nil, hEq]; simp only [List.length_nil]; omega
  have hBitsOf : ∀ {b₀ s₀ : ℕ}, b₀ ≤ s₀ → s₀ ≤ E.baseInstrBits + 0 →
      b₀ + relocTransducer1BitsTight R_ref + 500 * stageInCodeLen w (.constBits []) +
        500 * passAInCodeLen .unitAIn + 125000 ≤ E.baseInstrBits + 1367000 := by
    intro b₀ s₀ hD hI; dsimp only [R_ref, stageInCodeLen, passAInCodeLen]
    rw [packBits_nil]; simp only [List.length_nil]; omega
  have hTimeRef : ∀ {subC subT sC baseT : ℕ}, subC = sC → sC ≤ 1 + 6 * 0 →
      subT ≤ baseT + 154000 * 0 + 0 * ((q + 3) * (nIO + 1)) + 0 * (2 ^ 40 * (q + 3) ^ 2) + 0 * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) →
      2 + stageInStepBound w (.constBits []) +
        stagePhaseCost w subC nIO nAns R_ref.tInit ⟨0, 0, 512, 0⟩ + passAInStepBound .unitAIn + 1 + subT +
        q * (nIO + 21 * w + stagePhaseCost w subC nIO nAns R_ref.tStep ⟨0, 1, 512, 0⟩ + 25) +
        (stagePhaseCost w subC nIO nAns R_ref.tFin ⟨0, 0, 512, 0⟩ + 20) + 20 ≤
      baseT + 154000 * 0 + 283 * ((q + 3) * (nIO + 1)) + 1 * (2 ^ 40 * (q + 3) ^ 2) + 1 * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1)) := by
    intro subC subT sC baseT hCEq hCLe hT0
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hT0 ⊢
    exact le_trans (refuseStep_time_le_flat G_geom.hw_lo G_geom.hw_hi E.hℓ le_rfl hnAnsLe (by omega))
      (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hT0 _) _) (Nat.le_add_right _ _))
  have hQMaxW : 258 + (⟨0, 0, 512, 0⟩ : PhaseQSpec).wPrimExtra / 2 ≤ flatHybQWordsMax ℓ qep qInst n := by
    have hP : 3 ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ nIO + 1)
    unfold flatHybQWordsMax guardQWordsMax; dsimp only [PhaseQSpec.wPrimExtra, nIO] at hP ⊢; omega
  have hSimAdv : ∀ {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → _ :=
    fun W_leaf _ _ bChal p hp => refuseCorrB0_sim_eqOnHonest (P := E.P_args)
      (flatHybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal) M hRefB (hCallAdv W_leaf bChal p.2)
      (S_adv W_leaf bChal p.2) (E.hBaseAq p.1 (hJMem p hp)) (E.hBaseFit p.1 (hJMem p hp))
      (N₀.hEq_adv W_leaf bChal p hp ())
  have hSimCoin : ∀ (p : (PrefixCtx × St) × E.Ctx), p ∈ support E.J → _ :=
    fun p hp => refuseCorrB0_sim_eqOnHonest (P := E.P_args)
      (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem M hRefB (hCallCoin p.2)
      (S_coin p.2) (E.hBaseAq p.1 (hJMem p hp)) (E.hBaseFit p.1 (hJMem p hp))
      (N₀.hEq_coin p hp ())
  exact ⟨
    { hd_le := by decide
      skel_adv := skelAdv₁
      skel_coin := skelCoin₁
      hCallers_adv := by
        change (N₀.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).numCallers + 3 ≤ 1 + 6 * 1
        rw [(N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]; have := N₀.hCallers_adv; omega
      hCallers_coin := by
        change (N₀.sub_coin E.dfltCtx).numCallers + 3 ≤ 1 + 6 * 1
        rw [(N₀.hMatch_coin E.dfltCtx).1]; have := N₀.hCallers_coin; omega
      hCodeLen_adv := hCodeOf (N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1 N₀.hCodeLen_adv
      hCodeLen_coin := hCodeOf (N₀.hMatch_coin E.dfltCtx).2.2.1 N₀.hCodeLen_coin
      hInstrBits_adv := hBitsOf N₀.hInstr_adv_dflt N₀.hInstrBits_adv
      hInstrBits_coin := hBitsOf N₀.hInstr_coin_dflt N₀.hInstrBits_coin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (N₀.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
          (N₀.hMatch_adv W_leaf bChal o) (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
          (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (N₀.hMatch_coin E.dfltCtx) (N₀.hMatch_coin o)
          (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => rfl
      hAIn_coin := fun _ => rfl
      hTime_adv := fun W_leaf _ _ bChal o =>
        hTimeRef (N₀.hMatch_adv W_leaf bChal o).1 N₀.hCallers_adv (N₀.hTime_adv W_leaf bChal o)
      hTime_coin := fun o => hTimeRef (N₀.hMatch_coin o).1 N₀.hCallers_coin (N₀.hTime_coin o)
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub () =>
        flatStep1_prefixQB (flatHybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N₀.hPref_adv W_leaf bChal o q_sub hSub) ()
      hPref_coin := fun o q_sub hSub () =>
        flatStep1_prefixQB (flatHybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N₀.hPref_coin o q_sub hSub) ()
      hAW_adv := fun W_leaf _ _ bChal o () =>
        ambPrimWords_mono (by simp) (by simp)
          (hybStep1_chainWords_restrictAnsAt (hybAmbLiftWords_adv w ℓ W_leaf bChal (flatHybQWordsMax ℓ qep qInst n))
            (S_adv W_leaf bChal o) le_rfl le_rfl le_rfl hQMaxW (N₀.hAW_adv W_leaf bChal o) ())
      hAW_coin := fun o () =>
        ambPrimWords_mono (by simp) (by simp)
          (hybStep1_chainWords_restrictAnsAt (hybAmbLiftWords_coin w ℓ (flatHybQWordsMax ℓ qep qInst n))
            (S_coin o) le_rfl le_rfl le_rfl hQMaxW (N₀.hAW_coin o) ())
      hQGame_adv := fun W_leaf _ _ bChal p hp () => (hSimAdv W_leaf bChal p hp).2
      hQGame_coin := fun p hp () => (hSimCoin p hp).2
      hEq_adv := fun W_leaf _ _ bChal p hp () => (hSimAdv W_leaf bChal p hp).1
      hEq_coin := fun p hp () => (hSimCoin p hp).1 }⟩

/-- Parametric 1-stage tight-relocation `FlatSessChainNodeHonest → FlatSessChainNode` combinator
(uses `RelocTight.step1AdvSubTight`, adding `c_reloc + 167000` to `extraBits`). -/
theorem flatChainStep1
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    (dIn : In) (dA : aIn)
    (j : Fin 8)
    (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map tBudget outInLen : ℕ}
    {R : OracleRAMTransducer}
    (toIn : E.Ctx → outIn → In)
    (toInY : PrefixCtx → outIn → In)
    (hToInEq : ∀ p ∈ support E.J, ∀ x_out, toIn p.2 x_out = toInY p.1.1 x_out)
    (inMode : StageInMode) (paMode : PassAInMode)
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
    (hqFLe : qF ≤ q + 2)
    (hkIOLe : k_io ≤ 2048)
    (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 1024)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (x_out : outIn) (c : RAMCfg (linkRegs rChain E.r_base)),
      InitBelow w (E.initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w E.slotW (j.val + 1)) outInLen = BitCodec.encode x_out →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : E.Ctx) (x_out : outIn), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hPassALe : paMode.bitLen ≤ 256)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w (sessionIOBound ℓ qep n) qF qOut c_map tBudget E.P_args.impl R qPredIn qPredOut ansPredIn
      (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut outIn outInLen (j.val + 1) qOut
      (c_acc + c_map)
      (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1))
      (extraBits + c_reloc + 167000)
      (fun y x_out =>
        runAdv E.P_args G_out (gameOf G_in) dIn dA w qF qOut c_map R (A_sem y)
          (toInY y.1 x_out))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := by unfold Fits at hFitIn2 ⊢; omega
  obtain ⟨hSlotOut, _, _⟩ := hBuf n_out (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, hFitTot2, hBufOut1⟩ := hBuf (n_out + nAns_out) hTotOutBuf
  have hFitTotOut : Fits w (n_out + nAns_out + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.le_add_right _ 2)) (le_trans (Nat.le_add_left _ 1) hBufOut1)
  have hPassAFits := passAFits_of_le_256_flat (w := w) (slotWords := E.slotW) paMode hPassALe
    fun a ha => by
      obtain ⟨hS, hF, _⟩ := hBuf a (le_bufBound_of_le_768_flat (le_trans ha (by norm_num : 256 ≤ 768)))
      exact ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hF), hS⟩
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q) (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨hTBank1, hwTime1⟩ := flatStage_timeBank_and_wTime E hqFLe hcMapLe
    (le_trans htBLe (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqInLe)) _) _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkIOLe))) (by decide : 1024 ≤ 2048)))
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', hMakeS, hStepPred,
      htI, htS, htF, hTBnd, hQP, hQGI, hQGS, hQGF, hbI, hbS, hbF, hwEx⟩ :=
    sessAdv1Spec_to_step1Spec_ctx E.hLawPt hLawOut dIn dA j G_geom outInLen toIn inMode paMode
      hSlotIn hFitIn hSlotOut hAnsOutLe hFitTotOut hBufOut hInFits hInSmall hInSpec hIn4096
      E.hInitP0_pres hPassAFits (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  have hCallOf : ∀ {c s : ℕ}, c = s → s ≤ 1 + 6 * j.val → c + 3 < immCapC := fun hEq hLe => by
    have := j.isLt; unfold immCapC; omega
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx), (N.sub_adv W_leaf bChal o).numCallers + 3 < immCapC :=
    fun W_leaf _ _ bChal o => hCallOf (N.hMatch_adv W_leaf bChal o).1 N.hCallers_adv
  have hCallCoin : ∀ o : E.Ctx, (N.sub_coin o).numCallers + 3 < immCapC :=
    fun o => hCallOf (N.hMatch_coin o).1 N.hCallers_coin
  let S_coin := fun o : E.Ctx =>
    hMakeS (hybCoinTopEnv w ℓ Pt).AE (flatHybCoin_liftSupp w ℓ) o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    hMakeS (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (flatHybAdv_liftSupp w ℓ W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : E.Ctx =>
    step1AdvSubTight j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws outInLen (toIn o) inMode paMode
      qF Q_init Q_step Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    step1AdvSubTight j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws outInLen
      (toIn o) inMode paMode qF Q_init Q_step Q_fin (S_adv W_leaf bChal o)
  let skelAdv' := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin' := skelOfAdvSub (nextCoin E.dfltCtx)
  have hPaCode : passAInCodeLen paMode ≤ 24 := by cases paMode <;> simp [passAInCodeLen]
  have hPaStep : passAInStepBound paMode ≤ 5400 := by
    cases paMode with
    | unitAIn => simp [passAInStepBound]
    | slotAIn aLen => change aLen ≤ 256 at hPassALe; clear hPow64 hwTime1; simp [passAInStepBound]; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have uI := stageUnitLen2_le_desc E.r_base j hr' R'.initP
  have uH := stageUnitLen2_le_desc E.r_base j hr' R'.handleP
  have uF := stageUnitLen2_le_desc E.r_base j hr' R'.finishP
  have hSC := stage_codeLen_le hProgB'
  have hReloc' : relocTransducer1BitsTight R' ≤ c_reloc := hReloc
  have hCodeOf : ∀ {c₀ s₀ : ℕ}, c₀ = s₀ → s₀ ≤ E.baseCodeLenMax + j.val * stageCodeSlack →
      step1CodeLen E.r_base j R' hr' c₀ w inMode paMode ≤ E.baseCodeLenMax + (j.val + 1) * stageCodeSlack := by
    intro c₀ s₀ hEq hLe; dsimp only [step1CodeLen, step1RawBridgeOff]; rw [hEq, Nat.add_mul, Nat.one_mul]
    clear * - hLe uI uH uF hSC hInCodeLe hPaCode; omega
  have hBitsOf : ∀ {b₀ s₀ : ℕ}, b₀ ≤ s₀ → s₀ ≤ E.baseInstrBits + extraBits →
      b₀ + relocTransducer1BitsTight R' + 500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000 ≤
        E.baseInstrBits + (extraBits + c_reloc + 167000) := by
    intro b₀ s₀ hD hI; clear * - hD hI hReloc' hInCodeLe hPaCode; omega
  let dNIO := 2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)
  let dQuad := 2 * quad_in + 1
  have hTimeStep : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      2 + stageInStepBound w inMode + stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound paMode + 1 + subT +
        qF * (n_in + 21 * w + stagePhaseCost w subC n_out nAns_out tStep Q_step + 25) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + dNIO * ((q + 3) * (nIO + 1)) +
        dQuad * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
    intro subC subT hSubC
    have hw192 : w ≤ 192 := G_geom.hw_hi; have hjLt := j.isLt
    clear hPow64 hwTime1 hTBank1 hQF64 hQFSm hPassAFits hBufOut hFitTotOut hFitTot2
      hBufOut1 hSlotOut hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS hStepPred S_coin S_adv
      nextCoin nextAdv skelAdv' skelCoin' hCallAdv hCallCoin hCallOf hCodeOf hBitsOf
      hProgB' uI uH uF hSC hReloc'
    let gGlue := stageGameQueryGlue w subC n_out nAns_out
    have hCI := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tInit) hw192 (by omega) hbI
    have hCS := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tStep) hw192 (by omega) hbS
    have hCF := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tFin) hw192 (by omega) hbF
    have hMulS := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left hCS (n_in + 21 * w)) 25)
    have hGGlueSum : Q_init.qGame * gGlue + qF * (Q_step.qGame * gGlue) + Q_fin.qGame * gGlue ≤ (4 * (q + 3)) * gGlue :=
      le_trans (show _ = (Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame) * gGlue by ring).le
        (Nat.mul_le_mul_right gGlue (by have := Nat.mul_le_mul hqFLe hQGS; omega))
    have hPGlueSum : 20000 * Q_init.qPrim + qF * (20000 * Q_step.qPrim) + 20000 * Q_fin.qPrim ≤ 20000 * c_map :=
      le_trans (by exact (by ring : _ = _).le) (Nat.mul_le_mul_left 20000 hQP)
    have hTSum2 : 2 * tInit + qF * (2 * tStep) + 2 * tFin ≤
        131072 * c_map + (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) +
          2 * 2 ^ 24 * (q + 2) * (ℓ + 1) + (2 * k_io) * ((q + 3) * (nIO + 1)) + 2048 :=
      le_trans (by ring : 2 * tInit + qF * (2 * tStep) + 2 * tFin = 2 * (tInit + qF * tStep + tFin)).le
        (flatChain_scale_tSum (m := 2) hqFLe (le_trans hTBnd htBLe) (by norm_num) rfl rfl (by norm_num))
    have hWEx36 : 36 * Q_init.wPrimExtra + qF * (36 * Q_step.wPrimExtra) + 36 * Q_fin.wPrimExtra ≤
        2304 * c_map + 144 * ((q + 3) * (nIO + 1)) :=
      le_trans (by exact (by ring : _ = _).le) (flatChain_wEx36_le hqFLe hwEx)
    have hChildQ : qF * (n_in + 21 * w + 45) ≤ m_in * ((q + 3) * (nIO + 1)) + 2 * 2 ^ 28 * (q + 3) ^ 2 := by
      have hmIn := Nat.mul_le_mul_left m_in (Nat.le_succ nIO)
      exact le_trans (Nat.mul_le_mul (by omega : qF ≤ q + 3)
        (by dsimp [nIO] at hnInSplit hmIn ⊢; omega : n_in + 21 * w + 45 ≤ m_in * (nIO + 1) + 2 * 2 ^ 28 * (q + 3)))
        (by ring : _ = _).le
    have hOutQ : (4 * (q + 3)) * gGlue ≤
        (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) + 108 * 2 ^ 28 * (q + 3) ^ 2 := by
      dsimp only [gGlue]; unfold stageGameQueryGlue
      have hmO := Nat.mul_le_mul_left m_out (Nat.le_succ nIO)
      have hmA := Nat.mul_le_mul_left m_ans (Nat.le_succ nIO)
      have hAdd : 4 * (m_out * (nIO + 1)) + 22 * (m_ans * (nIO + 1)) = (4 * m_out + 22 * m_ans) * (nIO + 1) := by ring
      exact le_trans (Nat.mul_le_mul_left _ (by dsimp [nIO] at hnOutSplit hnAnsOutSplit hmO hmA hAdd ⊢; omega :
        4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200 ≤ (4 * m_out + 22 * m_ans) * (nIO + 1) + 27 * 2 ^ 28 * (q + 3)))
        (by ring : _ = _).le
    have h9 : 9 ≤ (q + 3) ^ 2 := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
    have hSplitMul : qF * (n_in + 21 * w +
        (2 * tStep + 20000 * Q_step.qPrim + 36 * Q_step.wPrimExtra + Q_step.qGame * gGlue + 20) + 25) =
        qF * (n_in + 21 * w + 45) + qF * (2 * tStep) + qF * (20000 * Q_step.qPrim) +
          qF * (36 * Q_step.wPrimExtra) + qF * (Q_step.qGame * gGlue) := by ring
    rw [hSplitMul] at hMulS
    have hNIOCombine : (2 * k_io) * ((q + 3) * (nIO + 1)) + 144 * ((q + 3) * (nIO + 1)) +
        m_in * ((q + 3) * (nIO + 1)) + (4 * (4 * m_out + 22 * m_ans)) * ((q + 3) * (nIO + 1)) =
        dNIO * ((q + 3) * (nIO + 1)) := by dsimp only [dNIO]; ring
    have hQuadCombine : (2 * quad_in) * (2 ^ 40 * (q + 3) ^ 2) + 2 ^ 40 * (q + 3) ^ 2 =
        dQuad * (2 ^ 40 * (q + 3) ^ 2) := by dsimp only [dQuad]; ring
    dsimp only [gGlue] at hGGlueSum hOutQ hMulS ⊢; omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hSimAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx) (hp : p ∈ support E.J) (x_out : outIn) =>
    step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (flatHybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal)
      hNEOut (hCallAdv W_leaf bChal p.2) (S_adv W_leaf bChal p.2) hStepPred
      htI htS htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal p hp) (N.hEq_adv W_leaf bChal p hp)
      x_out (hIn4096 p.2 x_out)
  have hSimCoin := fun (p : (PrefixCtx × St) × E.Ctx) (hp : p ∈ support E.J) (x_out : outIn) =>
    step1_sim_eqOnAnsAt_runAdv (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem
      hNEOut (hCallCoin p.2) (S_coin p.2) hStepPred
      htI htS htF hQP hSpec.hQOutSem (N.hQGame_coin p hp) (N.hEq_coin p hp) x_out (hIn4096 p.2 x_out)
  exact ⟨
    { hd_le := j.isLt
      skel_adv := skelAdv'
      skel_coin := skelCoin'
      hCallers_adv := by
        change (N.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).numCallers + 3 ≤ 1 + 6 * (j.val + 1)
        rw [(N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]; clear hPow64 hwTime1; have := N.hCallers_adv; omega
      hCallers_coin := by
        change (N.sub_coin E.dfltCtx).numCallers + 3 ≤ 1 + 6 * (j.val + 1)
        rw [(N.hMatch_coin E.dfltCtx).1]; clear hPow64 hwTime1; have := N.hCallers_coin; omega
      hCodeLen_adv := hCodeOf (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1 N.hCodeLen_adv
      hCodeLen_coin := hCodeOf (N.hMatch_coin E.dfltCtx).2.2.1 N.hCodeLen_coin
      hInstrBits_adv := hBitsOf N.hInstr_adv_dflt N.hInstrBits_adv
      hInstrBits_coin := hBitsOf N.hInstr_coin_dflt N.hInstrBits_coin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
          (N.hMatch_adv W_leaf bChal o) (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
          (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step1_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
          (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => rfl
      hAIn_coin := fun _ => rfl
      hTime_adv := fun W_leaf _ _ bChal o =>
        le_trans (hTimeStep _ (N.sub_adv W_leaf bChal o).timeBudget
          (by rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers_adv))
          (flatChain_timeAcc_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o =>
        le_trans (hTimeStep _ (N.sub_coin o).timeBudget
          (by rw [(N.hMatch_coin o).1]; exact N.hCallers_coin))
          (flatChain_timeAcc_step (N.hTime_coin o))
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub x_out =>
        flatStep1_prefixQB (flatHybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N.hPref_adv W_leaf bChal o q_sub hSub) x_out
      hPref_coin := fun o q_sub hSub x_out =>
        flatStep1_prefixQB (flatHybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N.hPref_coin o q_sub hSub) x_out
      hAW_adv := fun W_leaf _ _ bChal o x_out =>
        ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep1_chainWords_restrictAnsAt (hybAmbLiftWords_adv w ℓ W_leaf bChal (flatHybQWordsMax ℓ qep qInst n))
            (S_adv W_leaf bChal o) hbI hbS hbF hqMax (N.hAW_adv W_leaf bChal o) x_out)
      hAW_coin := fun o x_out =>
        ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep1_chainWords_restrictAnsAt (hybAmbLiftWords_coin w ℓ (flatHybQWordsMax ℓ qep qInst n))
            (S_coin o) hbI hbS hbF hqMax (N.hAW_coin o) x_out)
      hQGame_adv := fun W_leaf _ _ bChal p hp x_out => (hSimAdv W_leaf bChal p hp x_out).2
      hQGame_coin := fun p hp x_out => (hSimCoin p hp x_out).2
      hEq_adv := fun W_leaf _ _ bChal p hp x_out => by rw [← hToInEq p hp x_out]; exact (hSimAdv W_leaf bChal p hp x_out).1
      hEq_coin := fun p hp x_out => by rw [← hToInEq p hp x_out]; exact (hSimCoin p hp x_out).1 }⟩

/-- Shared-fuel 2-stage tight-relocation `FlatSessChainNode → FlatSessChainNode` combinator
(uses `FlatSessionPrologueCore.step2AdvSubSharedTight`, adding `c_reloc + 230000` to `extraBits`). -/
theorem flatChainStep2
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {In : Type} [BitCodec In]
    (dIn : In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map : ℕ}
    {R : TwoStageRAMTransducer}
    (toIn : E.Ctx → Unit → In)
    (toInY : PrefixCtx → Unit → In)
    (hToInEq : ∀ p ∈ support E.J, toIn p.2 () = toInY p.1.1 ())
    (inMode : StageInMode)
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
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (x_out : Unit) (c : RAMCfg (linkRegs rChain E.r_base)),
      InitBelow w (E.initP0 o) (j.val + 1) c →
      unpackWords w c.data.mem (upGQSlot w E.slotW (j.val + 1)) 0 = BitCodec.encode x_out →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o x_out))
    (hIn4096 : ∀ (o : E.Ctx) (x_out : Unit), (BitCodec.encode (toIn o x_out)).length ≤ 4096)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In w (sessionIOBound ℓ qep n)
      qF qOut c_map (sessPhaseTimeMulti ℓ q qF c_map (sessionIOBound ℓ qep n)) E.P_args.impl R
      qPredIn qPredOut (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + 2444) (quadCoeff + 5)
      (extraBits + c_reloc + 230000)
      (fun y () =>
        runAdv2 E.P_args G_out (gameOf G_in) dIn () w qF qOut c_map R (A_sem y)
          (toInY y.1 ()))) := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := by unfold Fits at hFitIn2 ⊢; omega
  obtain ⟨hSlotAnsIn, _, _⟩ := hBuf nAns_in
    (le_trans hnAnsInSplit (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _)))
  obtain ⟨hSlotOut, _, _⟩ := hBuf n_out (le_trans (Nat.le_add_right _ _) hTotOutBuf)
  obtain ⟨_, hFitTot2, _⟩ := hBuf (n_out + nAns_out) hTotOutBuf
  have hFitTotOut : Fits w (n_out + nAns_out + 1) := by unfold Fits at hFitTot2 ⊢; omega
  have hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.le_add_right _ 2))
      (le_trans (Nat.le_add_left _ 1) (hBuf (n_out + nAns_out) hTotOutBuf).2.2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q) (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨hTBank, hwTime⟩ :=
    flatStage_timeBank_and_wTime (tBudget := sessPhaseTimeMulti ℓ q qF c_map nIO) E hqFLe hcMapLe
      (by unfold sessPhaseTimeMulti; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1100 ≤ 2048)))) (by decide : 1024 ≤ 2048))
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', hMakeS, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessAdv2Spec_to_step2Spec_ctx E.hLawPt hLawOut dIn j G_geom 0 toIn inMode
      hSlotIn hFitIn hAnsInLe hSlotAnsIn hSlotOut hAnsOutLe hFitTotOut hBufOut
      hInFits hInSmall hInSpec hIn4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  have hCallOf : ∀ {c s : ℕ}, c = s → s ≤ 1 + 6 * j.val → c + 6 < immCapC := fun hEq hLe => by
    have := j.isLt; unfold immCapC; omega
  have hCallAdv : ∀ {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx), (N.sub_adv W_leaf bChal o).numCallers + 6 < immCapC :=
    fun W_leaf _ _ bChal o => hCallOf (N.hMatch_adv W_leaf bChal o).1 N.hCallers_adv
  have hCallCoin : ∀ o : E.Ctx, (N.sub_coin o).numCallers + 6 < immCapC :=
    fun o => hCallOf (N.hMatch_coin o).1 N.hCallers_coin
  let S_coin := fun o : E.Ctx =>
    hMakeS (hybCoinTopEnv w ℓ Pt).AE (flatHybCoin_liftSupp w ℓ) o (N.sub_coin o) (N.hAIn_coin o)
  let S_adv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    hMakeS (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (flatHybAdv_liftSupp w ℓ W_leaf bChal) o
      (N.sub_adv W_leaf bChal o) (N.hAIn_adv W_leaf bChal o)
  let nextCoin := fun o : E.Ctx =>
    step2AdvSubSharedTight j G_geom (N.sub_coin o) (hCallCoin o) R' hr' ws 0 (toIn o) inMode .unitAIn
      qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_coin o)
  let nextAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (o : E.Ctx) =>
    step2AdvSubSharedTight j G_geom (N.sub_adv W_leaf bChal o) (hCallAdv W_leaf bChal o) R' hr' ws 0
      (toIn o) inMode .unitAIn qF Q_init Q_pre Q_res Q_post Q_cd Q_fin (S_adv W_leaf bChal o)
  let skelAdv' := skelOfAdvSub (nextAdv (CkaG Pt) ckaAnsBudget E.dfltCtx)
  let skelCoin' := skelOfAdvSub (nextCoin E.dfltCtx)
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
  have hCodeOf : ∀ {c₀ s₀ : ℕ}, c₀ = s₀ → s₀ ≤ E.baseCodeLenMax + j.val * stageCodeSlack →
      step2CodeLen E.r_base j R' hr' c₀ w inMode .unitAIn ≤ E.baseCodeLenMax + (j.val + 1) * stageCodeSlack := by
    intro c₀ s₀ hEq hLe; dsimp only [step2CodeLen, step2RawBridgeOff, passAInCodeLen]
    rw [hEq, Nat.add_mul, Nat.one_mul]; clear * - hLe u1 u2 u3 u4 u5 u6 hSC hInCodeLe; omega
  have hBitsOf : ∀ {b₀ s₀ : ℕ}, b₀ ≤ s₀ → s₀ ≤ E.baseInstrBits + extraBits →
      b₀ + relocTransducer2BitsTight R' + 500 * stageInCodeLen w inMode + 500 * passAInCodeLen .unitAIn + 200000 ≤
        E.baseInstrBits + (extraBits + c_reloc + 230000) := by
    intro b₀ s₀ hD hI; dsimp only [passAInCodeLen]; clear * - hD hI hReloc' hInCodeLe; omega
  have hTimeStep2 : ∀ (subC subT : ℕ), subC ≤ 1 + 6 * j.val →
      4 + stageInStepBound w inMode + stagePhaseCost w subC n_out nAns_out tInit Q_init +
        passAInStepBound .unitAIn + 1 + subT +
        qF * (n_in + 21 * w + max (stagePhaseCost w subC n_out nAns_out tPre Q_pre)
          (stagePhaseCost w subC n_out nAns_out tPost Q_post) + nAns_in + 45) +
        (stagePhaseCost w subC n_out nAns_out tRes Q_res + stagePhaseCost w subC n_out nAns_out tCD Q_cd + 30) +
        (stagePhaseCost w subC n_out nAns_out tFin Q_fin + 20) + 20 ≤
      subT + 154000 * c_map + 2444 * ((q + 3) * (nIO + 1)) +
        5 * (2 ^ 40 * (q + 3) ^ 2) + 2 * 2 ^ 24 * (q + 2) * (ℓ + 1) := by
    intro subC subT hSubC
    have hw192 : w ≤ 192 := G_geom.hw_hi; have hjLt := j.isLt
    clear hPow64 hwTime hTBank hQF64 hQFSm hBufOut hFitTotOut hFitTot2 hSlotOut
      hSlotAnsIn hFitIn hFitIn2 hSlotIn hBuf G_geom hMakeS S_coin S_adv nextCoin nextAdv
      skelAdv' skelCoin' hCallAdv hCallCoin hCallOf hCodeOf hBitsOf hProgB' u1 u2 u3 u4 u5 u6 hSC hReloc'
    let gGlue := stageGameQueryGlue w subC n_out nAns_out
    have hCI  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tInit) hw192 (by omega) hbI
    have hCPr := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tPre) hw192 (by omega) hbPr
    have hCR  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tRes) hw192 (by omega) hbR
    have hCPo := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tPost) hw192 (by omega) hbPo
    have hCCD := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tCD) hw192 (by omega) hbC
    have hCF  := flatChain_stagePhaseCost_le (w := w) (subC := subC) (n_out := n_out) (nAns_out := nAns_out) (T₀ := tFin) hw192 (by omega) hbF
    have hMaxPP : max (stagePhaseCost w subC n_out nAns_out tPre Q_pre) (stagePhaseCost w subC n_out nAns_out tPost Q_post) ≤
        2 * max tPre tPost + 20000 * (Q_pre.qPrim + Q_post.qPrim) +
          36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra) + 2 * gGlue + 20 := by
      refine max_le ?_ ?_
      · have hG := Nat.mul_le_mul_right gGlue hQGPr; have := Nat.le_max_left tPre tPost; dsimp only [gGlue] at hG ⊢; omega
      · have hG := Nat.mul_le_mul_right gGlue hQGPo; have := Nat.le_max_right tPre tPost; dsimp only [gGlue] at hG ⊢; omega
    have hMPP := Nat.mul_le_mul_left qF
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hMaxPP (n_in + 21 * w)) nAns_in) 45)
    have hSplitPP : qF * (n_in + 21 * w + (2 * max tPre tPost + 20000 * (Q_pre.qPrim + Q_post.qPrim) +
          36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra) + 2 * gGlue + 20) + nAns_in + 45) =
        qF * (n_in + 21 * w + nAns_in + 65) + qF * (2 * max tPre tPost) +
          qF * (20000 * (Q_pre.qPrim + Q_post.qPrim)) + qF * (36 * (Q_pre.wPrimExtra + Q_post.wPrimExtra)) + qF * (2 * gGlue) := by ring
    rw [hSplitPP] at hMPP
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
    have hChildQ : qF * (n_in + 21 * w + nAns_in + 65) ≤ 4 * ((q + 3) * (nIO + 1)) + 3 * 2 ^ 28 * (q + 3) ^ 2 :=
      le_trans (Nat.mul_le_mul (by omega : qF ≤ q + 3) (by dsimp [nIO] at hnInSplit ⊢; omega : n_in + 21 * w + nAns_in + 65 ≤ 4 * (nIO + 1) + 3 * 2 ^ 28 * (q + 3))) (by exact (by ring : _ = _).le)
    have hOutQ : (6 * (q + 3)) * gGlue ≤ 96 * ((q + 3) * (nIO + 1)) + 162 * 2 ^ 28 * (q + 3) ^ 2 := by
      dsimp only [gGlue]; unfold stageGameQueryGlue
      exact le_trans (Nat.mul_le_mul_left _ (by dsimp [nIO] at hnOutSplit ⊢; omega : 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subC + 6) + 200 ≤ 16 * (nIO + 1) + 27 * 2 ^ 28 * (q + 3))) (by exact (by ring : _ = _).le)
    have h9 : 9 ≤ (q + 3) ^ 2 := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_left (by omega) 2)
    dsimp only [passAInStepBound, gGlue] at hGGlueSum hOutQ hMPP ⊢; omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  have hSimAdv := fun {ιW' : Type} (W_leaf : OracleSpec.{0, 0} ιW')
      [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
      (bChal : W_leaf.Domain → ℕ) (p : (PrefixCtx × St) × E.Ctx) (hp : p ∈ support E.J) =>
    step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args) (flatHybAdv_sem E.hPtLe MP E.hP E.hSpqr W_leaf bChal)
      hNEOut (hCallAdv W_leaf bChal p.2) (S_adv W_leaf bChal p.2)
      htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_adv W_leaf bChal p hp ())
      (N.hEq_adv W_leaf bChal p hp ()) () (hIn4096 p.2 ())
  have hSimCoin := fun (p : (PrefixCtx × St) × E.Ctx) (hp : p ∈ support E.J) =>
    step2Shared_sim_eqOnAnsAt_runAdv2 (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem
      hNEOut (hCallCoin p.2) (S_coin p.2)
      htI htPr htR htPo htC htF hQP hSpec.hQOutSem (N.hQGame_coin p hp ())
      (N.hEq_coin p hp ()) () (hIn4096 p.2 ())
  exact ⟨
    { hd_le := j.isLt
      skel_adv := skelAdv'
      skel_coin := skelCoin'
      hCallers_adv := by
        change (N.sub_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).numCallers + 6 ≤ 1 + 6 * (j.val + 1)
        rw [(N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).1]; clear hPow64 hwTime; have := N.hCallers_adv; omega
      hCallers_coin := by
        change (N.sub_coin E.dfltCtx).numCallers + 6 ≤ 1 + 6 * (j.val + 1)
        rw [(N.hMatch_coin E.dfltCtx).1]; clear hPow64 hwTime; have := N.hCallers_coin; omega
      hCodeLen_adv := hCodeOf (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx).2.2.1 N.hCodeLen_adv
      hCodeLen_coin := hCodeOf (N.hMatch_coin E.dfltCtx).2.2.1 N.hCodeLen_coin
      hInstrBits_adv := hBitsOf N.hInstr_adv_dflt N.hInstrBits_adv
      hInstrBits_coin := hBitsOf N.hInstr_coin_dflt N.hInstrBits_coin
      sub_adv := fun W_leaf _ _ bChal o => nextAdv W_leaf bChal o
      sub_coin := nextCoin
      hMatch_adv := fun W_leaf _ _ bChal o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step2Shared_congr (N.hMatch_adv (CkaG Pt) ckaAnsBudget E.dfltCtx)
          (N.hMatch_adv W_leaf bChal o) (hCallAdv (CkaG Pt) ckaAnsBudget E.dfltCtx) (hCallAdv W_leaf bChal o)
          (S_adv (CkaG Pt) ckaAnsBudget E.dfltCtx) (S_adv W_leaf bChal o))
      hMatch_coin := fun o =>
        subMatchesSkel_withTightBits_both (subMatchesSkel_step2Shared_congr (N.hMatch_coin E.dfltCtx) (N.hMatch_coin o)
          (hCallCoin E.dfltCtx) (hCallCoin o) (S_coin E.dfltCtx) (S_coin o))
      hInstr_adv_dflt := le_rfl
      hInstr_coin_dflt := le_rfl
      hAIn_adv := fun _ _ _ _ _ => rfl
      hAIn_coin := fun _ => rfl
      hTime_adv := fun W_leaf _ _ bChal o => by
        have hT1 := hTimeStep2 (N.sub_adv W_leaf bChal o).numCallers (N.sub_adv W_leaf bChal o).timeBudget
          (by rw [(N.hMatch_adv W_leaf bChal o).1]; exact N.hCallers_adv)
        dsimp only [nextAdv, step2AdvSubSharedTight,
          Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.advSubWhere_withTightBits,
          step2AdvSubShared, step2AdvSubCore, R', tighten2]
        simp only [↓reduceIte]; exact le_trans hT1 (flatChain_timeAcc_step (N.hTime_adv W_leaf bChal o))
      hTime_coin := fun o => by
        have hT1 := hTimeStep2 (N.sub_coin o).numCallers (N.sub_coin o).timeBudget
          (by rw [(N.hMatch_coin o).1]; exact N.hCallers_coin)
        dsimp only [nextCoin, step2AdvSubSharedTight,
          Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight.advSubWhere_withTightBits,
          step2AdvSubShared, step2AdvSubCore, R', tighten2]
        simp only [↓reduceIte]; exact le_trans hT1 (flatChain_timeAcc_step (N.hTime_coin o))
      hPref_adv := fun W_leaf _ _ bChal o q_sub hSub () =>
        flatStep2Shared_prefixQB (flatHybAdv_liftSupp w ℓ W_leaf bChal)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_adv_pref_zero W_leaf W bChal ansW X)
          (S_adv W_leaf bChal o) (N.hPref_adv W_leaf bChal o q_sub hSub) ()
      hPref_coin := fun o q_sub hSub () =>
        flatStep2Shared_prefixQB (flatHybCoin_liftSupp w ℓ)
          (fun W _ _ ansW _ X => isQueryBoundP_flatHybLiftComp_coin_pref_zero W ansW X)
          (S_coin o) (N.hPref_coin o q_sub hSub) ()
      hAW_adv := fun W_leaf _ _ bChal o () =>
        ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep2Shared_chainWords_restrictAnsAt (hybAmbLiftWords_adv w ℓ W_leaf bChal (flatHybQWordsMax ℓ qep qInst n))
            (S_adv W_leaf bChal o) hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_adv W_leaf bChal o) ())
      hAW_coin := fun o () =>
        ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
          (hybStep2Shared_chainWords_restrictAnsAt (hybAmbLiftWords_coin w ℓ (flatHybQWordsMax ℓ qep qInst n))
            (S_coin o) hbI hbPr hbR hbPo hbC hbF hqMax (N.hAW_coin o) ())
      hQGame_adv := fun W_leaf _ _ bChal p hp () => (hSimAdv W_leaf bChal p hp).2
      hQGame_coin := fun p hp () => (hSimCoin p hp).2
      hEq_adv := fun W_leaf _ _ bChal p hp () => by rw [← hToInEq p hp]; exact (hSimAdv W_leaf bChal p hp).1
      hEq_coin := fun p hp () => by rw [← hToInEq p hp]; exact (hSimCoin p hp).1 }⟩

private theorem isQueryBoundP_capInrChal_chal_only_flat {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  induction X using OracleComp.inductionOn generalizing q_chal with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u)) : OracleComp _ _) >>=
              fun r => capInrChal q_chal (mx r))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [liftPred]), fun r => by
          simpa only [show liftPred (clsPredTwoSum 1) (.inl u) = false from rfl, Bool.false_eq_true, ↓reduceIte] using ih r q_chal⟩
      · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
            (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl pq))) : OracleComp _ _) >>=
              fun a => capInrChal q_chal (mx a))) _ _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]; rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun a => by
          simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inl pq)) = false from rfl, Bool.false_eq_true, ↓reduceIte] using ih a.1 q_chal⟩
      · cases q_chal with
        | zero => simp [capInrChal]
        | succ q' =>
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
                (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
                ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inr wq))) : OracleComp _ _) >>=
                  fun a => capInrChal q' (mx a))) _ _
            rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]; rw [isQueryBoundP_qbind_c]
            exact ⟨Or.inr (Nat.succ_pos q'), fun a => by
              simpa only [show liftPred (clsPredTwoSum 1) (.inr (.inr wq)) = true from rfl, ↓reduceIte, Nat.add_sub_cancel] using ih a.1 q'⟩

/-- Top-level guarded tight-relocation oracle-leaf closer (`D_linked ≤ D_base + extraBits + 1407300`). -/
theorem flatChainCloseAdv
    {D_H : ℕ}
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    {n_W nAns_W d q_chal q_chal_max c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + W_leaf) Bool}
    (N : FlatSessChainNode E W_leaf bChal n_W (fun _ => True) Unit 0 d q_chal c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNEW : ShortAnsNonemptyAt W_leaf bChal)
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hTotWBuf : n_W + nAns_W ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hWCase :
      (q_chal ≤ q + 3 ∧
        n_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3) ∧
        nAns_W ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3)) ∨
      (q_chal ≤ 2 * (q + 3) ∧ n_W ≤ 4096 ∧ nAns_W ≤ 2 ^ 17))
    (hqChalMax : q_chal ≤ q_chal_max)
    (hcAccLe : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 16050)
    (hqdLe : quadCoeff ≤ 72)
    (hDTarget : D_base + extraBits + 1407300 ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w
        (sessionTimeH ℓ qep qInst T_ki n) D_H
        q_chal_max (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram fun y => A_sem y ()) B_ram := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotQA1, hFitQA2, hBufQA2⟩ := hBuf (n_W + nAns_W) hTotWBuf
  have hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * E.slotW := le_trans hSlotQA1 (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hSlotAns, _, _⟩ := hBuf nAns_W (le_trans (Nat.le_add_left _ _) hTotWBuf)
  have hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w :=
    le_trans (wordsFor_mono w (Nat.add_le_add_left (by decide : 1 ≤ 2) _)) (le_trans (Nat.le_add_left _ 1) hBufQA2)
  have hFitQA : Fits w (n_W + nAns_W + 1) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (Nat.le_of_lt hFitQA2)
  have hCallerLe58 : N.skel_adv.numCallers ≤ 58 := by clear hPow64; have := N.hCallers_adv; have := N.hd_le; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + d * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_adv W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_adv_numCallers W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_adv_callerBase W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_adv_instrBits W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_adv_codeLen W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hq2 : q_chal ≤ 2 * (q + 3) := by
    rcases hWCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
    · exact h1
  have hFitQChal : Fits w q_chal := lt_of_lt_of_le (q_lt_pow64_and_immCapC_flat E.hq32 hq2).1 hPow64
  have hCallersFit : N.skel_adv.numCallers + prol.numCallers + 1 < 2 ^ 64 := by rw [hProlNC]; clear hPow64; omega
  have hProgLenSmall : 1120 + 2 * (N.skel_adv.numCallers + prol.numCallers) + prol.codeLen + N.skel_adv.codeLen < immCapC := by
    simpa only [Nat.add_zero] using flatChain_progLen_lt_immCapC (uSum := 0) (extra := 1120)
      N.hd_le hCallerLe58 hProlNC hProlCL N.hCodeLen_adv E.hCodeLenTotal (Nat.zero_le _) (by decide)
  have hPrefRaw := E.hProl_adv_pref W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
    (fun o => (N.sub_adv W_leaf bChal o).comp ()) (fun o q_sub hSub => N.hPref_adv W_leaf bChal o q_sub hSub ())
  have hAWProl0 : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp ())) 0 0 :=
    hybChainWords_zero_of_noChain (isQueryBoundP_mono_pred
      (E.hProl_adv_noChain W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime)
      (by rintro (_ | ((_ | _) | _)) h <;> simp [liftPred] at h ⊢) le_rfl)
  have hAWRaw : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (N.sub_adv W_leaf bChal o).comp ()))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]; exact ambPrimWords_mono (by omega) (by dsimp only [nIO]; omega)
      (ambPrimWords_bind_add hAWProl0 fun o _ => N.hAW_adv W_leaf bChal o ())
  have hQBPrim := isQueryBoundP_cls0_of_pref_and_chain_adv_flat hPrefRaw hAWRaw
  have hPrefCap := E.hProl_adv_pref W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime
    (fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))
    (fun o q_sub hSub => isQueryBoundP_mono_pred (isQueryBoundP_capInrChal_hyb q_chal _
      (isQueryBoundP_mono_pred (N.hPref_adv W_leaf bChal o q_sub hSub ())
        (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)).1
      (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl)
  have hChalCap : IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
      (fun q' => liftPred (clsPredTwoSum 1) q' = true) q_chal := by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_zero_left_c
      (E.hProl_adv_noChal W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime)
      fun o _ => isQueryBoundP_capInrChal_chal_only_flat q_chal _
  have hAWCap : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w (flatHybQWordsMax ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ())))
      c_acc (64 * c_acc + 4 * d * ((q + 3) * (nIO + 1))) := by
    rw [simulateQ_bind]; exact ambPrimWords_mono (by omega) (by dsimp only [nIO]; omega)
      (ambPrimWords_bind_add hAWProl0 fun o _ => hybChainWords_capInrChal q_chal _ (N.hAW_adv W_leaf bChal o ()))
  let B_exec := 31 * sessionCostSum ℓ qep qInst
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show B_exec ≤ 6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) by dsimp only [B_exec]; omega)
  have hQLenEq : w * (flatHybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [flatHybQWordsMax_add_one]
  let B₀ := 18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n B_exec
  have hGuardB : HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) (isScannedL3Adv ℓ)
      (guardQLenMax w ℓ qep qInst n)
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))) B₀ := by
    have h0 := hybCompGuardBudget_of_chain_pref_chal_adv W_leaf bChal (isScannedL3Adv ℓ) G_geom.hw_lo
      hAWCap (isQueryBoundP_mono_pred hPrefCap (by rintro (_ | ((_ | _) | _)) h <;> exact h) le_rfl) hChalCap
    rw [hQLenEq] at h0; refine hybCompGuardBudget_mono ?_ h0
    have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst; have hqInst := E.hqInst; have hd8 := N.hd_le
    have hDMul : (4 * d) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    dsimp only [B₀, B_exec, guardChainB0, nIO] at hDMul ⊢; clear * - hcAccLe hq2 hCSLB hqInst hDMul; omega
  have hSubTime : ∀ o, (N.sub_adv W_leaf bChal o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_adv W_leaf bChal o) (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le)
      (E.hProl_adv_subTime W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQChal, hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseAdvSub W_leaf bChal .l3Adv (guardClass0Spec_l3Adv ℓ Pt W_leaf bChal)
      E.hPtEq E.hkPt G_geom N.hd_le hLawW
      (shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybS0Cap E.hPtLe) hNEW)
      (shortAnsNonemptyAt_mprim_leaf E.hPtLe MP E.hP E.hSpqr hNEW)
      hSigmaW hAnsWLe hSlotQA hSlotAns hBufQA hFitQA
      prol N.skel_adv (N.sub_adv W_leaf bChal) hProlBase (N.hMatch_adv W_leaf bChal)
      (N.hAIn_adv W_leaf bChal) hSubTime (E.Q_P_tot + c_acc) q_chal hFitQPrim hFitQChal hCallersFit E.hr_base hEllFit
      hProgLenSmall hAbortFit
      (E.hProl_adv_noChal W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime)
      hQBPrim hGuardB
  have hT_le : 8 + prol.totalBudget +
      (q_chal * topChalStepCost w (N.skel_adv.numCallers + prol.numCallers) n_W nAns_W + 10) +
      B₀ + abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤ sessionTimeH ℓ qep qInst T_ki n := by
    have hTopChal : q_chal * topChalStepCost w (N.skel_adv.numCallers + prol.numCallers) n_W nAns_W + 10 ≤
        0 * 0 + 1 * (2 ^ 40 * (q + 3) ^ 2) + 0 * 2 ^ 28 * (q + 3) ^ 2 +
          0 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 96 * ((q + 3) * (nIO + 1)) + 10 := by
      have hwNW := twelve_mul_wordsFor_le_flat (L := n_W) G_geom.hw_lo
      have hwQA := twelve_mul_wordsFor_le_flat (L := n_W + nAns_W) G_geom.hw_lo
      have hSC := N.hCallers_adv; have hd8 := N.hd_le; unfold topChalStepCost
      rcases hWCase with ⟨hqC, hnW, hnAW⟩ | ⟨hqC, hnW, hnAW⟩
      · have hM := Nat.mul_le_mul hqC (show 90 + 2 * (N.skel_adv.numCallers + prol.numCallers + 1) +
            12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤
            96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3) by rw [hProlNC]; dsimp [nIO] at hnW hnAW ⊢; omega)
        have hR : (q + 3) * (96 * (nIO + 1) + 25 * 2 ^ 28 * (q + 3)) ≤ 96 * ((q + 3) * (nIO + 1)) + 2 ^ 40 * (q + 3) ^ 2 :=
          le_trans (by ring : _ = 96 * ((q + 3) * (nIO + 1)) + 25 * 2 ^ 28 * (q + 3) ^ 2).le
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
        omega
      · have hM := Nat.mul_le_mul hqC (show 90 + 2 * (N.skel_adv.numCallers + prol.numCallers + 1) +
            12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W ≤ 2 ^ 23 * (q + 3) by rw [hProlNC]; omega)
        have hR : 2 * (q + 3) * (2 ^ 23 * (q + 3)) ≤ 2 ^ 40 * (q + 3) ^ 2 :=
          le_trans (by ring : _ = 2 ^ 24 * (q + 3) ^ 2).le (Nat.mul_le_mul_right _ (by norm_num))
        omega
    exact flatChainClose_time_le (c_map := 0) (aC := 0) (aQ := 1) (a28 := 0) (aL := 0) (aN := 96) (aConst := 10)
      E.hqInst E.hℓ (by simpa using hcAccLe) (by decide) (by omega) (by omega) (by decide)
      (by have := N.hd_le; omega) (by decide)
      (E.hProl_adv_totalBudget W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime) hTopChal hSlackLe
  have hD_le : natFieldBits E.r_base + prol.instrBitsBound + N.skel_adv.instrBitsBound +
      500 * (515 + 2 * (N.skel_adv.numCallers + prol.numCallers)) + 800 + 1090000 ≤ D_H := by
    have hIB := N.hInstrBits_adv; have hDescB := E.hDescBase; rw [hProlNC]
    clear * - hIB hProlIB hDescB hCallerLe58 hDTarget; linarith
  exact flat_mprimOracleLeaf_close (G_ctx := fun o => capInrChal q_chal ((N.sub_adv W_leaf bChal o).comp ()))
    E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_adv W_leaf bChal d N.hd_le N.skel_adv.numCallers hCallerLe58 chainExtraTime)
    (fun p hp => (eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP)
      (N.hQGame_adv W_leaf bChal p hp ())).trans (N.hEq_adv W_leaf bChal p hp ()))
    (isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    (isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
    hTgt hEqG hqChalMax hT_le hQ_le hD_le

/-- Shared coin-closer guard, prologue & description-bit bundle (`flatChainCloseCoin1`/`2`). -/
private theorem flatChain_coinClose_guard
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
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
  intro prol B₀; let nIO := sessionIOBound ℓ qep n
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
    exact ambPrimWords_mono (by omega) (by dsimp only [nIO]; omega) (ambPrimWords_bind_add hAWProl0 fun o _ => hBodyAW o rc)
  obtain ⟨_, hEllFit, hAbortFit, hSlackLe⟩ := chainGuard_fits_and_slack_le E.hWin E.hℓ E.hqInst E.hW
    (show 31 * sessionCostSum ℓ qep qInst ≤ 6800 * sessionCostSum ℓ qep qInst + 25 * ((qInst + 3) * (nIO + 1)) by omega)
  have hQLenEq : w * (flatHybQWordsMax ℓ qep qInst n + 1) = guardQLenMax w ℓ qep qInst n := by
    unfold guardQLenMax; rw [flatHybQWordsMax_add_one]
  refine ⟨hEllFit, hAbortFit, hSlackLe,
    fun rc => isQueryBoundP_cls0_of_pref_and_chain_coin_flat (hPref rc) (hAWCoin rc), fun rc _ => ?_⟩
  have h0 := hybCompGuardBudget_of_chain_pref_coin (isScannedL3Coin ℓ) G_geom.hw_lo
    (hAWCoin rc) (isQueryBoundP_mono_pred (hPref rc) (by rintro (_ | (_ | _)) h <;> exact h) le_rfl)
  rw [hQLenEq] at h0; refine hybCompGuardBudget_mono ?_ h0
  have hCSLB := sessionCostSum_ge_quad_and_lin ℓ qep qInst; have hqInst := E.hqInst; have hj8 := j.isLt
  have hDMul : (4 * (j.val + 1)) * ((q + 3) * (nIO + 1)) ≤ 32 * ((qInst + 3) * (nIO + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  dsimp only [B₀, guardChainB0, nIO] at hDMul ⊢; clear * - hcAccLe hCSLB hqInst hDMul; omega

set_option maxRecDepth 4096 in
/-- Top-level guarded tight-relocation 1-stage PRG distinguisher closer
(`D_linked ≤ D_base + extraBits + c_reloc + 1434000`). -/
theorem flatChainCloseCoin1
    {D_H : ℕ}
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ}
    {R : OracleRAMTransducer}
    (toIn : E.Ctx → (BitVec 256 × BitVec 256) → In)
    (toInY : PrefixCtx → (BitVec 256 × BitVec 256) → In)
    (hToInEq : ∀ p ∈ support E.J, ∀ rc, toIn p.2 rc = toInY p.1.1 rc)
    (inMode : StageInMode)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc
      nIOCoeff quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 36)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain E.r_base)),
      InitBelow w (E.initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w E.slotW) 512 = BitCodec.encode rc →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn ansPredIn
      (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1434000 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y)
            (toInY y.1 rc')) rc =ᵈ B_ram rc := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hFitIn2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q) (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨hTBank1, hwTime1⟩ := flatStage_timeBank_and_wTime (tBudget := sessPhaseTimeStd ℓ q qF c_map nIO) E hqFLe hcMapLe
    (by unfold sessPhaseTimeStd; exact Nat.add_le_add
          (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2048))))
          (by decide : 1024 ≤ 2048))
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, Inv, hr', S_c1, hStepPred,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx⟩ :=
    sessCoin1Spec_to_coin1Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hInFits hInSmall
      hInSpec hIn4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank1 hwTime1 hSpec
  let R' := tighten1 R tInit tStep tFin; let ws := coinWire ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe58 : N.skel_coin.numCallers ≤ 58 := by clear hPow64 hwTime1; have := N.hCallers_coin; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_coin (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_coin_numCallers (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_coin_callerBase (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_coin_instrBits (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_coin_codeLen (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hCallersFit : N.skel_coin.numCallers + prol.numCallers + 3 < 2 ^ 64 := by rw [hProlNC]; clear hPow64 hwTime1; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handleP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hProgLenSmall : 1120 + 2 * (N.skel_coin.numCallers + prol.numCallers + 3) +
      prol.codeLen + N.skel_coin.codeLen + stageInCodeLen w inMode +
      stageUnitLen E.r_base j hr' R'.initP + stageUnitLen E.r_base j hr' R'.handleP +
      stageUnitLen E.r_base j hr' R'.finishP < immCapC := by
    have uI := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.initP
    have uH := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handleP
    have uF := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.finishP
    have hL := flatChain_progLen_lt_immCapC (extra := 1126)
      (uSum := stageInCodeLen w inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handleP + stageUnitLen E.r_base j hr' R'.finishP)
      (Nat.le_of_lt j.isLt) hCallerLe58 hProlNC hProlCL N.hCodeLen_coin E.hCodeLenTotal
      (by clear * - uI uH uF hProgB' hInCodeLe; omega) (by decide)
    dsimp only [prol]; clear * - hL; omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  obtain ⟨hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_guard E G_geom j N.skel_coin.numCallers hCallerLe58 chainExtraTime c_acc c_map hcAccLe
      (fun o rc => ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp (toIn o rc) qF)
      (fun o q_sub hSub rc => flatCoin1_prefixQB S_c1 o (N.hPref_coin o q_sub hSub ()) rc)
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin1_chainWords_restrictAnsAt S_c1 hbI hbS hbF hqMax o (N.hAW_coin o ()) rc))
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_coin o) (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le)
      (E.hProl_coin_subTime (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin1Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol N.skel_coin N.sub_coin hProlBase N.hMatch_coin N.hAIn_coin hSubTime
      R' hr' ws toIn inMode qF Q_init Q_step Q_fin S_c1 (E.Q_P_tot + (c_acc + c_map))
      hFitQPrim hCallersFit E.hr_base hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  have hCBLe : N.skel_coin.numCallers + prol.numCallers ≤ 50 := by rw [hProlNC]; clear hPow64 hwTime1; have := N.hCallers_coin; have := j.isLt; omega
  have hT_le :
      let cBase := N.skel_coin.numCallers + prol.numCallers
      8 + prol.totalBudget +
        (1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
          coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35) +
        (18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst)) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤ sessionTimeH ℓ qep qInst T_ki n := by
    intro cBase
    have hStage1 : 1 + stageInStepBound w inMode + coinPhaseCost w (cBase + 2) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 2) R'.tStep Q_step + 20) +
        coinPhaseCost w (cBase + 2) R'.tFin Q_fin + 35 ≤
        218912 * c_map + 24 * (2 ^ 40 * (q + 3) ^ 2) + 22 * 2 ^ 28 * (q + 3) ^ 2 +
          3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 3300 * ((q + 3) * (nIO + 1)) + 33148 := by
      dsimp only [R', tighten1]
      have hCI := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tInit) G_geom.hw_hi (by omega) hbI
      have hCS := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tStep) G_geom.hw_hi (by omega) hbS
      have hCF := flatChain_coinPhaseCost_le (w := w) (c := cBase + 2) (T₀ := tFin) G_geom.hw_hi (by omega) hbF
      have hMS := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left hCS (21 * n_in)) 20)
      have hSplitS : qF * (21 * n_in + (3 * tStep + 20000 * Q_step.qPrim + 36 * Q_step.wPrimExtra + 20) + 20) =
          qF * (21 * n_in + 40) + qF * (3 * tStep) + qF * (20000 * Q_step.qPrim) + qF * (36 * Q_step.wPrimExtra) := by ring
      rw [hSplitS] at hMS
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
      have hChildQ : qF * (21 * n_in + 40) ≤ 84 * ((q + 3) * (nIO + 1)) + 22 * 2 ^ 28 * (q + 3) ^ 2 :=
        le_trans (Nat.mul_le_mul (by omega : qF ≤ q + 3) (by dsimp [nIO] at hnInSplit ⊢; omega : 21 * n_in + 40 ≤ 84 * (nIO + 1) + 22 * 2 ^ 28 * (q + 3))) (by exact (by ring : _ = _).le)
      omega
    exact flatChainClose_time_le (c_map := c_map) (aC := 218912) (aQ := 24) (a28 := 22) (aL := 3) (aN := 3300) (aConst := 33148)
      E.hqInst E.hℓ hcAccLe (by decide) (by omega) (by omega) (by decide) (by have := j.isLt; omega) (by decide)
      (E.hProl_coin_totalBudget (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime) hStage1 hSlackLe
  have hD_le : natFieldBits E.r_base + prol.instrBitsBound + N.skel_coin.instrBitsBound +
      relocTransducer1BitsCoinTight R' +
      500 * stageInCodeLen w inMode + 500 * (527 + 2 * (N.skel_coin.numCallers + prol.numCallers)) +
      500 + 1090000 ≤ D_H := by
    have hIB := N.hInstrBits_coin; have hDescB := E.hDescBase
    have hReloc' : relocTransducer1BitsCoinTight R' ≤ c_reloc := hReloc
    dsimp only [prol] at hCBLe ⊢; clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget; omega
  exact flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime)
    (fun p hp rc => by
      rw [← hToInEq p hp rc]
      exact coin1_sim_eq_runCoin (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c1 hStepPred htI htS htF hQP p.2 (N.hEq_coin p hp ()) rc)
    hQPrim hTgt hEqG hT_le hQ_le hD_le

set_option maxRecDepth 4096 in
/-- Top-level guarded tight-relocation 2-stage PRG distinguisher closer
(`D_linked ≤ D_base + extraBits + c_reloc + 1478500`). -/
theorem flatChainCloseCoin2
    {D_H : ℕ}
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {In : Type} [BitCodec In]
    (dIn : (BitVec 256 × BitVec 256) → In)
    (j : Fin 8)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ}
    {R : TwoStageRAMTransducer}
    (toIn : E.Ctx → (BitVec 256 × BitVec 256) → In)
    (toInY : PrefixCtx → (BitVec 256 × BitVec 256) → In)
    (hToInEq : ∀ p ∈ support E.J, ∀ rc, toIn p.2 rc = toInY p.1.1 rc)
    (inMode : StageInMode)
    {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000)
    (hqdLe : quadCoeff ≤ 60)
    (hInFits : StageInFits w E.slotW j.val inMode)
    (hInSmall : StageInSmall w E.slotW inMode)
    (hInCodeLe : stageInCodeLen w inMode ≤ 60)
    (hInStepLe : stageInStepBound w inMode ≤ 30000)
    (hInSpec : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain E.r_base)),
      InitBelow w (E.initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w E.slotW) 512 = BitCodec.encode rc →
      stageInBits w E.slotW c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : E.Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn
      (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1478500 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin2 E.P_args (gameOf G_in) (dIn rc') () w qF c_map R (A_sem y)
            (toInY y.1 rc')) rc =ᵈ B_ram rc := by
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hSlotIn, hFitIn2, _⟩ := hBuf n_in hnInBuf
  have hFitIn : Fits w n_in := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_of_lt hFitIn2)
  obtain ⟨hSlotAnsIn, hFitAnsIn2, _⟩ := hBuf nAns_in
    (le_trans hnAnsInSplit (le_trans (Nat.mul_le_mul_right (q + 3) (by decide : 2 ^ 28 ≤ 2 ^ 29)) (Nat.le_add_left _ _)))
  have hFitAnsIn1 : Fits w (nAns_in + 1) := lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) nAns_in) (Nat.le_of_lt hFitAnsIn2)
  obtain ⟨hQF64, hQFSm⟩ := q_lt_pow64_and_immCapC_flat E.hq32
    (le_trans hqFLe (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) q) (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨hTBank, hwTime⟩ := flatStage_timeBank_and_wTime (tBudget := sessPhaseTimePrg2 ℓ q qF c_map nIO) E hqFLe hcMapLe
    (by unfold sessPhaseTimePrg2; exact Nat.add_le_add
          (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))) _) _) _) le_rfl)
  let dIn₀ := dIn (0, 0)
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin,
      Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin, InvPre, InvPost, InvFin,
      hr', S_c2, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩ :=
    sessCoin2Spec_to_coin2Spec (r_A := E.r_base) (initP0 := E.initP0)
      (hybCoinTopEnv w ℓ Pt) E.hLawPt dIn₀ j G_geom toIn inMode hSlotIn hFitIn hAnsInLe hSlotAnsIn
      hFitAnsIn1 hInFits hInSmall hInSpec hIn4096 E.hInitP0_pres (lt_of_lt_of_le hQF64 hPow64) hQFSm hTBank hwTime hSpec
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin; let ws := coinWire2 ℓ Pt (gameOf G_in) dIn₀ ()
  have hCallerLe58 : N.skel_coin.numCallers ≤ 58 := by clear hPow64 hwTime; have := N.hCallers_coin; have := j.isLt; omega
  let chainExtraTime :=
    154000 * c_acc + nIOCoeff * ((q + 3) * (nIO + 1)) +
      quadCoeff * (2 ^ 40 * (q + 3) ^ 2) + j.val * (2 * 2 ^ 24 * (q + 2) * (ℓ + 1))
  let prol := E.prol_coin (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlNC := E.hProl_coin_numCallers (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlBase := E.hProl_coin_callerBase (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlIB := E.hProl_coin_instrBits (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  have hProlCL := E.hProl_coin_codeLen (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime
  obtain ⟨hFitQPrim, hQ_le⟩ := E.hFits_qPrim hcAccLe
  have hCallersFit : N.skel_coin.numCallers + prol.numCallers + 6 < 2 ^ 64 := by rw [hProlNC]; clear hPow64 hwTime; omega
  have hProgB' : ramProgramBits R'.initP + ramProgramBits R'.handlePreP + ramProgramBits R'.resumeP +
      ramProgramBits R'.handlePostP + ramProgramBits R'.chDoneP + ramProgramBits R'.finishP ≤ sessProgBitsCap := hSpec.hProgBits
  have hProgLenSmall : 1220 + 2 * (N.skel_coin.numCallers + prol.numCallers + 6) +
      prol.codeLen + N.skel_coin.codeLen + stageInCodeLen w inMode +
      stageUnitLen E.r_base j hr' R'.initP + stageUnitLen E.r_base j hr' R'.handlePreP +
      stageUnitLen E.r_base j hr' R'.resumeP + stageUnitLen E.r_base j hr' R'.handlePostP +
      stageUnitLen E.r_base j hr' R'.chDoneP + stageUnitLen E.r_base j hr' R'.finishP < immCapC := by
    have u1 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.initP
    have u2 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handlePreP
    have u3 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.resumeP
    have u4 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.handlePostP
    have u5 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.chDoneP
    have u6 := stageUnitLen_le_two_bits (r_A := E.r_base) j hr' R'.finishP
    have hL := flatChain_progLen_lt_immCapC (extra := 1232)
      (uSum := stageInCodeLen w inMode + stageUnitLen E.r_base j hr' R'.initP +
        stageUnitLen E.r_base j hr' R'.handlePreP + stageUnitLen E.r_base j hr' R'.resumeP +
        stageUnitLen E.r_base j hr' R'.handlePostP + stageUnitLen E.r_base j hr' R'.chDoneP +
        stageUnitLen E.r_base j hr' R'.finishP)
      (Nat.le_of_lt j.isLt) hCallerLe58 hProlNC hProlCL N.hCodeLen_coin E.hCodeLenTotal
      (by clear * - u1 u2 u3 u4 u5 u6 hProgB' hInCodeLe; omega) (by decide)
    dsimp only [prol]; clear * - hL; omega
  obtain ⟨hqMax, hwExStep⟩ := flatChain_phase_wEx_bounds E.hqInst hcMapLe hqFLe hwEx
  obtain ⟨hEllFit, hAbortFit, hSlackLe, hQBPrim, hGuardB⟩ :=
    flatChain_coinClose_guard E G_geom j N.skel_coin.numCallers hCallerLe58 chainExtraTime c_acc c_map hcAccLe
      (fun o rc => ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R' w RAMMacros.none ws (N.sub_coin o).comp (toIn o rc) qF qF)
      (fun o q_sub hSub rc => flatCoin2_prefixQB S_c2 o (N.hPref_coin o q_sub hSub ()) rc)
      (fun o rc => ambPrimWords_mono (by clear * - hQP; omega) (flatChain_awAcc_step hwExStep)
        (hybCoin2_chainWords_restrictAnsAt S_c2 hbI hbPr hbR hbPo hbC hbF hqMax o (N.hAW_coin o ()) rc))
  have hSubTime : ∀ o, (N.sub_coin o).timeBudget ≤ prol.subTime o := fun o =>
    le_trans (N.hTime_coin o) (le_trans (by dsimp only [chainExtraTime, nIO]; exact (by ring : _ = _).le)
      (E.hProl_coin_subTime (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime o))
  obtain ⟨g', hQPrim, hTgt, hEqG⟩ :=
    hybGuardCloseCoin2Tight .l3Coin (guardClass0Spec_l3Coin ℓ Pt) E.hPtEq E.hkPt j G_geom
      (shortAnsNonemptyAt_hybS0Cap E.hPtLe) (shortAnsNonemptyAt_mprim E.hPtLe MP E.hP E.hSpqr)
      prol N.skel_coin N.sub_coin hProlBase N.hMatch_coin N.hAIn_coin hSubTime
      R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin S_c2
      (E.Q_P_tot + (c_acc + c_map)) hFitQPrim hCallersFit E.hr_base hEllFit hProgLenSmall hAbortFit hQBPrim hGuardB
  have hCBLe : N.skel_coin.numCallers + prol.numCallers ≤ 50 := by rw [hProlNC]; clear hPow64 hwTime; have := N.hCallers_coin; have := j.isLt; omega
  have hT_le :
      let cBase := N.skel_coin.numCallers + prol.numCallers
      8 + prol.totalBudget +
        (3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
          (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
          qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
          25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd +
          coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20) +
        (18 * E.Q_P_tot + guardChainB0 ℓ qep qInst n (31 * sessionCostSum ℓ qep qInst)) +
        abortOnceCost w ℓ (guardQLenMax w ℓ qep qInst n) + 16 ≤ sessionTimeH ℓ qep qInst T_ki n := by
    intro cBase
    have hStage2 : 3 + stageInStepBound w inMode + coinPhaseCost w (cBase + 5) R'.tInit Q_init +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPre Q_pre + 11 * nAns_in + 45) +
        (10 + coinPhaseCost w (cBase + 5) R'.tRes Q_res) +
        qF * (21 * n_in + coinPhaseCost w (cBase + 5) R'.tPost Q_post + 20) +
        25 + coinPhaseCost w (cBase + 5) R'.tCD Q_cd + coinPhaseCost w (cBase + 5) R'.tFin Q_fin + 20 ≤
        218912 * c_map + 6 * (2 ^ 40 * (q + 3) ^ 2) + 54 * 2 ^ 28 * (q + 3) ^ 2 +
          3 * 2 ^ 24 * (q + 2) * (ℓ + 1) + 6456 * ((q + 3) * (nIO + 1)) + 36282 := by
      dsimp only [R', tighten2]
      have hCI  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tInit) G_geom.hw_hi (by omega) hbI
      have hCPr := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tPre) G_geom.hw_hi (by omega) hbPr
      have hCR  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tRes) G_geom.hw_hi (by omega) hbR
      have hCPo := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tPost) G_geom.hw_hi (by omega) hbPo
      have hCCD := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tCD) G_geom.hw_hi (by omega) hbC
      have hCF  := flatChain_coinPhaseCost_le (w := w) (c := cBase + 5) (T₀ := tFin) G_geom.hw_hi (by omega) hbF
      have hMPr := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hCPr (21 * n_in)) (11 * nAns_in)) 45)
      have hSplitPr : qF * (21 * n_in + (3 * tPre + 20000 * Q_pre.qPrim + 36 * Q_pre.wPrimExtra + 20) + 11 * nAns_in + 45) =
          qF * (21 * n_in + 11 * nAns_in + 65) + qF * (3 * tPre) + qF * (20000 * Q_pre.qPrim) + qF * (36 * Q_pre.wPrimExtra) := by ring
      rw [hSplitPr] at hMPr
      have hMPo := Nat.mul_le_mul_left qF (Nat.add_le_add_right (Nat.add_le_add_left hCPo (21 * n_in)) 20)
      have hSplitPo : qF * (21 * n_in + (3 * tPost + 20000 * Q_post.qPrim + 36 * Q_post.wPrimExtra + 20) + 20) =
          qF * (21 * n_in + 40) + qF * (3 * tPost) + qF * (20000 * Q_post.qPrim) + qF * (36 * Q_post.wPrimExtra) := by ring
      rw [hSplitPo] at hMPo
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
      have hChildQ : qF * (42 * n_in + 11 * nAns_in + 105) ≤ 168 * ((q + 3) * (nIO + 1)) + 54 * 2 ^ 28 * (q + 3) ^ 2 :=
        le_trans (Nat.mul_le_mul (by omega : qF ≤ q + 3) (by dsimp [nIO] at hnInSplit ⊢; omega : 42 * n_in + 11 * nAns_in + 105 ≤ 168 * (nIO + 1) + 54 * 2 ^ 28 * (q + 3))) (by exact (by ring : _ = _).le)
      have hJoin : qF * (21 * n_in + 11 * nAns_in + 65) + qF * (21 * n_in + 40) = qF * (42 * n_in + 11 * nAns_in + 105) := by ring
      omega
    exact flatChainClose_time_le (c_map := c_map) (aC := 218912) (aQ := 6) (a28 := 54) (aL := 3) (aN := 6456) (aConst := 36282)
      E.hqInst E.hℓ hcAccLe (by decide) (by omega) (by omega) (by decide) (by have := j.isLt; omega) (by decide)
      (E.hProl_coin_totalBudget (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime) hStage2 hSlackLe
  have hD_le : natFieldBits E.r_base + prol.instrBitsBound + N.skel_coin.instrBitsBound +
      relocTransducer2BitsCoinTight R' +
      500 * stageInCodeLen w inMode + 500 * (616 + 2 * (N.skel_coin.numCallers + prol.numCallers)) +
      500 + 1090000 ≤ D_H := by
    have hIB := N.hInstrBits_coin; have hDescB := E.hDescBase
    have hReloc' : relocTransducer2BitsCoinTight R' ≤ c_reloc := hReloc
    dsimp only [prol] at hCBLe ⊢; clear * - hIB hProlIB hDescB hReloc' hInCodeLe hCBLe hDTarget; omega
  exact flat_mprimCoinLeaf_close E.hPtLe MP E.hP E.hSpqr E.J E.hJ1 E.hJ2
    (E.hProlSim_coin (j.val + 1) j.isLt N.skel_coin.numCallers hCallerLe58 chainExtraTime)
    (fun p hp rc => by
      rw [← hToInEq p hp rc]
      exact coin2_sim_eq_runCoin2 (P := E.P_args) (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr)
        S_c2 htI htPr htR htPo htC htF hQP p.2 (N.hEq_coin p hp ()) rc)
    hQPrim hTgt hEqG hT_le hQ_le hD_le

end WithBaseEnv

end FlatChainEngine

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3
