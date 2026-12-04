/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
-- proof-setup: allow-public-import (AdvKMPrimLinkB / AdvKMPrimLinkBSlack / KeyIndMPrimTransducerLinksSlack / SessLeafMPrimBoundB in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
-- proof-setup: allow-public-import (SessionPrefixChainInLeafClassesSlack in exported sessLeafMPrimBoundB_of_linear_and_sessFamSlack signature)
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
-- proof-setup: allow-public-import (CompiledHaltedPrefixFlatForNative in exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
-- proof-setup: allow-public-import (CompiledHaltedKindForNativeAt / CompiledHaltedKindForNativeLinear in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink
-- proof-setup: allow-public-import (CompiledHaltedPrefixWordsForNative / CompiledHaltedPrefixWordsForNativeLinear in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
-- proof-setup: allow-public-import (Form1KeyIndForAbstract in exported parametric signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (SessionRAMLinkWAbs in exported sessLeafMPrimBoundB_of_linear_and_sessFamSlack signature)
public import Computational.Proofs.WordRAM.Session.LinkSlices
-- proof-setup: allow-public-import (Classes / WFits in exported sessLeafMPrimBoundB_of_linear_and_sessFamSlack signature)
public import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec
import Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
import Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.SessionHeadlineClosed

/-!
# Tightened Multi-Session Composition Advice Cap (`2 ^ 58` → `2 ^ 36`, `ModelTightAdviceClosed`)

**Untrusted, proofs only** (`Computational/Proofs/` only, `0B` diff in `Computational/Specifications/`
or `Computational/Theorems/`, `std3` axioms only, `0` `sorry`, `0` option raises).

Combines the exact unlifted-AST / `N₀ = 2 ^ 25` compiler `descBits` bounds from
`CompTightDescBits` with the unconditional halted-execution closures (`HaltedKindP6Closed`,
`HaltedPrefixReachSOKDClose`, `HaltedPrefixDynXOnline`, `HaltedPrefixWordsClose`,
`SessionHeadlineClosed`, `CanonKiHeadlineClosed`, `ShcrMPrimExec`) to tighten the multi-session
composition advice budget across **all** `ℓ : ℕ` and `64 ≤ w ≤ 192` (zero `ramWireMax`, zero `h8Q`):

* **`#66` (`kindRed`):** `descBits ≤ 2 ^ 26`, `256 * descBits ≤ 2 ^ 34`,
  `250 * descBits + 2 ^ 18 ≤ 2 ^ 34` (`k_kind = 34`, down `2 ^ 24×` from `2 ^ 58`):
  - `compiledHaltedKindForNativeAt_tight34_closed` (`2 ^ 34`) & `_tight36_closed` (`2 ^ 36`)
  - `advKMPrimLinkBSlack_tight34_closed` (`2 ^ 34`) & `_tight36_closed` (`2 ^ 36`)
  - `advKMPrimLinkB_tight34_closed` (`2 ^ 34`) & `_tight36_closed` (`2 ^ 36`)
* **`#67` (`prefixRedG`):** `descBits ≤ 2 ^ 28`, `256 * descBits ≤ 2 ^ 36`,
  `250 * descBits + 2 ^ 21 ≤ 2 ^ 36` (`k_comp = 36`, down `2 ^ 22×` from `2 ^ 58`):
  - `compiledHaltedPrefixWordsForNative_tight36_closed` (`2 ^ 36`)
  - `sessLeafMPrimBoundB_tight36_closed` (`2 ^ 36`, `sessionAdviceBudget`)
* **Top-level Multi-Session Model Composition Lemma 3 (`ModelSecureAbstractAt`):**
  - `modelSecureAbstractAt_of_form1_directLinksBound`: fully `(D_comp, D_ki, D_sess)`-parametric
    Lemma 3 bridge.
  - `modelSecureAbstractAt_36_of_sess`: `D_sess`-parametric Lemma 3 closer at `D_comp = 2 ^ 36`,
    `D_ki = keyIndAdviceBudget = 2 ^ 35` (ready to plug in a tightened `D_sess` from `FU-TIGHT-SESS`).
  - `modelSecureAbstractAt_36_35_60_closed`: unconditional `0`-hypothesis
    `ModelSecureAbstractAt (Pt := Pt) (2 ^ 36) keyIndAdviceBudget sessionAdviceBudget S ℓ`.
  - `modelSecureAbstractAt_36_35_60_x25519_closed` + `0`-binder Regime A (`w = 64, n = 2 ^ 20, ℓ = 999999`)
    and `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130, ℓ = 999999`) ground witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env GameCodec Iface Mid TwoStageCostedReduction Ty atomicE2EOps
  atomicPureOps atomicSig prefixCtxT)
open _root_.MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow
  ramLinkFactor ramWireMax)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyInd1KeyRealAdvantage KeyInd1KeyRoAdvantage
  Primitives QueryBudget Setup pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget ramWireMin)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes ComposedAdvantage SessAdv configRefuseEarlyBobCorr modelAdvRun
  modelIface paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (InSecKeyInd1KeyRealMPrim KeyIndMPrimRAMWithin
  ModelKemFailProb ModelPrimBundle ModelSecureAbstractAt SessionGroupAndKemOK evalSessMPrimInSecs
  modelAddrBudget modelAdvKMPrimCap modelSessMPrimCap modelTimeKi modelTimeSess
  pqxdhKeyIndMPrimInSecBoundδ sessionAdviceBudget sessionAnsSlack sessionDescH sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG SessionRAMFamily
  modelRAMTime modelRAMTimeByKind modelWireMin sessionRAMTimeMax sessionWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkB
  AdvKMPrimLinkBSlack AdvKMPrimLinkBSlackSharedRo AdvKMPrimLinkBSlackSharedRoPureAt
  AllBhKiQueriesFit BhMPrimOrGameRAMWithin
  KeyIndMPrimTransducerLinksSlack NestedModelSecureAbstractAt SessLeafMPrimBoundB
  allBhKiQueriesFit_of_allGameQueriesFit allGameQueriesFit_mono
  allGameQueriesFit_of_gameAdvRAMWithinAt deqOnAnsPred keyInd1KeyReal_advantage_eq_of_deqOnAnsAt
  keyIndRo_le_of_form1_slack le_inSecKeyInd1KeyRealMPrim modelTimeKi_le_comp_part
  n_le_sessionIOBound pr_kemFailBad_eq_modelKemFailProb ramWidthOK_pqxdh_of_modelAddrBudget
  sessLeafPredsBounded_evalSessMPrimInSecs_eqOn sessMPrimLeafPredsEqOn
  sessionBoundScalar_eq_sessionAbstractBound sessionCostSum_mono toScalarVals)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
  (SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedKindWideTransducer_raw_len_and_descBits haltedPrefixGuarded_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
  (haltedKindWideTransducer_descBits_tight haltedPrefixGuarded_descBits_tight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  haltedKindWideTransducer_bundle haltedKindWideTransducer_noHkdf mprimMinBudget
  mprimMinBudget_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (composedAdvantage_le_sessionTracked_add_kemFail sessionTracked_bias_le_redsHalted
   targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
  (guarded_XS1_online_trackA_le guarded_XS2_online_trackA_le prefix_XF_reach2_trackAInv_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv PrefixRed2ShortKeysInvG
   haltedPurePrefixRed2Guarded_phases_pres_shortKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (guardPurePrefixRed2 haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
  (GuardedPrefixReachTightOKFor PrefixPhasesCompFitsWFor PrefixReach1Tight PrefixReach2Tight
   PrefixReachPTight PrefixReachPTightEx prefixReachTight_reach_ok tight_bundle_qcs)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
  (prefixHeadroom_of_hyps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  haltedPurePrefixRed2Sat_sigma_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
  (prefixSessMPrimRAMWithinSlack_of_execSlack)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
  (CompiledHaltedPrefixFlatForNative PrefixFits6TightFor PrefixReachTightGenFor
   PrefixTrackATightObligations compiledHaltedPrefixFlatForNative_of_trackATight
   compiledHaltedPrefixWordsForNativeAt_of_trackATight
   compiledHaltedPrefixWordsForNativeLinear_of_trackATight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
  (kindChainWithin_to_modelAdvKLink kindObsChain_to_modelAdvKLink)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff liftPureRed2 prefixLiftIface support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink
  (CompiledHaltedKindForNativeAt CompiledHaltedKindForNativeLinear
  CompiledHaltedKindForNativeLinearNoHkdf advKMPrimLinkBSlackSharedRoPureAt_of_compiledLinear
  advKMPrimLinkBSlackSharedRo_of_compiledLinear
  advKMPrimLinkBSlack_of_compiledAt advKMPrimLinkBSlack_of_compiledLinear
  advKMPrimLinkB_of_compiledAt advKMPrimLinkB_of_compiledLinear)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (deq_bind_of_joint
  reSampR2_joint_prefixRed sessMPrimLeafPredsEqOn_closedW
  sessMixMapsInPreds_dsl_of_sessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExec
  (prefixSessMPrimLinkerSlackLinear_holds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative CompiledHaltedPrefixWordsForNativeLinear)
open Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
  (boolBias_gameRTrackHalted_session_mixAvg_mw_le)
open Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec
  (keyIndMPrimTransducerLinksSlack_le)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (form1KeyIndForAbstract_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMixMapsInPreds ramTime_mono
  ramWidthOK_mono sessionAdvantageMixAvgGMW_le_of_preds)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)
open Computational.Proofs.WordRAM.Session.SessionHeadlineClosed (hSessFamSlack_closed)

/-! ## §1. Tightened `#66` (`kindRed`) Closers (`2 ^ 34` and `2 ^ 36`) -/

/-- **Unconditional tightened `#66` (`kindRed`) compiled transducer closer at `D_comp = 2 ^ 34`**
(`descBits ≤ 2 ^ 26`, `250 * descBits + 2 ^ 18 ≤ 2 ^ 34`), across all `ℓ : ℕ` and `64 ≤ w ≤ 192`. -/
theorem compiledHaltedKindForNativeAt_tight34_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeAt (Pt := Pt) (2 ^ 34) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtW hS hW hSess.plain_bound
  let res := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  have hrc := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh
      hP hSp hSess b qStart qs hqs w n hWin hn hW qcs res
  obtain ⟨_, _, hAdv34, hDesc50⟩ :=
    haltedKindWideTransducer_descBits_tight S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW res hrc
  exact ⟨_, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hAdv34, hSR, hcExec, hBudExec,
    kindChainWithin_to_modelAdvKLink hChain, kindObsChain_to_modelAdvKLink hObs, hB⟩

/-- **Unconditional tightened `#66` (`kindRed`) compiled transducer closer at `D_comp = 2 ^ 36`**
(by monotonicity `2 ^ 34 ≤ 2 ^ 36`). -/
theorem compiledHaltedKindForNativeAt_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeAt (Pt := Pt) (2 ^ 36) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  obtain ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50, hAdv34, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    compiledHaltedKindForNativeAt_tight34_closed (Pt := Pt) S ℓ
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW
  exact ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50,
    hAdv34.trans (by norm_num : (2 : ℕ) ^ 34 ≤ 2 ^ 36),
    hSR, hcExec, hBudExec, hChain, hObs, hB⟩

/-- **Unconditional tightened `AdvKMPrimLinkBSlack` at `D_comp = 2 ^ 34`** (`#66`, down `2 ^ 24×`). -/
theorem advKMPrimLinkBSlack_tight34_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 34) S ℓ :=
  advKMPrimLinkBSlack_of_compiledAt (compiledHaltedKindForNativeAt_tight34_closed S ℓ)

/-- **Unconditional tightened `AdvKMPrimLinkBSlack` at `D_comp = 2 ^ 36`** (`#66`, matching `#67`). -/
theorem advKMPrimLinkBSlack_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 36) S ℓ :=
  advKMPrimLinkBSlack_of_compiledAt (compiledHaltedKindForNativeAt_tight36_closed S ℓ)

/-- **Unconditional tightened `AdvKMPrimLinkB` at `D_comp = 2 ^ 34`** (`#66`, down `2 ^ 24×`). -/
theorem advKMPrimLinkB_tight34_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkB (Pt := Pt) (2 ^ 34) S ℓ :=
  advKMPrimLinkB_of_compiledAt (compiledHaltedKindForNativeAt_tight34_closed S ℓ)

/-- **Unconditional tightened `AdvKMPrimLinkB` at `D_comp = 2 ^ 36`** (`#66`, matching `#67`). -/
theorem advKMPrimLinkB_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkB (Pt := Pt) (2 ^ 36) S ℓ :=
  advKMPrimLinkB_of_compiledAt (compiledHaltedKindForNativeAt_tight36_closed S ℓ)

/-! ## §2. Tightened `#67` (`prefixRedG`) & `SessLeafMPrimBoundB` Closers (`2 ^ 36`) -/

private theorem guardPurePrefixRed2_pi_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_eq {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

private theorem haltedPurePrefixRed2Guarded_pi_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_eq S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (liftPureRed2_pi_eq MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

private theorem reachTightGenFor_conj_short_rp {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot : ℕ}
    {Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool}
    {hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt}
    (hπ : Rp'.π = .opt .nat)
    {cInit cPre cRes cPost}
    (hI : HEq Rp'.init cInit) (hP : HEq Rp'.handlePre cPre)
    (hR : HEq Rp'.resume cRes) (hO : HEq Rp'.handlePost cPost)
    (hShort : PrefixRed2ShortKeysInvG S ℓ w b qStart A Rp' hσ)
    (hTight : GuardedPrefixReachTightOKFor S ℓ MP w nIO hw0 A b qStart k qTot
      cInit cPre cRes cPost) :
    let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
    PrefixReachTightGenFor S ℓ MP w nIO hw0 A qTot
      (fun m s => PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun t pv s => PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun m s => PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s)
      cInit cPre cRes cPost := by
  cases Rp'; dsimp only at hσ hπ hI hP hR hO hShort ⊢
  subst hσ; subst hπ
  have eI := eq_of_heq hI; subst eI
  have eP := eq_of_heq hP; subst eP
  have eR := eq_of_heq hR; subst eR
  have eO := eq_of_heq hO; subst eO
  refine ⟨fun v hv => ⟨hTight.1 v hv, hShort.1 v hv⟩,
    fun m s hm h1 t ht v hv => ?_,
    fun m s hm h1 => ⟨hTight.2.2.1 m s hm h1.1, h1.2⟩,
    fun t pv s hp ht hP' y v hv =>
      ⟨hTight.2.2.2.1 t pv s hp ht hP'.1 y v hv, hShort.2.2.1 s pv y hP'.2 v hv⟩,
    fun m s hm h2 t ht v hv =>
      ⟨hTight.2.2.2.2 m s hm h2.1 t ht v hv, hShort.2.2.2 s _ h2.2 v hv⟩⟩
  have hT := hTight.2.1 m s hm h1.1 t ht v hv
  have hS := hShort.2.1 s _ h1.2 v hv
  rcases v with u | u
  · exact ⟨hT, hS⟩
  · exact ⟨hT, hS⟩

private theorem fits6TightFor_of_phasesCompFitsWFor {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot nInst : ℕ}
    {cInit cPre cCd cRes cPost cFin}
    (hFits : PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot)
      cInit cPre cCd cRes cPost cFin) :
    PrefixFits6TightFor S ℓ MP w nIO hw0 A qTot
      (fun m s => PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun t pv s => PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun m s => PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s)
      cInit cPre cCd cRes cPost cFin :=
  ⟨hFits.1,
    fun m t s ht hm h1 => hFits.2.1 m t s ht hm h1.1,
    fun m s bOut hm h1 => hFits.2.2.1 m s bOut hm h1.1,
    fun t pv s y _ _ hP => hFits.2.2.2.1 pv s y ⟨⟨⟨t, hP.1.1.1⟩, hP.1.1.2⟩, hP.1.2⟩,
    fun m t s ht hm h2 => hFits.2.2.2.2.1 m t s ht hm h2.1,
    fun m s bOut y hm h2 => hFits.2.2.2.2.2 m s bOut y hm h2.1⟩

private theorem exactX_guardPurePrefixRed2_finish_le {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ}
    {J : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {A : AnsPred J} {E : ExtCode (atomicPureOps ℓ Pt)} {EC : ExtCodeC (atomicPureOps ℓ Pt) J}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt)
    {cFinG cFinS : Comp (atomicPureOps ℓ Pt) J [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hG : HEq (guardPurePrefixRed2 S ℓ w Rp).finish cFinG)
    (hS : HEq Rp.finish cFinS)
    {ρ : Env [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]} {B : ℕ}
    (h : exactX A E EC cFinS ρ ≤ B) :
    exactX A E EC cFinG ρ ≤ B := by
  cases Rp; dsimp only [guardPurePrefixRed2] at hσ hG hS ⊢
  subst hσ
  have eG := eq_of_heq hG; subst eG
  have eS := eq_of_heq hS; subst eS
  exact h

private def prefixTrackATightObligations_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixTrackATightObligations S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k :=
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  let hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ nIO :=
    le_trans (by omega : 18 * ℓ + 2 ^ 26 ≤ 18 * ℓ + 2 ^ 28 + 2 ^ 23) H.hnIO_18
  let hReachT :=
    (prefixReachTight_reach_ok S ℓ MP qep w n nIO hS hWin b qStart qs k hPtW hW hℓ
      hcap8ℓ H.hnIO_fit (A := qcs.A) (fun _ _ _ _ h => h)).1
  let hShort :=
    haltedPurePrefixRed2Guarded_phases_pres_shortKeys S ℓ MP qep w hw0 b qStart qDR qInst k qcs.A
  let hFitsT :=
    tight_bundle_qcs S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart qs k hW hℓ
  { Reach1 := fun m s =>
      PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s
    ReachP := fun t pv s =>
      PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s
    Reach2 := fun m s =>
      PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s
    B_orig := 22000
    cXF := 2000
    props :=
      { hR1_canon := fun _ _ h => h.1.1
        hRP_canon := fun _ _ _ h => h.1.1
        hR2_canon := fun _ _ h => h.1.1
        hBudget := by decide
        reach_ok := reachTightGenFor_conj_short_rp
          (haltedPurePrefixRed2Guarded_pi_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
          HEq.rfl HEq.rfl HEq.rfl HEq.rfl hShort hReachT
        fits := fits6TightFor_of_phasesCompFitsWFor hFitsT
        exactX_fin_le := fun m s bOut y hm h2 =>
          exactX_guardPurePrefixRed2_finish_le
            (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
            (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
            HEq.rfl HEq.rfl
            (prefix_XF_reach2_trackAInv_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hnMin
              b qStart qs k m s bOut y hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩)
        exactX_pre_online_le := fun m t s ht hk0 hm h1 =>
          guarded_XS1_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
            b qStart qs k hW m t s ht hk0 hm ⟨h1.1.1.1, ⟨h1.1.1.2.1, h1.2.2⟩, h1.1.1.2.2⟩
        exactX_post_online_le := fun m t s ht hk0 hm h2 =>
          guarded_XS2_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
            b qStart qs k hW m t s ht hk0 hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩ } }

/-- **Unconditional tightened `#67` B2b native prefix-words closer at `D_comp = 2 ^ 36`**
(`descBits ≤ 2 ^ 28`, `250 * descBits + 2 ^ 21 ≤ 2 ^ 36`, down `2 ^ 22×` from `2 ^ 58`),
across all `ℓ : ℕ` and `64 ≤ w ≤ 192` (zero `ramWireMax`, zero `h8Q`). -/
theorem compiledHaltedPrefixWordsForNative_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedPrefixWordsForNative (Pt := Pt) (2 ^ 36) S ℓ :=
  compiledHaltedPrefixWordsForNativeAt_of_trackATight (2 ^ 36) S ℓ
    (fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr hSess b qStart qs _hqs
        w n hWin hnMin hW k _hk =>
      prefixTrackATightObligations_closed S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
        hLaw hPtW hP hSpqr hS hSess.plain_bound hnMin b qStart qs k hW)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun hLaw hPtW _hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr _hSess b qStart qs
        w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ =>
      let h := haltedPrefixGuarded_descBits_tight (Pt := Pt) S ℓ P C K qep decT encT Dh encPt
        hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
      ⟨h.2.2.2, h.2.2.1⟩)

/-- **Unconditional tightened `#67 COMP-SESS-1` `SessLeafMPrimBoundB` closer at
`D_comp = 2 ^ 36` and `sessionAdviceBudget = 2 ^ 60`.** -/
theorem sessLeafMPrimBoundB_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 36) (2 ^ 60) S ℓ :=
  Computational.Proofs.WordRAM.Session.SessionHeadlineClosed.sessLeafMPrimBoundB_closed
    (2 ^ 36) S ℓ (compiledHaltedPrefixWordsForNative_tight36_closed S ℓ)

/-! ## §3. Legacy Nested Parametric & Closed Tightened Lemma 3 (`NestedModelSecureAbstractAt (2 ^ 36) ...`) -/

/-- **Budget-parametric legacy nested Abstract Lemma 3 (`NestedModelSecureAbstractAt D_comp D_ki D_sess S ℓ`)**
directly from `AdvKMPrimLinkBSlack D_comp`, `SessLeafMPrimBoundB D_comp D_sess`,
`Form1KeyIndForAbstract D_ki`, and `KeyIndMPrimTransducerLinksSlack D_ki`. -/
theorem modelSecureAbstractAt_of_form1_directLinksBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hAdvK : AdvKMPrimLinkBSlack (Pt := Pt) D_comp S ℓ)
    (hSessLeaf : SessLeafMPrimBoundB (Pt := Pt) D_comp D_sess S ℓ)
    (hForm1 : Form1KeyIndForAbstract D_ki S)
    (hKiTrans : KeyIndMPrimTransducerLinksSlack (Pt := Pt) D_ki S ℓ) :
    NestedModelSecureAbstractAt (Pt := Pt) D_comp D_ki D_sess S ℓ := by
  intro hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_kem δ_dh hP_crypto hSpqr hKem hSG
    b qStart qs hq32 w n T_A D_A nAns nIO D_B hWin hnMin hW hFitsDB
    qDR qTot MP b_ki T_ki T_prim D_prim T_sess D_sessH cAdvK cSess sessSum
    A hA_inst hA_ram
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEqK⟩ := hPtFixed
    exact fun p => (hEqK p).le.trans hk
  let B_A := modelAdvRun A
  let qInst := Finset.sup (Finset.range qStart) qs
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  have hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    bhTargetAdvPerInstanceBounded_modelAdvRun hA_inst
  have hTgt := targetAdvPerInstanceBounded_of_bh hBh
  have hA_fit : AllGameQueriesFit n B_A :=
    allGameQueriesFit_of_gameAdvRAMWithinAt hA_ram
  have hfitIO : AllGameQueriesFit nIO B_A :=
    allGameQueriesFit_mono (n_le_sessionIOBound ℓ qep n) B_A hA_fit
  have hfitKi : AllBhKiQueriesFit S ℓ n B_A :=
    allBhKiQueriesFit_of_allGameQueriesFit S ℓ n B_A hA_fit
  have hBhRAM : BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_A D_A qTot 0 B_A :=
    BhMPrimOrGameRAMWithin.pureGame rfl (by omega) (n_le_sessionIOBound ℓ qep n) hA_ram
  have hOnline := composedAdvantage_le_sessionTracked_add_kemFail S P C K ℓ qep decT encT A
  obtain ⟨_, _, hDsl⟩ :=
    sessionTracked_bias_le_redsHalted (Pt := Pt) S ℓ P C K qep decT encT
      hP_crypto.toWellFormedPrimitivesδ b qStart qs B_A hTgt
  have hComposedDsl :
      ComposedAdvantage (modelIface (ℓ := ℓ) P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A ≤
        2 * KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
              fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT)
                  ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
          2 * ModelKemFailProb S P C K ℓ qep decT encT A := by
    rw [← pr_kemFailBad_eq_modelKemFailProb]
    exact hOnline.trans (add_le_add hDsl le_rfl)
  have hSessSumLe :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr decT encT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) ≤ sessSum := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt : k < qStart := Finset.mem_range.mp hk
    obtain ⟨St, oa_ram, A_sm_ram, hBiasLe, hMQ_ram, hInP0⟩ :=
      hSessLeaf hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh
        hP_crypto hSpqr hSG b qStart qs hq32 w n T_A D_A 0 hWin hnMin hW hFitsDB
        B_A hBh hfitIO hBhRAM k hk_lt flip
    have hInP : SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k)
        (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
        (fun o => dslMaps (qs k)
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K o.1.1 o.1.2.1 Dh encPt encT decT 0
            qep (qs k)))
        A_sm_ram := by
      rwa [Nat.zero_add] at hInP0
    have hStepSess :=
      boolBias_gameRTrackHalted_session_mixAvg_mw_le (Pt := Pt) ℓ C K Dh encPt encT decT
        hSG.encaps1_total hSG.sym_roundtrip hSG.plain_bound hSG.dh_commutes hSG.x25519_realizes
        hSG.dec_enc hSG.enc_ne_dummy hSG.dh_zero hSG.dh_ker_uniform qep (qs k) (hq32 k hk_lt) δ_dh
        hSG.dh_base_coll oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
        hMQ_ram
    have hCollapse :=
      sessionAdvantageMixAvgGMW_le_of_preds C Dh encPt encT qep (qs k) δ_dh oa_ram
        (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) _ A_sm_ram
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
        (toScalarVals (evalSessMPrimInSecs ℓ Pt MP qep (qs k) w T_sess D_sessH cSess))
        hInP
        (sessLeafPredsBounded_evalSessMPrimInSecs_eqOn ℓ Pt hPtLe MP qep (qs k) w T_sess D_sessH
          cSess)
    rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
    exact hBiasLe.trans (hStepSess.trans hCollapse)
  obtain ⟨T_exec, c_exec, W_exec, advK_ram, hT_sl, hc_sl, hAdvK_mprim, hAdvK_exec, hAdvK_eqOn⟩ :=
    hAdvK hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh
      hP_crypto hSpqr hSG b qStart qs hq32 w n T_A D_A 0 hWin hnMin hW hFitsDB
      B_A hBh hfitIO hfitKi hBhRAM
  have hc_sl' : c_exec ≤ cAdvK := by simpa only [Nat.zero_add] using hc_sl
  have hAdvK_mprim' :
      KeyIndMPrimRAMWithin ℓ Pt S MP w n T_ki D_B b_ki.q_total cAdvK advK_ram.1.run := by
    simpa only [Nat.zero_add] using hAdvK_mprim
  have hAdvK_le :
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        KeyInd1KeyRealAdvantage S P advK_ram.1 :=
    (keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP_crypto hAdvK_eqOn).le
  refine ⟨?_, ?_⟩
  · have hKi1 : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        InSecKeyInd1KeyRealMPrim ℓ Pt S MP w n T_ki D_B b_ki cAdvK :=
      le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim'
    exact hComposedDsl.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hAdvK_le.trans hKi1) zero_le)
        hSessSumLe) le_rfl)
  · intro hnMax ε_ro hRoSound
    have hRoStep : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        KeyInd1KeyRoAdvantage S P advK_ram.1 + ε_ro :=
      hRoSound advK_ram hAdvK_mprim'
    have hW_pq := ramWidthOK_pqxdh_of_modelAddrBudget hW
    have hMinKi : ramWireMin ≤ n := hnMin
    have hKi2 : KeyInd1KeyRoAdvantage S P advK_ram.1 ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim D_prim cAdvK :=
      keyIndRo_le_of_form1_slack hForm1 hKiTrans hLaw hPtFixed hS MP δ_kem hP_crypto hSpqr hKem
        b_ki w n T_ki T_exec D_B cAdvK c_exec W_exec hWin hMinKi hnMax hW_pq hFitsDB
        hT_sl hc_sl' advK_ram hAdvK_exec
    have hKiTot : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim D_prim cAdvK + ε_ro :=
      hRoStep.trans (add_le_add hKi2 le_rfl)
    exact hComposedDsl.trans
      (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (hAdvK_le.trans hKiTot) zero_le) hSessSumLe)
        le_rfl)

/-- **`D_sess`-parametric legacy nested tightened Lemma 3 closer at `D_comp = 2 ^ 36`,
`D_ki = 2 ^ 35`.** -/
theorem modelSecureAbstractAt_36_of_sess {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hSessLeaf : SessLeafMPrimBoundB (Pt := Pt) (2 ^ 36) D_sess S ℓ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 36) (2 ^ 35) D_sess S ℓ :=
  modelSecureAbstractAt_of_form1_directLinksBound (2 ^ 36) (2 ^ 35) D_sess S ℓ
    (advKMPrimLinkBSlack_tight36_closed S ℓ)
    hSessLeaf
    (form1KeyIndForAbstract_closed S)
    (keyIndMPrimTransducerLinksSlack_le (Pt := Pt) (D_ki := 2 ^ 35)
      (Nat.pow_le_pow_right (by decide) (by decide)) S ℓ)

/-- **Unconditional `0`-hypothesis legacy nested tightened Lemma 3 at `(2 ^ 36, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_36_35_60_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 36) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_36_of_sess (2 ^ 60) S ℓ
    (sessLeafMPrimBoundB_tight36_closed S ℓ)

/-- **Unconditional `0`-hypothesis legacy nested tightened Lemma 3 at explicit `(2 ^ 36, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_36_35_60_explicit_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 36) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_36_35_60_closed S ℓ

/-- **Unconditional concrete `X25519Pt` legacy nested tightened Lemma 3 at `(2 ^ 36, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_36_35_60_x25519_closed (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 36) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_36_35_60_explicit_closed S ℓ

/-! ## §4. Closed `0`-Binder Ground `X25519Pt` `ℓ = 999999` Regime A & Regime B Witnesses -/

/-- **Closed `0`-binder ground `X25519Pt` Regime A (`ℓ = 999999`) tightened-advice witness.** -/
theorem modelTightAdviceClosed_witness_regimeA_lmax :
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 36) (2 ^ 35) (2 ^ 60) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 34) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 36) S67 999999 ∧
    CompiledHaltedPrefixWordsForNative (Pt := X25519Pt) (2 ^ 36) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 36) (2 ^ 60) S67 999999 :=
  ⟨modelSecureAbstractAt_36_35_60_x25519_closed _ 999999,
    advKMPrimLinkBSlack_tight34_closed _ 999999,
    advKMPrimLinkBSlack_tight36_closed _ 999999,
    compiledHaltedPrefixWordsForNative_tight36_closed _ 999999,
    sessLeafMPrimBoundB_tight36_closed _ 999999⟩

/-- **Closed `0`-binder ground `X25519Pt` `ramWireMax`-free Regime B (`2 ^ 130 > ramWireMax`,
`ℓ = 999999`) tightened-advice witness.** -/
theorem modelTightAdviceClosed_witness_regimeB_lmax :
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    ramWireMax < 2 ^ 130 ∧
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 36) (2 ^ 35) (2 ^ 60) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 34) S67 999999 ∧
    CompiledHaltedPrefixWordsForNative (Pt := X25519Pt) (2 ^ 36) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 36) (2 ^ 60) S67 999999 :=
  ⟨by unfold ramWireMax; decide,
    modelSecureAbstractAt_36_35_60_x25519_closed _ 999999,
    advKMPrimLinkBSlack_tight34_closed _ 999999,
    compiledHaltedPrefixWordsForNative_tight36_closed _ 999999,
    sessLeafMPrimBoundB_tight36_closed _ 999999⟩

/-! ## §5. Phase-2 Linear-Relocation Closers (`2 ^ 26` for `#66` & `2 ^ 28` for `#67` / Lemma 3) -/

/-- **Unconditional Phase-2 `#66` (`kindRed`) linear-relocation closer at `D_comp = 2 ^ 26` (`8 MiB`)**
(`kindPhaseLenSum ≤ 600203`, `descBits ≤ 64030312 ≤ 2 ^ 26`, `KindRelocLinearOK R_kind (2 ^ 26)`),
across all `ℓ : ℕ` and `64 ≤ w ≤ 192`. -/
theorem compiledHaltedKindForNativeLinear_tight26_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeLinear (Pt := Pt) (2 ^ 26) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtW hS hW hSess.plain_bound
  let res := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  have hrc := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh
      hP hSp hSess b qStart qs hqs w n hWin hn hW qcs res
  obtain ⟨_, _, _, hDesc50, hLin26⟩ :=
    haltedKindWideTransducer_raw_len_and_descBits S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW res hrc
  exact ⟨_, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hLin26, hSR, hcExec, hBudExec,
    kindChainWithin_to_modelAdvKLink hChain, kindObsChain_to_modelAdvKLink hObs, hB⟩

/-- **Unconditional Phase-2 `#66` (`kindRed`) linear-relocation closer at `D_comp = 2 ^ 28` (`32 MiB`)**
(by monotonicity `2 ^ 26 ≤ 2 ^ 28`). -/
theorem compiledHaltedKindForNativeLinear_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeLinear (Pt := Pt) (2 ^ 28) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  obtain ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50, hLin26, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    compiledHaltedKindForNativeLinear_tight26_closed (Pt := Pt) S ℓ
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW
  exact ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50,
    hLin26.mono (by norm_num : (2 : ℕ) ^ 26 ≤ 2 ^ 28),
    hSR, hcExec, hBudExec, hChain, hObs, hB⟩

/-- **Unconditional Phase-2 `AdvKMPrimLinkBSlack` at `D_comp = 2 ^ 26` (`8 MiB`, `#66`, down `2 ^ 32×` from `2 ^ 58`).** -/
theorem advKMPrimLinkBSlack_tight26_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 26) S ℓ :=
  advKMPrimLinkBSlack_of_compiledLinear (compiledHaltedKindForNativeLinear_tight26_closed S ℓ)

/-- **Unconditional Phase-2 `AdvKMPrimLinkBSlack` at `D_comp = 2 ^ 28` (`32 MiB`, matching `#67`).** -/
theorem advKMPrimLinkBSlack_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 28) S ℓ :=
  advKMPrimLinkBSlack_of_compiledLinear (compiledHaltedKindForNativeLinear_tight28_closed S ℓ)

/-- **Unconditional Phase-2 `#66` (`kindRed`) shared-RO linear-relocation closer at
`D_comp = 2 ^ 26` (`8 MiB`)**, pairing `compiledHaltedKindForNativeLinear_tight26_closed` with
`haltedKindWideTransducer_noHkdf`. -/
theorem compiledHaltedKindForNativeLinearNoHkdf_tight26_closed {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeLinearNoHkdf (Pt := Pt) (2 ^ 26) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtW hS hW hSess.plain_bound
  let res := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  have hrc := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW hObl
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh
      hP hSp hSess b qStart qs hqs w n hWin hn hW qcs res
  obtain ⟨_, _, _, hDesc50, hLin26⟩ :=
    haltedKindWideTransducer_raw_len_and_descBits S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW res hrc
  have hNoHkdf := haltedKindWideTransducer_noHkdf S ℓ MP qep w n hWin b qStart qs hW qcs res
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtW
    exact fun p => (hEq p).le.trans hk
  exact ⟨_, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hLin26, hSR, hcExec, hBudExec,
    kindChainWithin_to_modelAdvKLink hChain, kindObsChain_to_modelAdvKLink hObs, hB,
    mprimMinBudget ℓ, fun q => Nat.min_le_right _ _,
    mprimMinBudget_shortAnsAt ℓ Pt hPtLe MP hP hSp, hNoHkdf⟩

/-- **Unconditional Phase-2 `#66` (`kindRed`) shared-RO linear-relocation closer at
`D_comp = 2 ^ 28` (`32 MiB`)** (by monotonicity `2 ^ 26 ≤ 2 ^ 28`). -/
theorem compiledHaltedKindForNativeLinearNoHkdf_tight28_closed {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedKindForNativeLinearNoHkdf (Pt := Pt) (2 ^ 28) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
    w n hWin hn nIO hW
  obtain ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50, hLin26, hSR, hcExec, hBudExec, hChain, hObs,
      hB, hNoHkdf⟩ :=
    compiledHaltedKindForNativeLinearNoHkdf_tight26_closed (Pt := Pt) S ℓ
      hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs
      w n hWin hn hW
  exact ⟨R, S_R, T_R, c_R, W_R, hrLe, hDesc50,
    hLin26.mono (by norm_num : (2 : ℕ) ^ 26 ≤ 2 ^ 28),
    hSR, hcExec, hBudExec, hChain, hObs, hB, hNoHkdf⟩

/-- **Unconditional Phase-2 shared-RO `AdvKMPrimLinkBSlackSharedRo` at `D_comp = 2 ^ 28` (`32 MiB`).** -/
theorem advKMPrimLinkBSlackSharedRo_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlackSharedRo (Pt := Pt) (2 ^ 28) S ℓ :=
  advKMPrimLinkBSlackSharedRo_of_compiledLinear
    (compiledHaltedKindForNativeLinearNoHkdf_tight28_closed S ℓ)

/-- **Unconditional Phase-2 per-query-budget pure-game shared-RO `AdvKMPrimLinkBSlackSharedRoPureAt`
at `D_comp = 2 ^ 28` (`32 MiB`).** -/
theorem advKMPrimLinkBSlackSharedRoPureAt_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlackSharedRoPureAt (Pt := Pt) (2 ^ 28) S ℓ :=
  advKMPrimLinkBSlackSharedRoPureAt_of_compiledLinear
    (compiledHaltedKindForNativeLinearNoHkdf_tight28_closed S ℓ)

/-- **Unconditional Phase-2 `AdvKMPrimLinkB` at `D_comp = 2 ^ 26` (`8 MiB`, `#66`).** -/
theorem advKMPrimLinkB_tight26_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkB (Pt := Pt) (2 ^ 26) S ℓ :=
  advKMPrimLinkB_of_compiledLinear (compiledHaltedKindForNativeLinear_tight26_closed S ℓ)

/-- **Unconditional Phase-2 `AdvKMPrimLinkB` at `D_comp = 2 ^ 28` (`32 MiB`, matching `#67`).** -/
theorem advKMPrimLinkB_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkB (Pt := Pt) (2 ^ 28) S ℓ :=
  advKMPrimLinkB_of_compiledLinear (compiledHaltedKindForNativeLinear_tight28_closed S ℓ)

/-- **Unconditional Phase-2 `#67` B2b native prefix-words linear-relocation closer at
`D_comp = 2 ^ 28` (`32 MiB`, down `2 ^ 30×` from `2 ^ 58`)** (`prefPhaseLenSum ≤ 2183506`,
`descBits ≤ 229691774 ≤ 2 ^ 28`, `PrefRelocLinearOK R (2 ^ 28)`), across all `ℓ : ℕ` and
`64 ≤ w ≤ 192` (zero `ramWireMax`, zero `h8Q`). -/
theorem compiledHaltedPrefixWordsForNativeLinear_tight28_closed {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedPrefixWordsForNativeLinear (Pt := Pt) (2 ^ 28) S ℓ :=
  compiledHaltedPrefixWordsForNativeLinear_of_trackATight (2 ^ 28) S ℓ
    (fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr hSess b qStart qs _hqs
        w n hWin hnMin hW k _hk =>
      prefixTrackATightObligations_closed S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
        hLaw hPtW hP hSpqr hS hSess.plain_bound hnMin b qStart qs k hW)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun hLaw hPtW _hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr _hSess b qStart qs
        w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ =>
      let h := haltedPrefixGuarded_raw_len_and_descBits (Pt := Pt) S ℓ P C K qep decT encT Dh encPt
        hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
      ⟨h.2.2.2.1, h.2.2.2.2⟩)

/-- **Unconditional flat-link `#67` B2b native prefix closer (`compiledHaltedPrefixFlatForNative_tight28_closed`):**
exports `CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ` with `descBits ≤ 229691774`,
`PrefRelocLinearOK R (2 ^ 28)`, `PrefixCountChainWithin`, exact `flatPrefixQBufOK1/2`, and
`PrefixChainHonestPauseOK`. -/
theorem compiledHaltedPrefixFlatForNative_tight28_closed {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ :=
  compiledHaltedPrefixFlatForNative_of_trackATight S ℓ
    (fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr hSess b qStart qs _hqs
        w n hWin hnMin hW k _hk =>
      prefixTrackATightObligations_closed S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
        hLaw hPtW hP hSpqr hS hSess.plain_bound hnMin b qStart qs k hW)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun hLaw hPtW _hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr _hSess b qStart qs
        w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ =>
      let h := haltedPrefixGuarded_raw_len_and_descBits (Pt := Pt) S ℓ P C K qep decT encT Dh encPt
        hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
      ⟨h.2.2.2.1, h.2.1, h.2.2.2.2⟩)

private theorem sessionWireMin_le_nIO_p2 {ℓ qep n : ℕ} (hn : modelWireMin ≤ n) :
    sessionWireMin ≤ sessionIOBound ℓ qep n := by
  have _ : sessionWireMin ≤ n := hn
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

private theorem ramWidthOK_sessChain_of_modelAddrBudget_p2 {S : Setup} {ℓ qep : ℕ}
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

private theorem ramWidthOK_sess_nIO_of_modelAddrBudget_p2 {S : Setup} {ℓ qep : ℕ}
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

private theorem fwdU_inr_zero_p2 {ιW : Type} {W : OracleSpec ιW}
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hp0 : ∀ u, ¬ pOut (.inl u)) (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP pOut 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) :
    OracleComp (unifSpec + W) _).IsQueryBoundP pOut 0
  rw [isQueryBoundP_query_iff]
  exact fun h => absurd h (hp0 u)

/-- **Linear-relocation `#67 COMP-SESS-1` `SessLeafMPrimBoundB` assembly** (parametric in BOTH
`D_comp` and `D_sess`, zero edits to `HaltedPrefixPrologueSub.lean`): plugs in
`PrefixSessExec.prefixSessMPrimLinkerSlackLinear_holds` and `TrackHaltedHonestAns.gameRTrackHaltedHonestAns_holds`. -/
theorem sessLeafMPrimBoundB_of_linear_and_sessFamSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixWordsForNativeLinear (Pt := Pt) D_comp S ℓ)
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
  have hnSessIO : sessionWireMin ≤ nIO := sessionWireMin_le_nIO_p2 hnMin
  have hqk_le : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hW_sessIO : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) nIO) nIO :=
    ramWidthOK_sess_nIO_of_modelAddrBudget_p2 hk hW
  have hW_chain : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO :=
    ramWidthOK_sessChain_of_modelAddrBudget_p2 hW
  have hcSess_eq : c_pref + sessionPrimCap ℓ qep qInst = cSess := by
    dsimp only [c_pref, cSess, qInst]
    unfold modelSessMPrimCap
    dsimp only
    omega
  obtain ⟨_WF, D_sess_fam, _Kc, _hSessLinkF, hChain⟩ := hSessFamSlack hSG.plain_bound hLaw hPtFixed
  obtain ⟨St, oa_ram, A_sm_ram, hPrefExec, hDeq_rs_ram⟩ :=
    prefixSessMPrimLinkerSlackLinear_holds (Pt := Pt) D_comp S ℓ
      hComp hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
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
        (fwdU_inr_zero_p2 fun _ h => by simp at h)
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
      exact (gameRTrackHaltedHonestAns_holds (Pt := Pt) ℓ C K idA₁ idB₁ qep (qs k) (hq32 k hk)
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

/-- **`D_sess`-parametric Phase-2 `#67` `SessLeafMPrimBoundB` closer at `D_comp = 2 ^ 28` (`32 MiB`):**
ready to plug in a tightened session leaf family from `FU-TIGHT-SESS`. -/
theorem sessLeafMPrimBoundB_tight28_of_sessFamSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess : ℕ) (S : Setup) (ℓ : ℕ)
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
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 28) D_sess S ℓ :=
  sessLeafMPrimBoundB_of_linear_and_sessFamSlack (2 ^ 28) D_sess S ℓ
    (compiledHaltedPrefixWordsForNativeLinear_tight28_closed S ℓ) hSessFamSlack

/-- **Unconditional Phase-2 `#67 COMP-SESS-1` `SessLeafMPrimBoundB` closer at
`D_comp = 2 ^ 28` (`32 MiB`) and legacy `D_sess = 2 ^ 60`.** -/
theorem sessLeafMPrimBoundB_tight28_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 28) (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_tight28_of_sessFamSlack (2 ^ 60) S ℓ
    (hSessFamSlack_closed (Pt := Pt) ℓ)

/-- **`D_sess`-parametric Phase-2 legacy nested tightened Lemma 3 closer at `D_comp = 2 ^ 28` (`32 MiB`),
`D_ki = 2 ^ 35`.** -/
theorem modelSecureAbstractAt_28_of_sess {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hSessLeaf : SessLeafMPrimBoundB (Pt := Pt) (2 ^ 28) D_sess S ℓ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 28) (2 ^ 35) D_sess S ℓ :=
  modelSecureAbstractAt_of_form1_directLinksBound (2 ^ 28) (2 ^ 35) D_sess S ℓ
    (advKMPrimLinkBSlack_tight28_closed S ℓ)
    hSessLeaf
    (form1KeyIndForAbstract_closed S)
    (keyIndMPrimTransducerLinksSlack_le (Pt := Pt) (D_ki := 2 ^ 35)
      (Nat.pow_le_pow_right (by decide) (by decide)) S ℓ)

/-- **Unconditional `0`-hypothesis Phase-2 legacy nested tightened Lemma 3 at `(2 ^ 28, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_28_35_60_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 28) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_28_of_sess (2 ^ 60) S ℓ
    (sessLeafMPrimBoundB_tight28_closed S ℓ)

/-- **Unconditional `0`-hypothesis Phase-2 legacy nested tightened Lemma 3 at explicit `(2 ^ 28, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_28_35_60_explicit_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := Pt) (2 ^ 28) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_28_35_60_closed S ℓ

/-- **Unconditional concrete `X25519Pt` Phase-2 legacy nested tightened Lemma 3 at `(2 ^ 28, 2 ^ 35, 2 ^ 60)`.** -/
theorem modelSecureAbstractAt_28_35_60_x25519_closed (S : Setup) (ℓ : ℕ) :
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 28) (2 ^ 35) (2 ^ 60) S ℓ :=
  modelSecureAbstractAt_28_35_60_explicit_closed S ℓ

/-- **Closed `0`-binder ground `X25519Pt` Phase-2 Regime A (`ℓ = 999999`) witness.** -/
theorem modelTightAdviceClosed_phase2_witness_regimeA_lmax :
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 28) (2 ^ 35) (2 ^ 60) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 26) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 28) S67 999999 ∧
    CompiledHaltedPrefixWordsForNativeLinear (Pt := X25519Pt) (2 ^ 28) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 28) (2 ^ 60) S67 999999 :=
  ⟨modelSecureAbstractAt_28_35_60_x25519_closed _ 999999,
    advKMPrimLinkBSlack_tight26_closed _ 999999,
    advKMPrimLinkBSlack_tight28_closed _ 999999,
    compiledHaltedPrefixWordsForNativeLinear_tight28_closed _ 999999,
    sessLeafMPrimBoundB_tight28_closed _ 999999⟩

/-- **Closed `0`-binder ground `X25519Pt` Phase-2 `ramWireMax`-free Regime B
(`2 ^ 130 > ramWireMax`, `ℓ = 999999`) witness.** -/
theorem modelTightAdviceClosed_phase2_witness_regimeB_lmax :
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    ramWireMax < 2 ^ 130 ∧
    NestedModelSecureAbstractAt (Pt := X25519Pt) (2 ^ 28) (2 ^ 35) (2 ^ 60) S67 999999 ∧
    AdvKMPrimLinkBSlack (Pt := X25519Pt) (2 ^ 26) S67 999999 ∧
    CompiledHaltedPrefixWordsForNativeLinear (Pt := X25519Pt) (2 ^ 28) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 28) (2 ^ 60) S67 999999 :=
  ⟨by unfold ramWireMax; decide,
    modelSecureAbstractAt_28_35_60_x25519_closed _ 999999,
    advKMPrimLinkBSlack_tight26_closed _ 999999,
    compiledHaltedPrefixWordsForNativeLinear_tight28_closed _ 999999,
    sessLeafMPrimBoundB_tight28_closed _ 999999⟩

end Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
