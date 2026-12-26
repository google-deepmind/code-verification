/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.AbstractBridge -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.DslMaps

/-!
# Bridge from Halted Form-1 Composition to Abstract Word-RAM Lemma 3 (`Composition/AbstractBridge`)

Untrusted, proofs only (`Computational/Proofs/`). Derives `ModelSecureAbstractAt` from halted
Form-1 / direct-DSL word-RAM links, answer-restricted equivalence congruences, and `NoMPrimHkdfFree`
shared-RO reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum eqOnAnsAt
  evalOracleRAM linkOverhead ramLinkFactor ramLoad ramProgramBits ramStepWithin ramWireMax
  restrictAnsAt specAnsAt supportAnsAt unpackWords)
open _root_.MainSecurity.RAMBound (ramTime)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemDeltaCorrect KemShCr KemShCrAdv KeyInd1KeyRealAdvantage
  KeyInd1KeyRoAdvantage KeyIndAdversary KeyIndQuery KeyIndResponse KeyIndState PrimQuery Primitives
  QueryBudget Setup evalHkdfOrRo gdhPrimQueryBudget gdhQueryBudget keyIndPartnerRandKey?
  keyIndSpec kyberPkLen pqxdhKeyInd1KeyExpForHandshake pqxdhKeyInd1KeyExpForShared
  pqxdhKeyInd1KeyRealExp pqxdhKeyIndBoundActive pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  pqxdhKeyIndImpl1KeyRo primImpl primImplSharedHkdf primQueryBudget recordKeyIndResp registerAdvKey
  runKeyIndInitiate sampleBytes32 sampleDRKey96 sampleKemKeyGen word256ToBytes)
open _root_.SignalPqxdh.Security (keyIndKindCounts pqxdhKeyIndAdvantageBoundActiveδ)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open _root_.CryptoGames (MACScheme PRFPRNG WireAEAD)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalAead (SerializedIdentityKeys)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey SignalHeader)
open _root_.CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (lChainPRG lMultiWireRedOfIds lSaltPRF32 lWire)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes ComposedAdvantage ModelAdversaryPerInstanceBounded SessAdv
  bhE2ECostBudgetByKindN bhE2ECostBudgetMin composedSpec configRefuseEarlyBobCorr
  fsRatchetCostBudgetN keyIndReductionBudget modelAdvRun modelIface paramsIdsWithSpqr
  ratchetCostBudgetN ratchetFsAdapterBudgetN sessionSchemeFixedSpk stageOneAsProbComp
  v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (BhGA CkaGA GapDhMPrimRAMWithin GapSigMPrimRAMWithin
  InSecGapDhMPrim InSecGapSigMPrim InSecKemShCrMPrim InSecKeyInd1KeyRealMPrim
  KemShCrMPrimRAMWithin KeyInd1KeyRealMPrimAdvantage KeyInd1KeyRoMPrimSharedAdvantage
  KeyIndMPrimProgRAMWithin KeyIndMPrimRAMWithin KeyIndRoSoundMPrimAt MPrimGA ModelPrimBundle
  ModelSecureAbstractAt MultiSlotWireGA PrngGA PtPrfGA SaltPrfGA SessInSecValues
  SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin SessionGroupAndKemOK ckaAnsBudget
  evalSessMPrimInSecs fsQA isSharedRoSafeMPrimQuery isSharedRoSafePrimQuery isSharedRoSafeSessOp
  modelAddrBudget modelAdvKMPrimCap modelGameAnsBudget modelSessMPrimCap modelStepCostMin
  modelTimeKi modelTimeSess modelWireMin mprimAnsBudget mprimKeyIndSharedImpl
  multiSlotWireAnsBudget pqxdhKeyInd1KeyRealMPrimExp pqxdhKeyInd1KeyRoMPrimSharedExp
  pqxdhKeyIndMPrimInSecBoundδ prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessionAbstractBound
  sessionAnsSlack sessionCostSum sessionDescH sessionGameAnsBound sessionIOBound sessionWireMin
  simMPrimAdv spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.E2E.RAM (BhG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
  (composedAdvantage_le_sessionTracked_add_two_mul_qDR_mul_delta)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (KeyIndStateShort cka_shortAnsAt_all
  encode_bitvec_len encode_prod_len hkdfDerive96_byte_lens keyIndResponse_shortAns_of_nominal
  keyIndStateShort_empty multiSlotWireChallImpl multiWireBranch_lMultiWireRedOfIds_eq_chall
  multiWireOtcca_shortAnsAt prng_shortAnsAt_all ptPrf_shortAnsAt_all saltPrf_shortAnsAt_all
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (sessionTracked_bias_le_redsHalted targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
  (boolBias_gameRTrackHalted_session_mixAvg_mw_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge (multiWireOtccaAdvantage_congr_branch)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  GdhInHonest KeyIndAdvOK RAMRed2ForAbstract RAMRedForAbstract ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds keyIndNIO pqChalAnsBudget
  pqxdhRAMTimeMin ramWidthOK_mono_time sigChalPreds)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessLeafPreds
  SessLeafPredsBounded SessMixMapsInPreds SessScalarVals fsRatchetCostBudgetN_mono ramTime_mono
  ramWidthOK_mono ratchetCostBudgetN_mono ratchetFsAdapterBudgetN_mono
  sessionAdvantageMixAvgGMW_le_of_preds sessionBoundScalar)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq advCoin
  ckaAdvantage_congr_advEq prfAdvantage_congr_advEq prgAdvantage_congr_prgEq
  prngAdvantage_congr_advEq)

/-! ## 1. `GameAdvRAMWithinAt` and `RAMWidthOK` projections -/

theorem allGameQueriesFit_of_gameAdvRAMWithinAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w n : ℕ} {ansBudget : G.Domain → ℕ} {T Q D : ℕ}
    {oa : OracleComp (unifSpec + G) Bool}
    (h : GameAdvRAMWithinAt G addrBound w n ansBudget T Q D oa) : AllGameQueriesFit n oa := h.2

theorem n_le_sessionIOBound (ℓ qep n : ℕ) : n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

private theorem keyIndNIO_le_sessionIOBound (ℓ qep n : ℕ) : n + 2 ^ 18 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

theorem modelRAMWidthOK_comp_nIO_of_addrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO := by
  intro nIO
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let c₁ := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c₂ := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  have hT₁ : modelRAMTime S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO := by
    change ramTime c₁ qTot nIO ≤ _; exact ramTime_mono (by omega) le_rfl le_rfl
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO := by
    change ramTime c₂ qTot nIO ≤ _; exact ramTime_mono (by omega) le_rfl le_rfl
  refine ramWidthOK_mono ?_ le_rfl hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO] at hT₁ hT₂ ⊢
  unfold modelAddrBudget; dsimp only; omega

theorem sessionCostSum_mono {ℓ qep q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    sessionCostSum ℓ qep q₁ ≤ sessionCostSum ℓ qep q₂ := by
  unfold sessionCostSum
  have h1 : ratchetCostBudgetN (q₁ + 2) (qep + 1) ≤ ratchetCostBudgetN (q₂ + 2) (qep + 1) := ratchetCostBudgetN_mono (by omega) le_rfl
  have h2 : ratchetFsAdapterBudgetN (q₁ + 2) (qep + 1) ≤ ratchetFsAdapterBudgetN (q₂ + 2) (qep + 1) := ratchetFsAdapterBudgetN_mono (by omega) le_rfl
  have h3 : fsRatchetCostBudgetN (q₁ + 2) (qep + 1) ≤ fsRatchetCostBudgetN (q₂ + 2) (qep + 1) := fsRatchetCostBudgetN_mono (by omega) le_rfl
  have h4 : spkHopBudgetA q₁ qep ℓ ≤ spkHopBudgetA q₂ qep ℓ := by
    unfold spkHopBudgetA
    have hlog := Nat.log_mono_right (b := 2) (show q₁ + 1 ≤ q₂ + 1 by omega)
    exact le_min (le_trans (min_le_left _ _) (by gcongr)) (le_trans (min_le_right _ _) (by gcongr))
  have h5 : spkLeakRedUBudgetA q₁ ≤ spkLeakRedUBudgetA q₂ := by unfold spkLeakRedUBudgetA; omega
  change ratchetCostBudgetN (q₁ + 2) (qep + 1) + ratchetFsAdapterBudgetN (q₁ + 2) (qep + 1) +
      fsRatchetCostBudgetN (q₁ + 2) (qep + 1) + spkHopBudgetA q₁ qep ℓ + spkLeakRedUBudgetA q₁ ≤
    ratchetCostBudgetN (q₂ + 2) (qep + 1) + ratchetFsAdapterBudgetN (q₂ + 2) (qep + 1) +
      fsRatchetCostBudgetN (q₂ + 2) (qep + 1) + spkHopBudgetA q₂ qep ℓ + spkLeakRedUBudgetA q₂
  omega

theorem modelTimeKi_le_comp_part (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cBoth := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let nIO := sessionIOBound ℓ qep n
    modelTimeKi S ℓ qep b qStart qs T_A n ≤
      T_A + (4 * ramTime cBoth qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cBoth) := by
  intro qDR qInst qTot cBoth nIO
  have hc : modelStepCostMin S ℓ qep b qStart qs ≤ cBoth :=
    le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  have hrt := ramTime_mono (q₁ := qTot) (n₁ := nIO) hc le_rfl le_rfl
  dsimp only [cBoth, qTot, qDR, qInst, nIO] at hc hrt ⊢
  unfold modelTimeKi; dsimp only; omega

theorem ramWidthOK_pqxdh_of_modelAddrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := modelTimeKi S ℓ qep b qStart qs T_A n
    RAMWidthOK w (16 * pqxdhAddrBudget S b_ki T_ki (n + 2 ^ 18)) (n + 2 ^ 18) := by
  intro b_ki T_ki
  have hKi := modelTimeKi_le_comp_part S ℓ qep b qStart qs T_A n; dsimp only at hKi
  refine ramWidthOK_mono ?_ (keyIndNIO_le_sessionIOBound ℓ qep n) hW
  dsimp only [b_ki, T_ki]; unfold modelAddrBudget pqxdhAddrBudget pqxdhTimeH; dsimp only; omega

/-! ## 2. Answer-restricted equivalence (`deqOnAnsPred`, `deqOnAnsAt`) & advantage congruences -/

@[expose, reducible] def specAnsPred {ι : Type} (spec : OracleSpec ι)
    (P : (q : spec.Domain) → spec.Range q → Prop) : OracleSpec ι :=
  fun q => { a : spec.Range q // P q a }

@[expose] def restrictAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsPred spec P)) where
  toFun
  | .inl u => (query (spec := unifSpec + specAnsPred spec P) (.inl u) :
      OracleComp (unifSpec + specAnsPred spec P) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specAnsPred spec P) (.inr q) :
      OracleComp (unifSpec + specAnsPred spec P) { a : spec.Range q // P q a })

private theorem restrictAnsPred_inl {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) (u : unifSpec.Domain) :
    restrictAnsPred (spec := spec) P (.inl u) =
      (query (spec := unifSpec + specAnsPred spec P) (.inl u) :
        OracleComp (unifSpec + specAnsPred spec P) (unifSpec.Range u)) := rfl

private theorem restrictAnsPred_inr {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) (q : spec.Domain) :
    restrictAnsPred (spec := spec) P (.inr q) =
      Subtype.val <$> (query (spec := unifSpec + specAnsPred spec P) (.inr q) :
        OracleComp (unifSpec + specAnsPred spec P) { a : spec.Range q // P q a }) := rfl

private theorem restrictAnsAt_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) :
    restrictAnsAt (spec := spec) ansBudget (.inr q) =
      Subtype.val <$> (query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansBudget) { a : spec.Range q // ShortAnsAt spec ansBudget q a }) := rfl

@[expose] def eqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsPred (spec := spec) P) oa₁ = simulateQ (restrictAnsPred (spec := spec) P) oa₂

@[expose] def deqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  DEqS (advCoin (specAnsPred spec P))
    (simulateQ (restrictAnsPred (spec := spec) P) oa₁)
    (simulateQ (restrictAnsPred (spec := spec) P) oa₂)

@[expose] def deqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  DEqS (advCoin (specAnsAt spec ansBudget))
    (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₁)
    (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa₂)

theorem deqOnAnsPred.refl {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : deqOnAnsPred P oa oa := DEqS.refl _

theorem deqOnAnsPred.symm {ι : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : deqOnAnsPred P oa₁ oa₂) :
    deqOnAnsPred P oa₂ oa₁ := DEqS.symm h

theorem deqOnAnsPred.trans {ι : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop} {α : Type}
    {oa₁ oa₂ oa₃ : OracleComp (unifSpec + spec) α}
    (h₁ : deqOnAnsPred P oa₁ oa₂) (h₂ : deqOnAnsPred P oa₂ oa₃) :
    deqOnAnsPred P oa₁ oa₃ := DEqS.trans h₁ h₂

theorem deqOnAnsPred.of_eqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : eqOnAnsPred P oa₁ oa₂) :
    deqOnAnsPred P oa₁ oa₂ := by
  unfold deqOnAnsPred; unfold eqOnAnsPred at h; rw [h]; exact DEqS.refl _

theorem deqOnAnsPred.of_advEq {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : AdvEq oa₁ oa₂) :
    deqOnAnsPred P oa₁ oa₂ := fun σ impl hc s => by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact h σ (impl ∘ₛ restrictAnsPred (spec := spec) P)
    (fun n s' => by simpa [advCoin, restrictAnsPred_inl, QueryImpl.compose] using hc n s') s

theorem deqOnAnsAt.refl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    deqOnAnsAt ansBudget oa oa := DEqS.refl _

theorem deqOnAnsAt.symm {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : deqOnAnsAt ansBudget oa₁ oa₂) :
    deqOnAnsAt ansBudget oa₂ oa₁ := DEqS.symm h

theorem deqOnAnsAt.trans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type}
    {oa₁ oa₂ oa₃ : OracleComp (unifSpec + spec) α}
    (h₁ : deqOnAnsAt ansBudget oa₁ oa₂) (h₂ : deqOnAnsAt ansBudget oa₂ oa₃) :
    deqOnAnsAt ansBudget oa₁ oa₃ := DEqS.trans h₁ h₂

theorem deqOnAnsAt.of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) :
    deqOnAnsAt ansBudget oa₁ oa₂ := by
  unfold deqOnAnsAt; unfold eqOnAnsAt at h; rw [h]; exact DEqS.refl _

theorem restrictAnsAt_eq_restrictAnsPred {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    restrictAnsAt (spec := spec) ansBudget =
      restrictAnsPred (spec := spec) (ShortAnsAt spec ansBudget) := by
  apply QueryImpl.ext; intro x; rcases x with _ | _ <;> rfl

private theorem deqOnAnsAt_iff_deqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa₁ oa₂ : OracleComp (unifSpec + spec) α) :
    deqOnAnsAt (spec := spec) ansBudget oa₁ oa₂ ↔
      deqOnAnsPred (spec := spec) (ShortAnsAt spec ansBudget) oa₁ oa₂ := by
  unfold deqOnAnsAt deqOnAnsPred; rw [restrictAnsAt_eq_restrictAnsPred]

theorem deqOnAnsAt.of_advEq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (h : AdvEq oa₁ oa₂) :
    deqOnAnsAt ansBudget oa₁ oa₂ :=
  (deqOnAnsAt_iff_deqOnAnsPred ansBudget oa₁ oa₂).2 (deqOnAnsPred.of_advEq _ h)

private def restrictImplPredStateT {ι ιOut σ : Type} {spec : OracleSpec ι}
    {specOut : OracleSpec ιOut} (P : (q : spec.Domain) → spec.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl spec (StateT σ (OracleComp specOut)))
    (hFit : ∀ q s, Inv s → ∀ x ∈ support ((impl q).run s), P q x.1 ∧ Inv x.2) :
    QueryImpl (specAnsPred spec P) (StateT { s : σ // Inv s } (OracleComp specOut)) :=
  QueryImpl.mk fun q ⟨s, hs⟩ =>
    (fun x => (⟨x.1.1, (hFit q s hs x.1 x.2).1⟩, ⟨x.1.2, (hFit q s hs x.1 x.2).2⟩)) <$>
      MonadAttach.attach ((impl q).run s)

private theorem restrictImplPredStateT_apply {ι ιOut σ : Type} {spec : OracleSpec ι}
    {specOut : OracleSpec ιOut} (P : (q : spec.Domain) → spec.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl spec (StateT σ (OracleComp specOut)))
    (hFit : ∀ q s, Inv s → ∀ x ∈ support ((impl q).run s), P q x.1 ∧ Inv x.2)
    (q : (specAnsPred spec P).Domain) (s : { s : σ // Inv s }) :
    (restrictImplPredStateT P Inv impl hFit q).run s =
      (fun x => (⟨x.1.1, (hFit q s.1 s.2 x.1 x.2).1⟩, ⟨x.1.2, (hFit q s.1 s.2 x.1 x.2).2⟩)) <$>
        MonadAttach.attach ((impl q).run s.1) := rfl

private theorem simulateQ_stateT_oracle_factor_restrictAnsPred {ι ιOut σ α : Type}
    {spec : OracleSpec ι} {specOut : OracleSpec ιOut}
    (P : (q : spec.Domain) → spec.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl spec (StateT σ (OracleComp specOut)))
    (hFit : ∀ q s, Inv s → ∀ x ∈ support ((impl q).run s), P q x.1 ∧ Inv x.2)
    (oa : OracleComp (unifSpec + spec) α) (s : { s : σ // Inv s })
    (coinL : QueryImpl unifSpec (OracleComp specOut)) :
    ((simulateQ (coinL.liftTarget (StateT σ (OracleComp specOut)) + impl) oa).run s.val) =
      (fun p => (p.1, p.2.val)) <$>
        ((simulateQ (coinL.liftTarget (StateT { s' : σ // Inv s' } (OracleComp specOut)) +
            restrictImplPredStateT P Inv impl hFit)
          (simulateQ (restrictAnsPred (spec := spec) P) oa)).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | t
      · simp [restrictAnsPred_inl, StateT.run_monadLift]; exact bind_congr fun r => ih r s
      · rcases s with ⟨sv, hs⟩
        simp [restrictAnsPred_inr, restrictImplPredStateT_apply]
        conv_lhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := (impl t).run sv)]
        rw [bind_map_left]
        exact bind_congr fun x => ih x.1.1 ⟨x.1.2, (hFit t sv hs x.1 x.2).2⟩

theorem simulateQ_stateT_deq_of_deqOnAnsPred {ι σ α : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ (q : spec.Domain) (s : σ), Inv s → ∀ x ∈ support ((impl q).run s), P q x.1 ∧ Inv x.2)
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (hDeq : deqOnAnsPred (spec := spec) P oa₁ oa₂)
    (s₀ : σ) (hs₀ : Inv s₀) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₁).run s₀) =ᵈ
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₂).run s₀) := by
  have hc : CoinUnif (advCoin (specAnsPred spec P))
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT { s : σ // Inv s } ProbComp) +
        restrictImplPredStateT P Inv impl hFit) :=
    fun n s => by simp [advCoin, StateT.run_monadLift, map_eq_bind_pure_comp, ProbComp.uniformFin_def]
  rw [simulateQ_stateT_oracle_factor_restrictAnsPred P Inv impl hFit oa₁ ⟨s₀, hs₀⟩ (QueryImpl.ofLift unifSpec ProbComp),
    simulateQ_stateT_oracle_factor_restrictAnsPred P Inv impl hFit oa₂ ⟨s₀, hs₀⟩ (QueryImpl.ofLift unifSpec ProbComp),
    map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact EvalDistEq.bind (hDeq _ _ hc ⟨s₀, hs₀⟩) fun _ => EvalDistEq.refl _

theorem simulateQ_stateT_deq_of_deqOnAnsAt {ι σ α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (Inv : σ → Prop) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ (q : spec.Domain) (s : σ), Inv s → ∀ x ∈ support ((impl q).run s), ShortAnsAt spec ansBudget q x.1 ∧ Inv x.2)
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (hDeq : deqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (s₀ : σ) (hs₀ : Inv s₀) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₁).run s₀) =ᵈ
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₂).run s₀) :=
  simulateQ_stateT_deq_of_deqOnAnsPred (ShortAnsAt spec ansBudget) Inv impl hFit
    ((deqOnAnsAt_iff_deqOnAnsPred ansBudget oa₁ oa₂).mp hDeq) s₀ hs₀

private theorem simulateQ_stateT_run'_deq_of_deqOnAnsAt {ι σ α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (Inv : σ → Prop) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ q s, Inv s → ∀ x ∈ support ((impl q).run s), ShortAnsAt spec ansBudget q x.1 ∧ Inv x.2)
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (hDeq : deqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (s₀ : σ) (hs₀ : Inv s₀) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₁).run' s₀ =ᵈ
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₂).run' s₀ := by
  dsimp only [StateT.run']; rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact EvalDistEq.bind (simulateQ_stateT_deq_of_deqOnAnsAt ansBudget Inv impl hFit hDeq s₀ hs₀)
    fun _ => EvalDistEq.refl _

private def combineStateTImpl {ι₁ ι₂ τ σ_out : Type} {G' : OracleSpec ι₁} {W' : OracleSpec ι₂}
    (H_pred : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (impl_out : QueryImpl (unifSpec + W') (StateT σ_out ProbComp)) :
    QueryImpl (unifSpec + G') (StateT (τ × σ_out) ProbComp) where
  toFun
  | .inl u => StateT.mk fun ⟨sr, so⟩ => (fun p => (p.1, (sr, p.2))) <$> (impl_out (.inl u)).run so
  | .inr q => StateT.mk fun ⟨sr, so⟩ =>
      (fun p => (p.1.1, (p.1.2, p.2))) <$> (simulateQ impl_out ((H_pred q).run sr)).run so

private theorem combineStateTImpl_inl {ι₁ ι₂ τ σ_out : Type} {G' : OracleSpec ι₁} {W' : OracleSpec ι₂}
    (H_pred : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (impl_out : QueryImpl (unifSpec + W') (StateT σ_out ProbComp)) (u : unifSpec.Domain) :
    combineStateTImpl H_pred impl_out (.inl u) =
      StateT.mk fun ⟨sr, so⟩ => (fun p => (p.1, (sr, p.2))) <$> (impl_out (.inl u)).run so := rfl

private theorem combineStateTImpl_inr {ι₁ ι₂ τ σ_out : Type} {G' : OracleSpec ι₁} {W' : OracleSpec ι₂}
    (H_pred : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (impl_out : QueryImpl (unifSpec + W') (StateT σ_out ProbComp)) (q : G'.Domain) :
    combineStateTImpl H_pred impl_out (.inr q) =
      StateT.mk fun ⟨sr, so⟩ =>
        (fun p => (p.1.1, (p.1.2, p.2))) <$> (simulateQ impl_out ((H_pred q).run sr)).run so := rfl

theorem deqOnAnsAt_stateT_of_deqOnAnsPred {ι₁ ι₂ σ α β : Type}
    {G : OracleSpec ι₁} {W : OracleSpec ι₂} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P₁ : (q : G.Domain) → G.Range q → Prop) (ansBudget : W.Domain → ℕ)
    (Inv : σ → Prop) (H : QueryImpl G (StateT σ (OracleComp (unifSpec + W))))
    (hFit : ∀ (q : G.Domain) (s : σ), Inv s → ∀ x ∈ support (simulateQ (restrictAnsAt (spec := W) ansBudget) ((H q).run s)), P₁ q x.1 ∧ Inv x.2)
    {B₁ B₂ : OracleComp (unifSpec + G) α} (hDeq : deqOnAnsPred (spec := G) P₁ B₁ B₂)
    (s₀ : σ) (hs₀ : Inv s₀) {K₁ K₂ : α × σ → OracleComp (unifSpec + W) β}
    (hK : ∀ x, Inv x.2 → deqOnAnsAt (spec := W) ansBudget (K₁ x) (K₂ x)) :
    deqOnAnsAt (spec := W) ansBudget
      (((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W))).liftTarget (StateT σ (OracleComp (unifSpec + W))) + H) B₁).run s₀) >>= K₁)
      (((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W))).liftTarget (StateT σ (OracleComp (unifSpec + W))) + H) B₂).run s₀) >>= K₂) := by
  rw [deqOnAnsAt_iff_deqOnAnsPred]
  let P₂ := ShortAnsAt W ansBudget; intro σ_out impl_out hc s_out
  let H₂ : QueryImpl G (StateT σ (OracleComp (unifSpec + specAnsPred W P₂))) :=
    QueryImpl.mk fun q => StateT.mk fun s' => simulateQ (restrictAnsPred (spec := W) P₂) ((H q).run s')
  have hH₂ : ∀ q s', (H₂ q).run s' = simulateQ (restrictAnsPred (spec := W) P₂) ((H q).run s') :=
    fun _ _ => rfl
  have hFit₂ : ∀ q s, Inv s → ∀ x ∈ support ((H₂ q).run s), P₁ q x.1 ∧ Inv x.2 :=
    fun q s hs x hx => hFit q s hs x (by rwa [restrictAnsAt_eq_restrictAnsPred])
  let H_pred := restrictImplPredStateT P₁ Inv H₂ hFit₂
  let impl_norm : QueryImpl (unifSpec + specAnsPred W P₂) (StateT σ_out ProbComp) :=
    QueryImpl.mk fun
      | .inl u => StateT.mk fun so => (fun x => (x, so)) <$> $[0..u]
      | .inr q => impl_out (.inr q)
  have hNormInl : ∀ u, impl_norm (.inl u) = StateT.mk fun so => (fun x => (x, so)) <$> $[0..u] :=
    fun _ => rfl
  have hNormEq : ∀ {γ : Type} (Y : OracleComp (unifSpec + specAnsPred W P₂) γ) (so : σ_out),
      (simulateQ impl_out Y).run so =ᵈ (simulateQ impl_norm Y).run so := by
    intro γ Y; induction Y using OracleComp.inductionOn with
    | pure _ => intro so; exact EvalDistEq.refl _
    | query_bind q _ ih =>
        intro so; simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | t
        · have hcu := hc u so; rw [advCoin, simulateQ_HasQuery_query] at hcu
          exact EvalDistEq.bind hcu fun p => ih p.1 p.2
        · exact EvalDistEq.bind (EvalDistEq.refl _) fun p => ih p.1 p.2
  have hc_norm : CoinUnif (advCoin (specAnsPred W P₂)) impl_norm := fun n so => by
    rw [advCoin, simulateQ_HasQuery_query]; exact EvalDistEq.refl _
  have hRestrict : ∀ (X : OracleComp (unifSpec + G) α) (s : σ),
      simulateQ (restrictAnsPred (spec := W) P₂)
        ((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W))).liftTarget
            (StateT σ (OracleComp (unifSpec + W))) + H) X).run s) =
      ((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + specAnsPred W P₂))).liftTarget
          (StateT σ (OracleComp (unifSpec + specAnsPred W P₂))) + H₂) X).run s) := by
    intro X s; induction X using OracleComp.inductionOn generalizing s with
    | pure _ => simp only [simulateQ_pure, StateT.run_pure]
    | query_bind q _ ih =>
        rcases q with u | t
        · simp [StateT.run_monadLift, restrictAnsPred_inl, OracleComp.liftM_eq_liftM_liftM]
          exact bind_congr fun r => ih r s
        · simp [hH₂]; exact bind_congr fun p => ih p.1 p.2
  have hLiftInl : ∀ (impl : QueryImpl (unifSpec + specAnsPred W P₂) (StateT σ_out ProbComp)) (u : unifSpec.Domain),
      simulateQ impl (liftM (OracleSpec.query u) : OracleComp (unifSpec + specAnsPred W P₂) (unifSpec.Range u)) =
        impl (.inl u) := fun impl u => by
    change simulateQ impl (query (spec := unifSpec + specAnsPred W P₂) (.inl u)) = _; exact simulateQ_spec_query impl (.inl u)
  have hComb : ∀ (X : OracleComp (unifSpec + specAnsPred G P₁) α) (sr : { s : σ // Inv s }) (so : σ_out),
      (simulateQ impl_norm ((simulateQ
          ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + specAnsPred W P₂))).liftTarget
            (StateT { s : σ // Inv s } (OracleComp (unifSpec + specAnsPred W P₂))) + H_pred) X).run sr)).run so =
        (fun p => ((p.1, p.2.1), p.2.2)) <$> (simulateQ (combineStateTImpl H_pred impl_norm) X).run (sr, so) := by
    intro X sr so; induction X using OracleComp.inductionOn generalizing sr so with
    | pure _ => simp only [simulateQ_pure, StateT.run_pure, map_pure]
    | query_bind q _ ih =>
        rcases q with u | t
        · simp [StateT.run_monadLift, hLiftInl, combineStateTImpl_inl, hNormInl]; exact bind_congr fun p => ih p sr so
        · simp [combineStateTImpl_inr]; exact bind_congr fun p => ih p.1.1 p.1.2 p.2
  have hc_comb : CoinUnif (advCoin (specAnsPred G P₁)) (combineStateTImpl H_pred impl_norm) := fun n ⟨sr, so⟩ => by
    rw [advCoin, simulateQ_HasQuery_query]; simp only [combineStateTImpl_inl, hNormInl, StateT.run_mk, Functor.map_map]; exact EvalDistEq.refl _
  refine (hNormEq _ s_out).trans (EvalDistEq.trans ?_ (hNormEq _ s_out).symm)
  simp only [simulateQ_bind, StateT.run_bind]
  rw [hRestrict B₁ s₀, hRestrict B₂ s₀,
    simulateQ_stateT_oracle_factor_restrictAnsPred P₁ Inv H₂ hFit₂ B₁ ⟨s₀, hs₀⟩ _,
    simulateQ_stateT_oracle_factor_restrictAnsPred P₁ Inv H₂ hFit₂ B₂ ⟨s₀, hs₀⟩ _]
  simp only [simulateQ_map, StateT.run_map, bind_map_left]
  rw [hComb _ ⟨s₀, hs₀⟩ s_out, hComb _ ⟨s₀, hs₀⟩ s_out]; simp only [bind_map_left]
  exact EvalDistEq.bind (hDeq _ (combineStateTImpl H_pred impl_norm) hc_comb (⟨s₀, hs₀⟩, s_out))
    fun p => (deqOnAnsAt_iff_deqOnAnsPred ansBudget _ _).mp (hK (p.1, p.2.1.val) p.2.1.prop) σ_out impl_norm hc_norm p.2.2

private theorem run'_bind2_deq {ι σ α β γ δ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp))
    (hFit : ∀ q s x, x ∈ support ((impl q).run s) → ShortAnsAt spec ansBudget q x.1)
    {oa₁ oa₂ : OracleComp (unifSpec + spec) α} (hDeq : deqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (c₁ : ProbComp β) (c₂ : β → ProbComp γ) (s₀ : β → γ → σ) (post : β → γ → α → ProbComp δ) :
    (c₁ >>= fun b => c₂ b >>= fun k =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₁).run' (s₀ b k) >>= post b k) =ᵈ
    (c₁ >>= fun b => c₂ b >>= fun k =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa₂).run' (s₀ b k) >>= post b k) :=
  EvalDistEq.bind (EvalDistEq.refl _) fun b => EvalDistEq.bind (EvalDistEq.refl _) fun k =>
    EvalDistEq.bind (simulateQ_stateT_run'_deq_of_deqOnAnsAt ansBudget (fun _ => True) impl
      (fun q s _ x hx => ⟨hFit q s x hx, trivial⟩) hDeq (s₀ b k) trivial) fun _ => EvalDistEq.refl _

private theorem cka_advantage_eq_of_deqOnAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (Dh : DHFun (BitVec 256) Pt) (h_ep : ℕ)
    {B₁ B₂ : _root_.CryptoGames.CKA.Adversary (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt}
    (hDeq : deqOnAnsAt (spec := CkaGA Pt) ckaAnsBudget B₁ B₂) :
    _root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 h_ep B₁ =
      _root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 h_ep B₂ := by
  unfold _root_.CryptoGames.CKA.advantage _root_.CryptoGames.CKA.game; congr 1
  exact (run'_bind2_deq (spec := CkaGA Pt) ckaAnsBudget (_root_.CryptoGames.CKA.oracleImpl (dhScheme Dh) 1 h_ep)
    (fun q _ x _ => cka_shortAnsAt_all hPt q x.1) hDeq _ _ _ _).evalDist_eq

theorem prng_advantage_eq_of_deqOnAnsAt {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    [BitCodec Pt] (C : Crypto) (encPt : Pt → Bytes) {B₁ B₂ : PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256)}
    (hDeq : deqOnAnsAt (spec := PrngGA Pt) prngAnsBudget B₁ B₂) :
    PRFPRNG.advantage (rootPRNG C.F encPt) B₁ = PRFPRNG.advantage (rootPRNG C.F encPt) B₂ := by
  unfold PRFPRNG.advantage PRFPRNG.game; congr 1
  exact (run'_bind2_deq (spec := PrngGA Pt) prngAnsBudget (PRFPRNG.oracleImpl (rootPRNG C.F encPt))
    (fun q _ x _ => prng_shortAnsAt_all q x.1) hDeq _ _ _ _).evalDist_eq

theorem saltPrf_advantage_eq_of_deqOnAnsAt (C : Crypto)
    {B₁ B₂ : OracleComp (unifSpec + SaltPrfGA) Bool} (hDeq : deqOnAnsAt (spec := SaltPrfGA) saltPrfAnsBudget B₁ B₂) :
    (lSaltPRF32 C.F).prfAdvantage B₁ = (lSaltPRF32 C.F).prfAdvantage B₂ := by
  unfold MACScheme.prfAdvantage MACScheme.prfGame; congr 1
  exact (run'_bind2_deq (spec := SaltPrfGA) saltPrfAnsBudget (MACScheme.prfEval (lSaltPRF32 C.F))
    (fun q _ x _ => saltPrf_shortAnsAt_all q x.1) hDeq _ _ _ _).evalDist_eq

theorem multiWireOtcca_advantage_eq_of_deqOnAnsAt {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    {B₁ B₂ : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool}
    (hDeq : deqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) B₁ B₂) :
    (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₁) =
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B₂) := by
  refine multiWireOtccaAdvantage_congr_branch C ℓ encT fun b => ?_
  rw [multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b B₁,
    multiWireBranch_lMultiWireRedOfIds_eq_chall C ℓ encT b B₂]
  exact simulateQ_stateT_run'_deq_of_deqOnAnsAt (spec := MultiSlotWireGA Pt ℓ)
    (multiSlotWireAnsBudget ℓ) (fun _ => True) (multiSlotWireChallImpl C ℓ encT)
    (fun q s _ x hx => ⟨multiWireOtcca_shortAnsAt C ℓ encT q s x.1 x.2 hx, trivial⟩) hDeq _ trivial

theorem ptPrf_advantage_eq_of_deqOnAnsAt {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (encPt : Pt → Bytes) {B₁ B₂ : MACScheme.PRFAdversary Pt (BitVec 256)}
    (hDeq : deqOnAnsAt (spec := PtPrfGA Pt) ptPrfAnsBudget B₁ B₂) :
    (extractPRF C.F encPt).prfAdvantage B₁ = (extractPRF C.F encPt).prfAdvantage B₂ := by
  unfold MACScheme.prfAdvantage MACScheme.prfGame; congr 1
  exact (run'_bind2_deq (spec := PtPrfGA Pt) ptPrfAnsBudget (MACScheme.prfEval (extractPRF C.F encPt))
    (fun q _ x _ => ptPrf_shortAnsAt_all q x.1) hDeq _ _ _ _).evalDist_eq

theorem prg64_prgEq_of_wireMin {B₁ B₂ : _root_.PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)}
    (hDeq : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin → B₁ rc =ᵈ B₂ rc) :
    PrgEq B₁ B₂ :=
  fun rc => hDeq rc (by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; unfold sessionWireMin; decide)

/-! ### `KeyInd` `ShortAnsAt` & `deqOnAnsAt` advantage congruences (`1KeyReal` & `1KeyRo`) -/

private theorem sampleBytes32_len {x : SignalPqxdh.Bytes} (hx : x ∈ support sampleBytes32) : x.length = 32 := by
  simp only [sampleBytes32, support_map, Set.mem_image] at hx; obtain ⟨_, -, rfl⟩ := hx; simp [word256ToBytes]

private theorem sampleDRKey96_len {dk : SignalPqxdh.DRKey} (hdk : dk ∈ support sampleDRKey96) :
    dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hdk
  obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := hdk
  exact ⟨(sampleBytes32_len h1).le, (sampleBytes32_len h2).le, (sampleBytes32_len h3).le⟩

private theorem evalHkdfOrRo_short {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (useRo : Bool) (roCache : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (hRo : ∀ c ∈ roCache, c.2.rootKey.length ≤ 32 ∧ c.2.chainKey.length ≤ 32 ∧ c.2.pqrKey.length ≤ 32)
    (secrets : SignalPqxdh.Bytes) {out : SignalPqxdh.DRKey × List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)}
    (hout : out ∈ support (evalHkdfOrRo useRo P roCache secrets)) :
    (out.1.rootKey.length ≤ 32 ∧ out.1.chainKey.length ≤ 32 ∧ out.1.pqrKey.length ≤ 32) ∧
      ∀ c ∈ out.2, c.2.rootKey.length ≤ 32 ∧ c.2.chainKey.length ≤ 32 ∧ c.2.pqrKey.length ≤ 32 := by
  unfold evalHkdfOrRo at hout; cases useRo
  · simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout; subst hout
    have hd := hkdfDerive96_byte_lens hP secrets; exact ⟨⟨hd.1.le, hd.2.1.le, hd.2.2.le⟩, hRo⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
    rcases hfind : roCache.find? (fun x => x.1 == secrets) with _ | ⟨s0, dk⟩ <;> rw [hfind] at hout
    · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨dk, hdk, rfl⟩ := hout; have hd := sampleDRKey96_len hdk
      exact ⟨hd, fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hd) (hRo c)⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨hRo (s0, dk) (List.mem_of_find?_eq_some hfind), hRo⟩

private theorem shortAnsAt_keyInd_of_nominal {S : Setup} (q : KeyIndQuery S) (r : KeyIndResponse)
    (hr : match r with
      | .noneResp | .acceptFreshResp => True
      | .initPrinResp a b | .corrResp a b => a.length ≤ 32 ∧ b.length ≤ 32
      | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
      | .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .initUnfreshResp dk h =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .bundleResp b =>
          b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
          (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧ b.pqspkSig.length ≤ 64
      | .dhSecretsResp _ _ _ _ => False) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q r :=
  (keyIndResponse_shortAns_of_nominal S (n := ramWireMin) le_rfl q r hr).2

private theorem stateT_bind_mem {σ α β : Type} {m : StateT σ ProbComp α}
    {k : α → StateT σ ProbComp β} {st : σ} {out : β × σ} (h : out ∈ support ((m >>= k).run st)) :
    ∃ mid ∈ support (m.run st), out ∈ support ((k mid.1).run mid.2) := by
  simpa [StateT.run_bind, support_bind, Set.mem_iUnion] using h

private theorem stateT_lift_bind_mem {σ α β : Type} {c : ProbComp α}
    {k : α → StateT σ ProbComp β} {st : σ} {out : β × σ}
    (h : out ∈ support (((liftM c : StateT σ ProbComp α) >>= k).run st)) :
    ∃ a ∈ support c, out ∈ support ((k a).run st) := by
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := stateT_bind_mem h
  change (a, s') ∈ support (c >>= fun x => pure (x, st)) at h1
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  obtain ⟨_, ha', rfl, rfl⟩ := h1; exact ⟨a, ha', h2⟩

private theorem stateT_set_bind_mem {σ β : Type} {st st' : σ} {k : Unit → StateT σ ProbComp β}
    {out : β × σ} (h : out ∈ support ((set st' >>= k).run st)) : out ∈ support ((k ()).run st') := by
  obtain ⟨⟨_, s'⟩, h1, h2⟩ := stateT_bind_mem h
  simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  rcases h1 with ⟨_, rfl⟩; exact h2

private theorem stateT_set_pure_mem {σ α : Type} {st st' : σ} {a : α} {out : α × σ}
    (h : out ∈ support ((set st' >>= fun _ => pure a : StateT σ ProbComp α).run st)) : out = (a, st') := by
  have h1 := stateT_set_bind_mem h; simpa [StateT.run_pure, support_pure] using h1

private theorem list_cons_pres {α : Type} {a : α} {l : List α} {P : α → Prop}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ y ∈ a :: l, P y :=
  fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ha) (hl y)

private theorem list_map_ite_pres {α : Type} {l : List α} {p : α → Bool} {f : α → α} {P : α → Prop}
    (hl : ∀ x ∈ l, P x) (hf : ∀ x ∈ l, P x → P (f x)) :
    ∀ y ∈ l.map (fun x => if p x then f x else x), P y := by
  intro y hy; obtain ⟨x, hx, hmap⟩ := List.mem_map.mp hy
  split_ifs at hmap <;> subst hmap; exact hf x hx (hl x hx); exact hl x hx

private theorem noneResp_short {S : Setup} {q : KeyIndQuery S} {st : KeyIndState S}
    (hst : KeyIndStateShort st) {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st)) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q out.1 ∧ KeyIndStateShort out.2 := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
  exact ⟨shortAnsAt_keyInd_of_nominal q .noneResp trivial, hst⟩

private theorem recordKeyIndResp_short {S : Setup} {P : Primitives} {st : KeyIndState S}
    (hst : KeyIndStateShort st) (r : SignalPqxdh.KeyIndRespEntry S)
    (hdr : r.drKeyReal.rootKey.length ≤ 32 ∧ r.drKeyReal.chainKey.length ≤ 32 ∧ r.drKeyReal.pqrKey.length ≤ 32)
    {out : Unit × KeyIndState S} (hout : out ∈ support ((recordKeyIndResp S P r).run st)) :
    KeyIndStateShort out.2 := by
  unfold recordKeyIndResp at hout; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  rcases hfind : st.sessions.find? _ with _ | s0 <;> rw [hfind] at hout
  · obtain ⟨dkRand, hdkMem, hout⟩ := stateT_lift_bind_mem hout
    have hdkL := sampleDRKey96_len hdkMem
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨hst.prins, hst.spks, hst.opks, hst.sess,
      list_cons_pres ⟨hdr.1, hdr.2.1, hdr.2.2, hdkL.1, hdkL.2.1, hdkL.2.2⟩ hst.resps, hst.ro⟩
  · dsimp only at hout; simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout; subst hout
    have hs0 := hst.sess s0 (List.mem_of_find?_eq_some hfind)
    exact ⟨hst.prins, hst.spks, hst.opks, hst.sess,
      list_cons_pres ⟨hdr.1, hdr.2.1, hdr.2.2, hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩ hst.resps, hst.ro⟩

local macro "opt_none_short" hout:ident hst:ident h:ident ":" e:term "=>" p:rcasesPat : tactic =>
  `(tactic| (rcases $h:ident : $e with _ | $p; · rw [$h:ident] at $hout:ident; exact noneResp_short $hst:ident $hout:ident
             rw [$h:ident] at $hout:ident; dsimp only at $hout:ident))

private theorem runKeyIndInitiate_shortAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (useRo : Bool) (q : KeyIndQuery S)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    {st : KeyIndState S} (hst : KeyIndStateShort st) {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((runKeyIndInitiate useRo S P sid u bundle).run st)) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q out.1 ∧ KeyIndStateShort out.2 := by
  unfold runKeyIndInitiate at hout; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  split at hout; · exact noneResp_short hst hout
  opt_none_short hout hst hfind : st.principals.find? _ => ⟨uid, uEntry⟩
  have hu := hst.prins (uid, uEntry) (List.mem_of_find?_eq_some hfind)
  split at hout; · exact noneResp_short hst hout
  obtain ⟨ekASk, -, hout⟩ := stateT_lift_bind_mem hout
  obtain ⟨kemCoins, -, hout⟩ := stateT_lift_bind_mem hout
  split at hout; · exact noneResp_short hst hout
  opt_none_short hout hst henc : P.kemEncaps bundle.pqspkB kemCoins => ⟨ss, kemCt⟩
  have hctLen : kemCt.length ≤ 1568 := by have hk := (hP.kemEncaps_len bundle.pqspkB kemCoins ss kemCt henc).2; omega
  have hekPkLen : (P.x25519Base ekASk).length ≤ 32 := (hP.x25519Base_len ekASk).le
  obtain ⟨⟨drKeyReal, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem hout; dsimp only at hout
  obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_short hP useRo st.roCache hst.ro _ hkdfMem
  have hFinish : ∀ {st6 : KeyIndState S},
      out ∈ support ((match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
        | some _ => pure (KeyIndResponse.hdrResp { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId, opkId? := Option.map Prod.fst bundle.opkB?, pqspkId := bundle.pqspkId, kemCt := kemCt })
        | none => pure (KeyIndResponse.initUnfreshResp drKeyReal { ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId, opkId? := Option.map Prod.fst bundle.opkB?, pqspkId := bundle.pqspkId, kemCt := kemCt }) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st6) →
      KeyIndStateShort st6 → ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q out.1 ∧ KeyIndStateShort out.2 := fun hfin hst6 => by
    rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
      rw [hfhp] at hfin <;> simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin <;> subst hfin
    · exact ⟨shortAnsAt_keyInd_of_nominal q _ ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hu.2.1, hekPkLen, hctLen⟩, hst6⟩
    · exact ⟨shortAnsAt_keyInd_of_nominal q _ ⟨hu.2.1, hekPkLen, hctLen⟩, hst6⟩
  dsimp only [keyIndPartnerRandKey?] at hout
  rcases hp : st.respSessions.find? _ with _ | r0 <;> rw [hp] at hout <;> dsimp only [Option.map] at hout
  · obtain ⟨drKeyRand, hdkMem, hout⟩ := stateT_lift_bind_mem hout
    have hR := sampleDRKey96_len hdkMem
    exact hFinish (stateT_set_bind_mem hout)
      ⟨hst.prins, hst.spks, hst.opks, list_cons_pres ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hR.1, hR.2.1, hR.2.2⟩ hst.sess, hst.resps, hro'⟩
  · have hr0 := hst.resps r0 (List.mem_of_find?_eq_some hp)
    exact hFinish (stateT_set_bind_mem hout)
      ⟨hst.prins, hst.spks, hst.opks, list_cons_pres ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hr0.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.2.2.2⟩ hst.sess, hst.resps, hro'⟩

private theorem pqxdhKeyIndImpl_shortAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (useRo : Bool) (q : KeyIndQuery S)
    (hNoDh : useRo = true ∨ q ≠ .revealDhSecrets) {st : KeyIndState S} (hst : KeyIndStateShort st)
    {out : KeyIndResponse × KeyIndState S} (hout : out ∈ support (((pqxdhKeyIndImpl useRo S P) q).run st)) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q out.1 ∧ KeyIndStateShort out.2 := by
  have hAcceptFin : ∀ {q' : KeyIndQuery S} {ikAPk : SignalPqxdh.Bytes} {drKey : SignalPqxdh.DRKey} {st2 : KeyIndState S},
      (drKey.rootKey.length ≤ 32 ∧ drKey.chainKey.length ≤ 32 ∧ drKey.pqrKey.length ≤ 32) → KeyIndStateShort st2 →
      out ∈ support ((match SignalPqxdh.findHonestPrincipal P st.principals ikAPk with
        | some _ => pure KeyIndResponse.acceptFreshResp
        | none => pure (KeyIndResponse.drKeyResp drKey) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st2) →
      ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q' out.1 ∧ KeyIndStateShort out.2 := fun hdrKey hst2 hfin => by
    rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals _ with _ | _ <;>
      rw [hfhp] at hfin <;> simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin <;> subst hfin
    · exact ⟨shortAnsAt_keyInd_of_nominal _ _ hdrKey, hst2⟩
    · exact ⟨shortAnsAt_keyInd_of_nominal _ .acceptFreshResp trivial, hst2⟩
  unfold pqxdhKeyIndImpl at hout; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  cases q with
  | initPrin u =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      obtain ⟨s0, hs0, hout⟩ := stateT_lift_bind_mem hout; obtain ⟨s1, hs1, hout⟩ := stateT_lift_bind_mem hout
      have heq := stateT_set_pure_mem hout; subst heq
      have h0 := (sampleBytes32_len hs0).le; have h1 := (sampleBytes32_len hs1).le
      have hpk0 := (hP.x25519Base_len s0).le
      have hpk1 : (P.sigPkGen s1).length ≤ 32 := by rw [hP.sigPkGen_eq_x25519Base]; exact (hP.x25519Base_len s1).le
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨hpk0, hpk1⟩,
        ⟨list_cons_pres ⟨h0, hpk0, h1, hpk1⟩ hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | corruptIK u =>
      dsimp only at hout; opt_none_short hout hst hfind : st.principals.find? _ => ⟨idx, entry⟩
      have heq := stateT_set_pure_mem hout; subst heq
      have he := hst.prins (idx, entry) (List.mem_of_find?_eq_some hfind)
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨he.1, he.2.2.1⟩,
        ⟨list_map_ite_pres hst.prins (fun _ _ h => h), hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | genSPK u j =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      opt_none_short hout hst hfind : st.principals.find? _ => ⟨idx, uEntry⟩
      have hu := hst.prins (idx, uEntry) (List.mem_of_find?_eq_some hfind)
      obtain ⟨spkSk, hskMem, hout⟩ := stateT_lift_bind_mem hout; obtain ⟨rSpk, -, hout⟩ := stateT_lift_bind_mem hout
      obtain ⟨⟨pqspkPk, pqspkSk⟩, hpqMem, hout⟩ := stateT_lift_bind_mem hout; obtain ⟨rPq, -, hout⟩ := stateT_lift_bind_mem hout
      have heq := stateT_set_pure_mem hout; subst heq
      have hskL := (sampleBytes32_len hskMem).le; have hpkL := (hP.x25519Base_len spkSk).le
      have hsig1 := (sigSign_byte_len hP uEntry.secIKAsign (SignalPqxdh.encodeEC (P.x25519Base spkSk)) rSpk).le
      have hpqL : pqspkPk.length ≤ 1568 := by
        simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hpqMem
        obtain ⟨seed, -, heq⟩ := hpqMem; rw [show pqspkPk = (P.kemKeyGen seed).1 from congrArg Prod.fst heq]
        have hk := (hP.kemKeyGen_valid seed).1; dsimp only [kyberPkLen] at hk; omega
      have hsig2 := (sigSign_byte_len hP uEntry.secIKAsign (SignalPqxdh.encodeKEM pqspkPk) rPq).le
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨hu.2.1, hpkL, hsig1, (fun _ h => by cases h), hpqL, hsig2⟩,
        ⟨hst.prins, list_cons_pres ⟨hskL, hpkL, hsig1, hpqL, hsig2⟩ hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | genOPK u j o =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      obtain ⟨opkSk, hskMem, hout⟩ := stateT_lift_bind_mem hout
      have heq := stateT_set_pure_mem hout; subst heq
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ (hP.x25519Base_len opkSk).le,
        ⟨hst.prins, hst.spks, list_cons_pres ⟨(sampleBytes32_len hskMem).le, (hP.x25519Base_len opkSk).le⟩ hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | initiateOPK u i bundle =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      exact runKeyIndInitiate_shortAnsAt hP useRo _ (.sendOPK u i) u bundle hst hout
  | initiateNoOPK u i bundle =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      exact runKeyIndInitiate_shortAnsAt hP useRo _ (.sendNoOPK u i) u bundle hst hout
  | acceptOPK k j o hdr =>
      dsimp only at hout; split_ifs at hout <;> try exact noneResp_short hst hout
      opt_none_short hout hst hfk : st.principals.find? _ => ⟨_, kEntry⟩
      opt_none_short hout hst hfb : st.spkBundles.find? _ => ⟨_, bEntry⟩
      opt_none_short hout hst hfo : st.opkEntries.find? _ => ⟨_, oEntry⟩
      split_ifs at hout; · exact noneResp_short hst hout
      opt_none_short hout hst hacc : SignalPqxdh.Model.acceptKeys P _ => _
      opt_none_short hout hst hdec : P.kemDecaps bEntry.pqspkSk hdr.kemCt => ss
      obtain ⟨⟨drKey, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem hout; dsimp only at hout
      obtain ⟨hdrKey, hro'⟩ := evalHkdfOrRo_short hP useRo st.roCache hst.ro _ hkdfMem
      obtain ⟨⟨_, st2⟩, hrec, hfin⟩ := stateT_bind_mem (stateT_set_bind_mem hout)
      exact hAcceptFin hdrKey (by
        refine recordKeyIndResp_short ?_ _ hdrKey hrec
        exact ⟨hst.prins, hst.spks, list_map_ite_pres hst.opks fun _ _ h => h, hst.sess, hst.resps, hro'⟩) hfin
  | acceptNoOPK k j l hdr =>
      dsimp only at hout; split_ifs at hout <;> try exact noneResp_short hst hout
      opt_none_short hout hst hfk : st.principals.find? _ => ⟨_, kEntry⟩
      opt_none_short hout hst hfb : st.spkBundles.find? _ => ⟨_, bEntry⟩
      opt_none_short hout hst hacc : SignalPqxdh.Model.acceptKeys P _ => _
      opt_none_short hout hst hdec : P.kemDecaps bEntry.pqspkSk hdr.kemCt => ss
      obtain ⟨⟨drKey, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem hout; dsimp only at hout
      obtain ⟨hdrKey, hro'⟩ := evalHkdfOrRo_short hP useRo st.roCache hst.ro _ hkdfMem
      obtain ⟨⟨_, st2⟩, hrec, hfin⟩ := stateT_bind_mem (stateT_set_bind_mem hout)
      exact hAcceptFin hdrKey (by
        refine recordKeyIndResp_short ?_ _ hdrKey hrec
        exact ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩) hfin
  | testSession sid =>
      dsimp only at hout; split at hout; · exact noneResp_short hst hout
      rcases hfs : st.sessions.find? _ with _ | e <;> rw [hfs] at hout
      · opt_none_short hout hst hfr : st.respSessions.find? _ => r
        have heq := stateT_set_pure_mem hout; subst heq; have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
        exact ⟨shortAnsAt_keyInd_of_nominal _ _ (by cases st.secb; exact ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩),
          ⟨hst.prins, hst.spks, hst.opks, hst.sess, list_map_ite_pres hst.resps (fun _ _ h => h), hst.ro⟩⟩
      · dsimp only at hout; have heq := stateT_set_pure_mem hout; subst heq; have he := hst.sess e (List.mem_of_find?_eq_some hfs)
        exact ⟨shortAnsAt_keyInd_of_nominal _ _ (by cases st.secb; exact ⟨he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩; exact ⟨he.1, he.2.1, he.2.2.1⟩),
          ⟨hst.prins, hst.spks, hst.opks, list_map_ite_pres hst.sess (fun _ _ h => h), hst.resps, hst.ro⟩⟩
  | revealSessionKey sid =>
      dsimp only at hout
      rcases hfs : st.sessions.find? _ with _ | e <;> rw [hfs] at hout
      · opt_none_short hout hst hfr : st.respSessions.find? _ => r
        split_ifs at hout; · exact noneResp_short hst hout
        have heq := stateT_set_pure_mem hout; subst heq; have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
        exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨hr.1, hr.2.1, hr.2.2.1⟩,
          ⟨hst.prins, hst.spks, hst.opks, hst.sess, list_map_ite_pres hst.resps (fun _ _ h => h), hst.ro⟩⟩
      · dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
        have heq := stateT_set_pure_mem hout; subst heq; have he := hst.sess e (List.mem_of_find?_eq_some hfs)
        exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨he.1, he.2.1, he.2.2.1⟩,
          ⟨hst.prins, hst.spks, hst.opks, list_map_ite_pres hst.sess (fun _ _ h => h), hst.resps, hst.ro⟩⟩
  | revealSpkSk u j =>
      dsimp only at hout; opt_none_short hout hst hfb : st.spkBundles.find? _ => ⟨idx, bEntry⟩
      have heq := stateT_set_pure_mem hout; subst heq; have hb := hst.spks (idx, bEntry) (List.mem_of_find?_eq_some hfb)
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ hb.1,
        ⟨hst.prins, list_map_ite_pres hst.spks (fun _ _ h => h), hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | registerKey sk =>
      dsimp only [registerAdvKey] at hout; split_ifs at hout; · exact noneResp_short hst hout
      dsimp only at hout; have heq := stateT_set_pure_mem hout; subst heq
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ (hP.x25519Base_len sk).le, ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | roQuery secrets =>
      dsimp only at hout; split_ifs at hout; · exact noneResp_short hst hout
      obtain ⟨⟨dk, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem hout; dsimp only at hout
      obtain ⟨hdk, hro'⟩ := evalHkdfOrRo_short hP true st.roCache hst.ro secrets hkdfMem
      have heq := stateT_set_pure_mem hout; subst heq
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ hdk, ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩⟩
  | revealDhSecrets =>
      dsimp only at hout; rcases hNoDh with rfl | hne
      · simp only [↓reduceIte] at hout; exact noneResp_short hst hout
      · exact False.elim (hne rfl)

private theorem pqxdhKeyIndImpl1KeyReal_shortAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S) (st : KeyIndState S) (hst : KeyIndStateShort st) :
    ∀ x ∈ support (((pqxdhKeyIndImpl1KeyReal S P) q).run st),
      ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q x.1 ∧ KeyIndStateShort x.2 := by
  intro out hout; cases q with
  | initPrin u =>
      unfold pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout; · exact noneResp_short hst hout
      obtain ⟨s0, hs0, hout⟩ := stateT_lift_bind_mem hout
      have heq := stateT_set_pure_mem hout; subst heq
      have h0 := (sampleBytes32_len hs0).le; have hpk0 := (hP.x25519Base_len s0).le
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ ⟨hpk0, hpk0⟩,
        ⟨list_cons_pres ⟨h0, hpk0, h0, hpk0⟩ hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩⟩
  | roQuery secrets =>
      unfold pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      obtain ⟨⟨dk, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem hout; dsimp only at hout
      obtain ⟨hdk, hro'⟩ := evalHkdfOrRo_short hP false st.roCache hst.ro secrets hkdfMem
      have heq := stateT_set_pure_mem hout; subst heq
      exact ⟨shortAnsAt_keyInd_of_nominal _ _ hdk, ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩⟩
  | revealDhSecrets => unfold pqxdhKeyIndImpl1KeyReal at hout; exact noneResp_short hst hout
  | _ => exact pqxdhKeyIndImpl_shortAnsAt hP false _ (Or.inr (by intro h; cases h)) hst hout

private theorem pqxdhKeyIndImpl1KeyRo_shortAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S) (st : KeyIndState S) (hst : KeyIndStateShort st) :
    ∀ x ∈ support (((pqxdhKeyIndImpl1KeyRo S P) q).run st),
      ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q x.1 ∧ KeyIndStateShort x.2 := by
  intro out hout; cases q with
  | initPrin u => exact pqxdhKeyIndImpl1KeyReal_shortAnsAt hP (.initPrin u) st hst out hout
  | _ => exact pqxdhKeyIndImpl_shortAnsAt hP true _ (Or.inl rfl) hst hout

theorem keyInd1KeyReal_advantage_eq_of_deqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {B₁ B₂ : KeyIndAdversary S}
    (hDeq : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) B₁.run B₂.run) :
    KeyInd1KeyRealAdvantage S P B₁ = KeyInd1KeyRealAdvantage S P B₂ := by
  unfold KeyInd1KeyRealAdvantage pqxdhKeyInd1KeyRealExp pqxdhKeyInd1KeyExpForHandshake; congr 1
  exact (EvalDistEq.bind (EvalDistEq.refl _) fun secb => EvalDistEq.bind
    (simulateQ_stateT_deq_of_deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) KeyIndStateShort
      (pqxdhKeyIndImpl1KeyReal S P) (pqxdhKeyIndImpl1KeyReal_shortAnsAt hP) hDeq
      (KeyIndState.empty S secb) (keyIndStateShort_empty S secb))
    fun _ => EvalDistEq.refl _).evalDist_eq

theorem keyInd1KeyRo_advantage_eq_of_deqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {B₁ B₂ : KeyIndAdversary S}
    (hDeq : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) B₁.run B₂.run) :
    KeyInd1KeyRoAdvantage S P B₁ = KeyInd1KeyRoAdvantage S P B₂ := by
  unfold KeyInd1KeyRoAdvantage pqxdhKeyInd1KeyExpForHandshake; congr 1
  exact (EvalDistEq.bind (EvalDistEq.refl _) fun secb => EvalDistEq.bind
    (simulateQ_stateT_deq_of_deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) KeyIndStateShort
      (pqxdhKeyIndImpl1KeyRo S P) (pqxdhKeyIndImpl1KeyRo_shortAnsAt hP) hDeq
      (KeyIndState.empty S secb) (keyIndStateShort_empty S secb))
    fun _ => EvalDistEq.refl _).evalDist_eq

theorem keyInd1KeyRo_advantage_eq_of_eqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {B₁ B₂ : KeyIndAdversary S}
    (hEq : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) B₁.run B₂.run) :
    KeyInd1KeyRoAdvantage S P B₁ = KeyInd1KeyRoAdvantage S P B₂ :=
  keyInd1KeyRo_advantage_eq_of_deqOnAnsAt hP (deqOnAnsAt.of_eqOnAnsAt hEq)

/-! ### 2a. Shared-RO `MPrimGA + keyIndSpec` Equivalence & `NoMPrimHkdfFree` Bridge -/

@[expose] def isSharedRoNoHkdfSafeMPrimQuery {ℓ : ℕ} {Pt : Type} : (MPrimGA ℓ Pt).Domain → Bool
  | .inl (.hkdfDerive96 _) => false
  | mp => isSharedRoSafeMPrimQuery mp

@[expose] def NoMPrimHkdfFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (oa : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inr (.inl mp) => isSharedRoNoHkdfSafeMPrimQuery mp = true ∧ ∀ u, r u
      | _ => ∀ u, r u)
    oa

theorem noMPrimHkdfFree_pure {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type} (a : α) :
    NoMPrimHkdfFree (ansB := ansB) (pure a) := trivial

theorem noMPrimHkdfFree_map_iff {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α) :
    NoMPrimHkdfFree (f <$> oa) ↔ NoMPrimHkdfFree oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [NoMPrimHkdfFree]
  | query_bind q _ ih =>
      rcases q with _ | (_ | _) <;>
        simp only [map_bind, NoMPrimHkdfFree, OracleComp.construct_query_bind]
      · exact forall_congr' ih
      · exact and_congr Iff.rfl (forall_congr' ih)
      · exact forall_congr' ih

theorem noMPrimHkdfFree_bind_iff {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α β : Type}
    (oa : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (f : α → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) β) :
    NoMPrimHkdfFree (oa >>= f) ↔ NoMPrimHkdfFree oa ∧ ∀ a ∈ support oa, NoMPrimHkdfFree (f a) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [NoMPrimHkdfFree]
  | query_bind q _ ih =>
      rcases q with _ | (_ | _) <;>
        simp only [bind_assoc, NoMPrimHkdfFree, OracleComp.construct_query_bind, support_bind,
          Set.mem_iUnion, exists_prop]
      · exact ⟨fun h => ⟨fun x => ((ih x).1 (h x)).1, fun a ⟨x, _, hx⟩ => ((ih x).1 (h x)).2 a hx⟩,
          fun ⟨h1, h2⟩ x => (ih x).2 ⟨h1 x, fun a hx => h2 a ⟨x, by simp, hx⟩⟩⟩
      · exact ⟨fun ⟨hs, h⟩ => ⟨⟨hs, fun x => ((ih x).1 (h x)).1⟩, fun a ⟨x, _, hx⟩ => ((ih x).1 (h x)).2 a hx⟩,
          fun ⟨⟨hs, h1⟩, h2⟩ => ⟨hs, fun x => (ih x).2 ⟨h1 x, fun a hx => h2 a ⟨x, by simp, hx⟩⟩⟩⟩
      · exact ⟨fun h => ⟨fun x => ((ih x).1 (h x)).1, fun a ⟨x, _, hx⟩ => ((ih x).1 (h x)).2 a hx⟩,
          fun ⟨h1, h2⟩ x => (ih x).2 ⟨h1 x, fun a hx => h2 a ⟨x, by simp, hx⟩⟩⟩

theorem noMPrimHkdfFree_query_bind_iff {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (q : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB).Domain)
    (f : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB).Range q →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α) :
    NoMPrimHkdfFree ((query q : OracleComp _ _) >>= f) ↔
      (match q with
       | .inr (.inl mp) => isSharedRoNoHkdfSafeMPrimQuery mp = true ∧ ∀ u, NoMPrimHkdfFree (f u)
       | _ => ∀ u, NoMPrimHkdfFree (f u)) := by
  change NoMPrimHkdfFree (liftM (OracleSpec.query q) >>= f) ↔ _
  unfold NoMPrimHkdfFree; rw [OracleComp.construct_query_bind]
  rcases q with _ | (_ | _) <;> exact Iff.rfl

private theorem liftM_same {m : Type → Type} {α : Type} (x : m α) : (liftM x : m α) = x := rfl

private theorem simulateQ_liftM_stateT_ab {σ ιE : Type} {E : OracleSpec ιE}
    (ki : QueryImpl E (StateT σ ProbComp)) {α : Type} (c : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
        (liftM c : OracleComp (unifSpec + E) α) = (liftM c : StateT σ ProbComp α) := by
  induction c using OracleComp.inductionOn with
  | pure a => funext st; simp only [liftM_pure, simulateQ_pure]
  | query_bind q f ih =>
      funext st
      have hQ : simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
          (liftM (query q : ProbComp (unifSpec.Range q)) : OracleComp (unifSpec + E) _) =
          StateT.lift (query q : ProbComp (unifSpec.Range q)) := by
        change simulateQ _ (query (spec := unifSpec + E) (.inl q)) = _
        simp only [QueryImpl.liftTarget]; rfl
      change StateT.run (simulateQ _ (liftM (query q >>= f) : OracleComp (unifSpec + E) α)) st =
        StateT.run (StateT.lift ((query q : ProbComp _) >>= f)) st
      simp only [liftM_bind, simulateQ_bind, hQ, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      exact bind_congr fun x => congrFun (ih x) st

private theorem noMPrimHkdfFree_restrictAnsAt_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain)
    (f : (MPrimGA ℓ Pt + keyIndSpec S).Range q →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (hNo : NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr q)) >>= f))) :
    (match q with | .inl mp => isSharedRoNoHkdfSafeMPrimQuery mp = true | .inr _ => True) ∧
    (∀ a : { x // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q x },
      NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (f a.1))) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM_same, id_eq] at hNo
  rw [restrictAnsAt_inr, map_eq_pure_bind, bind_assoc] at hNo
  have hNo' := (noMPrimHkdfFree_query_bind_iff (ℓ := ℓ) (Pt := Pt) (S := S) (ansB := ansB) (.inr q) _).1 hNo
  rcases q with mp | kq
  · exact ⟨hNo'.1, fun a => by simpa only [pure_bind] using hNo'.2 a⟩
  · exact ⟨trivial, fun a => by simpa only [pure_bind] using hNo' a⟩

private theorem evalDistEq_mprimShared_simMPrim_of_noHkdfFree {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    {ansM : (MPrimGA ℓ Pt).Domain → ℕ}
    (hMpFit : ∀ (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q),
      a ∈ support ((primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam) q) →
      ShortAnsAt (MPrimGA ℓ Pt) ansM q a)
    {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (hNo : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S))) oa))
    (st : KeyIndState S) (hSt : KeyIndStateShort st) :
    EvalDistEq
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt useRo S MP) oa).run st)
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          (if useRo then pqxdhKeyIndImpl1KeyRo S MP.P else pqxdhKeyIndImpl1KeyReal S MP.P))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa)).run st) := by
  let ansB := ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S)
  let kiImpl := if useRo then pqxdhKeyIndImpl1KeyRo S MP.P else pqxdhKeyIndImpl1KeyReal S MP.P
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => exact EvalDistEq.refl _
  | query_bind q f ih =>
    rcases q with u | ((p | p) | kq)
    · have hNo' : ∀ x : unifSpec.Range u,
          NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (f x)) := by
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, liftM_same, id_eq] at hNo
        dsimp only [restrictAnsAt] at hNo
        exact (noMPrimHkdfFree_query_bind_iff (ℓ := ℓ) (Pt := Pt) (S := S) (ansB := ansB) (.inl u) _).1 hNo
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget, simMPrimAdv, liftM_same, id_eq, StateT.run_bind]
      change (StateT.lift (query u : ProbComp (unifSpec.Range u))).run st >>= _ =ᵈ
        (StateT.lift (query u : ProbComp (unifSpec.Range u))).run st >>= _
      simp only [StateT.run_lift, bind_assoc, pure_bind]
      exact EvalDistEq.bind (EvalDistEq.refl _) fun x => ih x (hNo' x) st hSt
    · obtain ⟨hSafe, hNo'⟩ := noMPrimHkdfFree_restrictAnsAt_inr (.inl (.inl p)) f hNo
      have hSafeP : isSharedRoSafePrimQuery p = true := by cases p with | hkdfDerive96 _ => cases hSafe | _ => exact hSafe
      have hLiftP : primImplSharedHkdf useRo S MP.P p = StateT.lift (primImpl MP.P p) := by
        cases p with | hkdfDerive96 _ => cases hSafe | _ => rfl
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, hSafeP, ↓reduceIte, simMPrimAdv, liftM_same, id_eq]
      rw [simulateQ_bind, simulateQ_liftM_stateT_ab, hLiftP]
      change (StateT.lift (primImpl MP.P p)).run st >>= _ =ᵈ (StateT.lift (primImpl MP.P p)).run st >>= _
      simp only [StateT.run_lift, bind_assoc, pure_bind]
      rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := primImpl MP.P p),
        ← WeaklyLawfulMonadAttach.attach_bind_val (x := primImpl MP.P p)]
      exact EvalDistEq.bind (EvalDistEq.refl _) fun x =>
        ih x.1 (hNo' ⟨x.1, (shortAnsAt_sum_inl_iff _ _ ansM (keyIndAnsBudget S) (.inl p) x.1).2 (hMpFit (.inl p) x.1 x.2)⟩) st hSt
    · obtain ⟨hSafe, hNo'⟩ := noMPrimHkdfFree_restrictAnsAt_inr (.inl (.inr p)) f hNo
      have hSafeS : isSharedRoSafeSessOp p.1 = true := hSafe
      let spC := SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, hSafeS, ↓reduceIte, simMPrimAdv, liftM_same, id_eq]
      rw [simulateQ_bind, simulateQ_liftM_stateT_ab]
      change (StateT.lift spC).run st >>= _ =ᵈ (StateT.lift spC).run st >>= _
      simp only [StateT.run_lift, bind_assoc, pure_bind]
      rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := spC), ← WeaklyLawfulMonadAttach.attach_bind_val (x := spC)]
      exact EvalDistEq.bind (EvalDistEq.refl _) fun x =>
        ih x.1 (hNo' ⟨x.1, (shortAnsAt_sum_inl_iff _ _ ansM (keyIndAnsBudget S) (.inr p) x.1).2 (hMpFit (.inr p) x.1 x.2)⟩) st hSt
    · obtain ⟨_, hNo'⟩ := noMPrimHkdfFree_restrictAnsAt_inr (.inr kq) f hNo
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, simMPrimAdv, liftM_same, id_eq]
      rw [simulateQ_bind]
      have hQKi : simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + kiImpl)
          (query (spec := unifSpec + keyIndSpec S) (.inr kq)) = kiImpl kq := by simp [QueryImpl.add_apply_inr]
      have hKiEq : (if useRo then pqxdhKeyIndImpl1KeyRo S MP.P kq else pqxdhKeyIndImpl1KeyReal S MP.P kq) = kiImpl kq := by
        cases useRo <;> rfl
      rw [hKiEq, hQKi, StateT.run_bind, StateT.run_bind,
        ← WeaklyLawfulMonadAttach.attach_bind_val (x := (kiImpl kq).run st),
        ← WeaklyLawfulMonadAttach.attach_bind_val (x := (kiImpl kq).run st)]
      refine EvalDistEq.bind (EvalDistEq.refl _) fun x => ?_
      have hKiShort : ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) kq x.1.1 ∧ KeyIndStateShort x.1.2 := by
        cases useRo with
        | false => exact pqxdhKeyIndImpl1KeyReal_shortAnsAt hP kq st hSt x.1 x.2
        | true => exact pqxdhKeyIndImpl1KeyRo_shortAnsAt hP kq st hSt x.1 x.2
      exact ih x.1.1 (hNo' ⟨x.1.1, (shortAnsAt_sum_inr_iff _ _ ansM (keyIndAnsBudget S) kq x.1.1).2 hKiShort.1⟩) x.1.2 hKiShort.2

theorem keyInd1KeyRealMPrimAdvantage_eq_realAdvantage_of_noHkdfFree {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    {ansM : (MPrimGA ℓ Pt).Domain → ℕ}
    (hMpFit : ∀ (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q),
      a ∈ support ((primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam) q) →
      ShortAnsAt (MPrimGA ℓ Pt) ansM q a)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hNo : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S))) oa)) :
    KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP oa =
      KeyInd1KeyRealAdvantage S MP.P ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa⟩ := by
  unfold KeyInd1KeyRealMPrimAdvantage KeyInd1KeyRealAdvantage pqxdhKeyInd1KeyRealMPrimExp
    pqxdhKeyInd1KeyRealExp pqxdhKeyInd1KeyExpForShared pqxdhKeyInd1KeyExpForHandshake
  congr 1; apply EvalDistEq.evalDist_eq
  exact EvalDistEq.bind (EvalDistEq.refl _) fun secb =>
    EvalDistEq.bind (evalDistEq_mprimShared_simMPrim_of_noHkdfFree false hP hMpFit oa hNo
      (KeyIndState.empty S secb) (keyIndStateShort_empty S secb)) fun _ => EvalDistEq.refl _

theorem keyInd1KeyRoMPrimSharedAdvantage_eq_roAdvantage_of_noHkdfFree {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    {ansM : (MPrimGA ℓ Pt).Domain → ℕ}
    (hMpFit : ∀ (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q),
      a ∈ support ((primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam) q) →
      ShortAnsAt (MPrimGA ℓ Pt) ansM q a)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hNo : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S))) oa)) :
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP oa =
      KeyInd1KeyRoAdvantage S MP.P ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa⟩ := by
  unfold KeyInd1KeyRoMPrimSharedAdvantage KeyInd1KeyRoAdvantage pqxdhKeyInd1KeyRoMPrimSharedExp
    pqxdhKeyInd1KeyExpForShared pqxdhKeyInd1KeyExpForHandshake
  congr 1; apply EvalDistEq.evalDist_eq
  exact EvalDistEq.bind (EvalDistEq.refl _) fun secb =>
    EvalDistEq.bind (evalDistEq_mprimShared_simMPrim_of_noHkdfFree true hP hMpFit oa hNo
      (KeyIndState.empty S secb) (keyIndStateShort_empty S secb)) fun _ => EvalDistEq.refl _

@[expose] def KeyIndMPrimSharedRoWitness {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ)
    (advK_ram : BoundedAdv (KeyIndAdversary S) b) : Prop :=
  ∃ g_exec : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    KeyIndMPrimProgRAMWithin ℓ Pt S w n_ki T D b q_mprim g_exec ∧
    advK_ram.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g_exec ()) ∧
    KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP (g_exec ()) = KeyInd1KeyRealAdvantage S MP.P advK_ram.1 ∧
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (g_exec ()) = KeyInd1KeyRoAdvantage S MP.P advK_ram.1

theorem keyIndMPrimSharedRoWitness_mono_D {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ : ℕ} {b : QueryBudget} {q_mprim : ℕ}
    {advK_ram : BoundedAdv (KeyIndAdversary S) b}
    (hD : D₁ ≤ D₂)
    (h : KeyIndMPrimSharedRoWitness ℓ S MP w n_ki T D₁ b q_mprim advK_ram) :
    KeyIndMPrimSharedRoWitness ℓ S MP w n_ki T D₂ b q_mprim advK_ram := by
  obtain ⟨g_exec, ⟨hQB, ⟨Sp, r, p, dOut, hBits, hRun⟩, hFit⟩, hSim, hReal, hSh⟩ := h
  exact ⟨g_exec, ⟨hQB, ⟨Sp, r, p, dOut, hBits.trans hD, hRun⟩, hFit⟩, hSim, hReal, hSh⟩

theorem keyInd1KeyReal_le_ro_add_of_sharedRoWitness {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D : ℕ} {b : QueryBudget} {q_mprim : ℕ} {ε_ro : ℝ≥0∞}
    {advK_ram : BoundedAdv (KeyIndAdversary S) b}
    (hWit : KeyIndMPrimSharedRoWitness ℓ S MP w n_ki T D b q_mprim advK_ram)
    (hRo : KeyIndRoSoundMPrimAt ℓ Pt S MP w n_ki T D b q_mprim ε_ro) :
    KeyInd1KeyRealAdvantage S MP.P advK_ram.1 ≤
      KeyInd1KeyRoAdvantage S MP.P advK_ram.1 + ε_ro := by
  obtain ⟨g_exec, hProg, _, hRealEq, hSharedEq⟩ := hWit
  have hStep := hRo g_exec hProg; rwa [hRealEq, hSharedEq] at hStep

/-! ## 3. Session `InSec*` collapse & `KeyInd` `InSec*MPrim` insertion -/

@[expose] def toScalarVals (E : SessInSecValues) : SessScalarVals where
  cka := E.cka; prng := E.prng; chainPrg := E.chainPrg; saltPrf := E.saltPrf
  multiWireOtcca := E.multiWireOtcca; rootPrg := E.rootPrg; extractPrf := E.extractPrf; expandPrg := E.expandPrg

theorem sessionBoundScalar_eq_sessionAbstractBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues) :
    sessionBoundScalar C Dh encPt qep q δ (toScalarVals E) = sessionAbstractBound C Dh encPt qep q δ E := rfl

@[expose] def sessMPrimLeafPredsEqOn (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt)
    (w T D q q_mprim : ℕ) : SessLeafPreds Pt ℓ where
  cka L := ∃ L' B_ram, AdvEq L L' ∧ _root_.CryptoGames.CKA.MakesAtMostQueries B_ram (2 + 2 * q) ∧
    SessMPrimOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget MP w T D (2 + 2 * q) q_mprim B_ram ∧
    deqOnAnsAt (spec := CkaGA Pt) ckaAnsBudget L' B_ram
  prng L := ∃ L' B_ram, AdvEq L L' ∧ PRFPRNG.MakesAtMostQueries B_ram (min (2 + 2 * q) (q + 3)) ∧
    SessMPrimOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget MP w T D (min (2 + 2 * q) (q + 3)) q_mprim B_ram ∧
    deqOnAnsAt (spec := PrngGA Pt) prngAnsBudget L' B_ram
  chainPrg L := ∃ B_ram, SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B_ram ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin → L rc =ᵈ B_ram rc
  saltPrf L := ∃ L' B_ram, AdvEq L L' ∧
    SessMPrimOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget MP w T D (fsQA q) q_mprim B_ram ∧
    deqOnAnsAt (spec := SaltPrfGA) saltPrfAnsBudget L' B_ram
  multiWireOtcca L := ∃ L' B_ram,
    (∀ b, (lWire MP.sP.C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds MP.sP.C protoSignalCodec ℓ MP.sP.encT L) =ᵈ
      (lWire MP.sP.C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds MP.sP.C protoSignalCodec ℓ MP.sP.encT L')) ∧
    SessMPrimOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) MP w T D (fsQA q) q_mprim B_ram ∧
    deqOnAnsAt (spec := MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) L' B_ram
  rootPrg L := ∃ B_ram, SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B_ram ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin → L rc =ᵈ B_ram rc
  extractPrf L := ∃ L' B_ram, AdvEq L L' ∧
    SessMPrimOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget MP w T D (q + 1) q_mprim B_ram ∧
    deqOnAnsAt (spec := PtPrfGA Pt) ptPrfAnsBudget L' B_ram
  expandPrg L := ∃ B_ram, SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B_ram ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin → L rc =ᵈ B_ram rc

theorem sessLeafPredsBounded_evalSessMPrimInSecs_eqOn (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ) :
    SessLeafPredsBounded MP.sP.C MP.sP.Dh MP.sP.encPt MP.sP.encT qep q
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T D q q_mprim)
      (toScalarVals (evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim)) where
  cka_le := fun h_ep hh _ _ ⟨_, B_ram, hAdv, hQ, hB, hDeq⟩ => by
    rw [ckaAdvantage_congr_advEq (dhScheme MP.sP.Dh) 1 h_ep hAdv, cka_advantage_eq_of_deqOnAnsAt hPt MP.sP.Dh h_ep hDeq]
    exact le_iSup_of_le h_ep (le_iSup_of_le hh (le_iSup_of_le B_ram (le_iSup_of_le ⟨hQ, hB⟩ le_rfl)))
  prng_le := fun _ _ ⟨_, B_ram, hAdv, hQ, hB, hDeq⟩ => by
    rw [prngAdvantage_congr_advEq (rootPRNG MP.sP.C.F MP.sP.encPt) hAdv, prng_advantage_eq_of_deqOnAnsAt MP.sP.C MP.sP.encPt hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le ⟨hQ, hB⟩ le_rfl)
  chainPrg_le := fun idx hidx _ ⟨B_ram, hB, hDeq⟩ => by
    rw [prgAdvantage_congr_prgEq (lChainPRG MP.sP.C.F idx) (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le idx (le_iSup_of_le hidx (le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)))
  saltPrf_le := fun _ ⟨_, B_ram, hAdv, hB, hDeq⟩ => by
    rw [prfAdvantage_congr_advEq (lSaltPRF32 MP.sP.C.F) hAdv, saltPrf_advantage_eq_of_deqOnAnsAt MP.sP.C hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  multiWireOtcca_le := fun _ ⟨_, B_ram, hBranch, hB, hDeq⟩ => by
    rw [multiWireOtccaAdvantage_congr_branch MP.sP.C ℓ MP.sP.encT hBranch,
      multiWireOtcca_advantage_eq_of_deqOnAnsAt MP.sP.C ℓ MP.sP.encT hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  rootPrg_le := fun _ ⟨B_ram, hB, hDeq⟩ => by
    rw [prgAdvantage_congr_prgEq (rootKdfAsPrg MP.sP.C.F (MP.sP.encPt 0)) (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  extractPrf_le := fun _ ⟨_, B_ram, hAdv, hB, hDeq⟩ => by
    rw [prfAdvantage_congr_advEq (extractPRF MP.sP.C.F MP.sP.encPt) hAdv, ptPrf_advantage_eq_of_deqOnAnsAt MP.sP.C MP.sP.encPt hDeq]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)
  expandPrg_le := fun _ ⟨B_ram, hB, hDeq⟩ => by
    rw [prgAdvantage_congr_prgEq (expandPRG MP.sP.C.F) (prg64_prgEq_of_wireMin hDeq)]
    exact le_iSup_of_le B_ram (le_iSup_of_le hB le_rfl)

theorem le_inSecKeyInd1KeyRealMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt} {w n_ki T D : ℕ} {b : QueryBudget} {q_mprim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) b) (hIn : KeyIndMPrimRAMWithin ℓ Pt S MP w n_ki T D b.q_total q_mprim B.1.run) :
    KeyInd1KeyRealAdvantage S MP.P B.1 ≤ InSecKeyInd1KeyRealMPrim ℓ Pt S MP w n_ki T D b q_mprim :=
  le_iSup_of_le B (le_iSup_of_le hIn le_rfl)

theorem le_inSecGapSigMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt} {w T D q_sig q_ddh q_prim q_sess : ℕ} {A : GapSigEufCmaAdv}
    (hB : A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim) (hR : GapSigMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A) :
    GapSigEufCma MP.P MP.P.isValidDhTriple A ≤ InSecGapSigMPrim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess :=
  le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecGapDhMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt} {w T D q_ddh q_sig q_prim q_sess : ℕ} {A : GapDhWithSignAdv}
    (hB : A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim) (hR : GapDhMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A) :
    GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 A ≤ InSecGapDhMPrim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess :=
  le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem le_inSecKemShCrMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt} {w T D q_prim q_sess : ℕ} {A : KemShCrAdv}
    (hB : A.Bounded ∧ A.q_prim ≤ q_prim) (hR : KemShCrMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A) :
    KemShCr MP.P A ≤ InSecKemShCrMPrim ℓ Pt MP w T D q_prim q_sess :=
  le_iSup_of_le A (le_iSup_of_le hB (le_iSup_of_le hR le_rfl))

theorem pqxdhKeyIndAdvantageBoundActiveδ_mono {S : Setup} {q_on : ℕ} {δ s₁ s₂ k₁ k₂ g₁ g₂ : ℝ≥0∞}
    (hs : s₁ ≤ s₂) (hk : k₁ ≤ k₂) (hg : g₁ ≤ g₂) :
    pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₁ k₁ g₁ ≤ pqxdhKeyIndAdvantageBoundActiveδ S q_on δ s₂ k₂ g₂ := by
  unfold pqxdhKeyIndAdvantageBoundActiveδ pqxdhKeyIndBoundActive; dsimp only; gcongr

theorem unboundedSide_of_pqxdhAddrBudget {S : Setup} {b : QueryBudget} {w n T_A : ℕ}
    (hS : SetupFits32 S) (hw : RAMWordWindow w) (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n)) : UnboundedSide S b w n := by
  refine ⟨hw, hn, hnMax, hS, ramWidthOK_mono_time ?_ hOK⟩
  have hSplitMono : _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b b.q_ro ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    unfold _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM; dsimp only
    have hq : min b.q_ro b.q_total ≤ min (b.q_ro + b.q_roRoot) b.q_total := by omega
    have hlog1 := Nat.log_mono_right (b := 2) (show min b.q_ro b.q_total + 1 ≤ min (b.q_ro + b.q_roRoot) b.q_total + 1 by omega)
    have hlog2 := Nat.log_mono_right (b := 2) (show min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1 ≤ min (b.q_ro + b.q_roRoot) b.q_total + 2 * min b.q_on b.q_total + 1 by omega)
    gcongr
  have hRT : pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) ≤
      ramTime (min (_root_.SignalPqxdh.Security.stepCostBudgetRAM S b)
        (_root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))) b.q_total (keyIndNIO n) := by
    unfold pqxdhRAMTimeMin _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit
    by_cases h : _root_.SignalPqxdh.Security.stepCostBudgetRAM S b ≤ _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b b.q_ro
    · exact (Nat.min_le_left _ _).trans (ramTime_mono (by omega) le_rfl le_rfl)
    · exact (Nat.min_le_right _ _).trans (ramTime_mono (by omega) le_rfl le_rfl)
  unfold pqxdhAddrBudget pqxdhTimeH; dsimp only; omega

@[expose] def KeyIndMPrimRoLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_ki : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
  ∀ (MP : ModelPrimBundle ℓ Pt) (δ_kem : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P → KemDeltaCorrect MP.P δ_kem →
  ∀ (b_ki : QueryBudget) (w n T_ki D_B cAdvK : ℕ),
    let nIO := n + 2 ^ 18
    RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
    RAMWidthOK w (16 * pqxdhAddrBudget S b_ki T_ki nIO) nIO → Fits w D_B →
    ∀ (B : BoundedAdv (KeyIndAdversary S) b_ki),
      KeyIndMPrimRAMWithin ℓ Pt S MP w n T_ki D_B b_ki.q_total cAdvK B.1.run →
      KeyInd1KeyRoAdvantage S MP.P B.1 ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w (pqxdhTimeH S b_ki b_ki.q_ro T_ki nIO) (pqxdhDescH D_ki D_B) cAdvK

/-! ## 4. Query-fit, Word-RAM budgets, Direct-DSL links & Flat-Linked Lemma 3 Bridge -/

@[expose] def AllBhKiQueriesFit {α : Type} (S : Setup) (ℓ n_ki : ℕ)
    (oa : OracleComp (unifSpec + BhG S ℓ) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (match t with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n_ki | _ => True) ∧ ∀ u, r u)
    oa

theorem allGameQueriesFit_mono {κ α : Type} {G : OracleSpec κ} [BitCodec G.Domain]
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (oa : OracleComp (unifSpec + G) α) (h : AllGameQueriesFit n₁ oa) :
    AllGameQueriesFit n₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
    rcases q with _ | _
    · exact fun v => ih v (h v)
    · exact ⟨h.1.trans hle, fun v => ih v (h.2 v)⟩

theorem allBhKiQueriesFit_of_allGameQueriesFit {α : Type} (S : Setup) (ℓ n : ℕ)
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (h : AllGameQueriesFit n oa) : AllBhKiQueriesFit S ℓ n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
    rcases q with _ | ((kq | _) | _)
    · exact fun v => ih v (h v)
    · exact ⟨by have h1 : (false :: false :: BitCodec.encode kq).length ≤ n := h.1; simp only [List.length_cons] at h1; omega, fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩

@[expose] def bhAnsBudgetTight (S : Setup) (ℓ : ℕ) : (BhG S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 2 ^ 17
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => 8 * ℓ + 1024
  | .inr _ => 18 * ℓ + 2 ^ 26

@[expose] def isBhDlOrIj {S : Setup} {ℓ : ℕ} : (BhG S ℓ).Domain → Prop
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => True
  | _ => False

@[expose] def bhAnsBudgetBit0 (S : Setup) (ℓ : ℕ) : (BhG S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 2 ^ 17
  | .inr _ => 18 * ℓ + 2 ^ 26

theorem bhAnsBudgetTight_le_bit0 (S : Setup) (ℓ : ℕ) (q : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ q ≤ bhAnsBudgetBit0 S ℓ q := by
  rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp only [bhAnsBudgetTight, bhAnsBudgetBit0] <;> omega

theorem bhAnsBudgetBit0_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ) (q : (BhG S ℓ).Domain) :
    bhAnsBudgetBit0 S ℓ q ≤ sessionGameAnsBound ℓ qep n := by
  rcases q with (_ | _) | _ <;>
    (unfold sessionGameAnsBound sessionAnsSlack bhAnsBudgetBit0; dsimp only; omega)

@[expose] def ramMPrimWordsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) : ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => True
  | fuel + 1, W_rem, c =>
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .next c' =>
            match p[c.pc]? with
            | some (.query ptr len _ _) =>
                if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
                  c'.time - c.time - 1 ≤ W_rem ∧ ramMPrimWordsAt spec w p maxTime ansBudget fuel (W_rem - (c'.time - c.time - 1)) c'
                else ramMPrimWordsAt spec w p maxTime ansBudget fuel W_rem c'
            | _ => ramMPrimWordsAt spec w p maxTime ansBudget fuel W_rem c'
        | _ => True

@[expose] def RAMPhaseMPrimWordsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T W_mp : ℕ) (ansBudget : spec.Domain → ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ c₀, ramLoad w snap bs = some c₀ → ramMPrimWordsAt spec w p T ansBudget T W_mp c₀

@[expose] def RAMComputesWithinCanonWordsWhere {ι : Type} (spec : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (memOK : Finset ℕ → Prop) (qBufOK : ℕ → List Bool → Prop)
    (f : In → OracleComp (unifSpec + spec) Out) (n_in : ℕ) (ansBudget : spec.Domain → ℕ) (T Q W_mp Sp D : ℕ) : Prop :=
  ∃ (r : ℕ) (p : RAMProgram r) (dOut : Out),
    ramProgramBits p + (BitCodec.encode dOut).length ≤ D ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec w p T Q Sp ansBudget memOK
        (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem)) (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      RAMPhaseMPrimWordsAt spec w p T W_mp ansBudget (RAMSnapshot.empty r) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM w RAMMacros.none p dOut T x) (f x)

@[expose] def KeyIndMPrimRAMWithinWords {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D q_ki q_mprim W_mp : ℕ) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_ki ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWordsWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n_ki (2 ^ 17)) (2 ^ 20))) T (q_ki + q_mprim) W_mp Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  MainSecurity.AllQueriesFit n_ki oa

@[expose] def BhAnsWordWFSat (w : ℕ) (S : Setup) (ℓ : ℕ) : (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop
  | .inl (.inl _), _ => True
  | .inl (.inr _), r => ∀ idx, r = some idx → idx < 2 ^ (w - 2)
  | .inr ⟨_, .inl (.inl (.inl _))⟩, _ => True
  | .inr ⟨_, .inl (.inl (.inr _))⟩, r => ∀ t i m, r = some (CryptoGames.SM.RecvResult.accepted t i m) → t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31)
  | .inr ⟨_, .inl (.inr _)⟩, r => ∀ t i m, r = some (CryptoGames.SM.RecvResult.accepted t i m) → t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31)
  | .inr ⟨_, .inr _⟩, r => ∀ g, r = some g → g.epoch < 2 ^ (w - 32) ∧ g.chainEpochs.length < 2 ^ (w - 32) ∧ ∀ e ∈ g.chainEpochs, e < 2 ^ (w - 32)

theorem qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    b.q_total + qStart + (∑ k ∈ Finset.range qStart, qs k) + 2 < 2 ^ (w - 32) := by
  obtain ⟨hw64, _⟩ := hWin
  set nIO := sessionIOBound ℓ qep n; set qDR := ∑ k ∈ Finset.range qStart, qs k; set qTot := b.q_total + qStart + qDR
  have hnIO : 2 ^ 28 ≤ nIO := by dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega
  have hTime : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    show 1024 * ((qTot + 1) * (nIO + 1)) ≤ 65536 * bhE2ECostBudgetMin S b qStart qDR ((Finset.range qStart).sup qs) qep ℓ + 1024 * ((qTot + 1) * (nIO + 1)) + 1024; omega
  have hMul2 : 2 ^ 38 * (qTot + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO :=
    le_trans (by nlinarith) hTime
  have hW_lt : (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by unfold RAMWidthOK at hW; omega)
  have hMul3 : 2 ^ 39 * (qTot + 2) < 2 ^ w := by nlinarith
  rw [show (2 : ℕ) ^ w = 2 ^ 32 * 2 ^ (w - 32) by rw [← Nat.pow_add, show 32 + (w - 32) = w by omega]] at hMul3
  have : 2 ^ 32 ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) (by decide)
  nlinarith

inductive BhMPrimOrGameRAMWithin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w nIO nAns T_B D_B_in qTot c_B : ℕ) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop where
  | pureGame {addrBound n_q : ℕ} (hC : c_B = 0) (hAddr : addrBound ≤ 3 * 2 ^ (w - 4)) (hnq : n_q ≤ nIO)
      (hGame : GameAdvRAMWithinAt (BhGA S ℓ) addrBound w n_q (fun _ => nAns) T_B qTot D_B_in B_A)
  | withMPrim {ansB : (BhGA S ℓ).Domain → ℕ} {T_B_exec c_B_exec W_B_exec : ℕ}
      (hAns_lo : ∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) (hAns_hi : ∀ q, ansB q ≤ nAns)
      (hT_slack : T_B_exec + 640 * c_B_exec + 12 * W_B_exec ≤ T_B) (hc_slack : c_B_exec ≤ c_B)
      (g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      (hQ_bh : IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) qTot)
      (hQ_mp : IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) c_B_exec)
      (hSp : ∃ Sp, RAMComputesWithinCanonWordsWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
        (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
        (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
        g 0 (ansBudgetSum (mprimAnsBudget ℓ) ansB) T_B_exec (qTot + c_B_exec) W_B_exec Sp D_B_in)
      (hEqOn : deqOnAnsPred (spec := BhG S ℓ) (fun q a => ShortAnsAt (BhG S ℓ) ansB q a ∧ BhAnsWordWFSat w S ℓ q a) B_A
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (g ())))

structure KeyIndMPrimTransducerLinksSlack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_ki : ℕ) (S : Setup) (ℓ : ℕ) : Prop where
  sig_link :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
    ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
    ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
      ∀ (B : BoundedAdv (KeyIndAdversary S) b),
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
        ∀ R_sig : OracleRAMTransducer,
          RAMRedForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
            SigInHonest SigDdhAnsHonest sigChalPreds ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
            (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) →
          let sig := sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
          sig.Bounded →
          ∃ sigNat : GapSigEufCmaAdv,
            (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧ sigNat.q_ddh ≤ gdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b + cAdvK) ∧
            GapSigMPrimRAMWithin ℓ Pt MP.sP w (pqxdhTimeH S b b.q_ro T_ki nIO) (pqxdhDescH D_ki D_B) cAdvK sigNat ∧
            GapSigEufCma MP.P MP.P.isValidDhTriple sig ≤ GapSigEufCma MP.P MP.P.isValidDhTriple sigNat
  gdh_link :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
    ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
    ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
      ∀ (B : BoundedAdv (KeyIndAdversary S) b),
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
        ∀ R_gdh : OracleRAMTransducer,
          RAMRedForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
            GdhInHonest SigDdhAnsHonest gdhChalPreds ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
            (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) →
          let gdh := gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
          gdh.Bounded →
          ∃ gdhNat : GapDhWithSignAdv,
            (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b ∧ gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧ gdhNat.q_prim ≤ gdhPrimQueryBudget S b + cAdvK) ∧
            GapDhMPrimRAMWithin ℓ Pt MP.sP w (pqxdhTimeH S b b.q_ro T_ki nIO) (pqxdhDescH D_ki D_B) cAdvK gdhNat ∧
            GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdh ≤ GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat
  shcr_link :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
    ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
    ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
      ∀ (B : BoundedAdv (KeyIndAdversary S) b),
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b)
            ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr (fun _ => True) (KeyIndAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b + cAdvK) ∧
            KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * pqxdhTimeH S b b.q_ro T_ki nIO) (pqxdhDescH D_ki D_B) cAdvK shcrNat ∧
            KemShCr MP.P shcr ≤ KemShCr MP.P shcrNat

theorem keyIndRo_le_of_form1_slack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {D_ki : ℕ} {S : Setup} {ℓ : ℕ}
    (hForm1 : Form1KeyIndForAbstract D_ki S) (hLinks : KeyIndMPrimTransducerLinksSlack (Pt := Pt) D_ki S ℓ)
    (hLaw : LawfulBitCodec Pt) (hPt512 : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (MP : ModelPrimBundle ℓ Pt) (δ_kem : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) (hKem : KemDeltaCorrect MP.P δ_kem)
    (b_ki : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * pqxdhAddrBudget S b_ki T_ki (keyIndNIO n)) (keyIndNIO n))
    (hFits : Fits w D_B) (hT : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki) (hc : c_exec ≤ cAdvK)
    (B : BoundedAdv (KeyIndAdversary S) b_ki)
    (hBMPrim : KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b_ki.q_total c_exec W_exec B.1.run) :
    KeyInd1KeyRoAdvantage S MP.P B.1 ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w (pqxdhTimeH S b_ki b_ki.q_ro T_ki (keyIndNIO n)) (pqxdhDescH D_ki D_B) cAdvK := by
  obtain ⟨Rsig, Rgdh, Rshcr, hRsig, hRgdh, hRshcr, hAdv⟩ := hForm1 b_ki w n (unboundedSide_of_pqxdhAddrBudget hS hw hnMin hnMax hW)
  obtain ⟨hsigB, hshcrB, hgdhB, hBound⟩ := hAdv B hBMPrim.2
  obtain ⟨_, hsigQ, hsigR, hsigLe⟩ := hLinks.sig_link hLaw hPt512 hS MP hP hSpqr b_ki w n T_ki T_exec D_B cAdvK c_exec W_exec hw hnMin hnMax hW hFits hT hc B hBMPrim Rsig hRsig hsigB
  obtain ⟨_, hgdhQ, hgdhR, hgdhLe⟩ := hLinks.gdh_link hLaw hPt512 hS MP hP hSpqr b_ki w n T_ki T_exec D_B cAdvK c_exec W_exec hw hnMin hnMax hW hFits hT hc B hBMPrim Rgdh hRgdh hgdhB
  obtain ⟨_, hshcrQ, hshcrR, hshcrLe⟩ := hLinks.shcr_link hLaw hPt512 hS MP hP hSpqr b_ki w n T_ki T_exec D_B cAdvK c_exec W_exec hw hnMin hnMax hW hFits hT hc B hBMPrim Rshcr hRshcr hshcrB
  exact (hBound MP.P hP hSpqr δ_kem hKem).trans (pqxdhKeyIndAdvantageBoundActiveδ_mono
    (hsigLe.trans (le_inSecGapSigMPrim hsigQ hsigR))
    (hshcrLe.trans (le_inSecKemShCrMPrim hshcrQ hshcrR))
    (hgdhLe.trans (le_inSecGapDhMPrim hgdhQ hgdhR)))

@[expose] def AdvKMPrimLinkBSlack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in c_B : ℕ), RAMWordWindow w →
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n → RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO → Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b; let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
    let cAdvK := c_B + modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A → AllBhKiQueriesFit S ℓ n B_A →
      BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A →
      ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
        T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧ c_exec ≤ cAdvK ∧
        KeyIndMPrimRAMWithin ℓ Pt S MP w n T_ki D_B b_ki.q_total cAdvK advK_ram.1.run ∧
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b_ki.q_total c_exec W_exec advK_ram.1.run ∧
        deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run

@[expose] def SessLeafMPrimBoundB {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in c_B : ℕ), RAMWordWindow w →
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n → RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO → Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let T_sess := modelTimeSess S ℓ qep b qStart qs T_B n; let D_sessH := sessionDescH D_sess D_B
    let cSess := c_B + modelSessMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A →
      BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns T_B D_B_in qTot c_B B_A →
      ∀ k < qStart, ∀ flip : Bool,
        let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
        let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ => (Re.prefixRed k).eval2 o.2 flip qTot false
        ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
          (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
          𝒟[oa_dsl >>= fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_dsl o)].boolBias ≤
            𝒟[oa_ram >>= fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
              (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_ram o)].boolBias ∧
          (∀ o ∈ support oa_ram, CryptoGames.SM.MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
          SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
            (fun o => dslMaps (qs k) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k))) A_sm_ram

theorem bhAnsBudgetTight_le_modelGameAnsBudget (S : Setup) (ℓ qep : ℕ) (q : (BhGA S ℓ).Domain) :
    bhAnsBudgetTight S ℓ q ≤ modelGameAnsBudget S ℓ qep q := by
  rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp [bhAnsBudgetTight, modelGameAnsBudget] <;> omega

theorem modelGameAnsBudget_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ) (q : (BhGA S ℓ).Domain) :
    modelGameAnsBudget S ℓ qep q ≤ sessionGameAnsBound ℓ qep n := by
  rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp [modelGameAnsBudget, sessionGameAnsBound, sessionAnsSlack] <;> omega

@[expose] def AdvKMPrimLinkBSlackSharedRoPureAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_B D_B_in : ℕ) (ansB : (BhGA S ℓ).Domain → ℕ),
    RAMWordWindow w →
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_B_in + D_comp
    modelWireMin ≤ n → RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO → Fits w D_B →
    (∀ q, bhAnsBudgetTight S ℓ q ≤ ansB q) → (∀ q, ansB q ≤ nAns) →
    let qDR := ∑ k ∈ Finset.range qStart, qs k; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b; let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
    let cAdvK := modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A → AllBhKiQueriesFit S ℓ n B_A →
      GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n ansB T_B qTot D_B_in B_A →
      ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
        T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧ c_exec ≤ cAdvK ∧
        KeyIndMPrimRAMWithin ℓ Pt S MP w n T_ki D_B b_ki.q_total cAdvK advK_ram.1.run ∧
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b_ki.q_total c_exec W_exec advK_ram.1.run ∧
        deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run ∧
        KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki D_B b_ki cAdvK advK_ram

theorem modelSecureAbstractAt_flat {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (D_comp D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hAdvK : AdvKMPrimLinkBSlackSharedRoPureAt (Pt := Pt) D_comp S ℓ)
    (hClause2 :
      LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_kem δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → KemDeltaCorrect P δ_kem → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n T_A D_A : ℕ), RAMWordWindow w → modelWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n) → Fits w (ramLinkFactor * D_A) →
        ∀ (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
          ModelAdversaryPerInstanceBounded A b qStart qs →
          GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (modelAdvRun A) →
          let qDR := ∑ k ∈ Finset.range qStart, qs k; let qInst := Finset.sup (Finset.range qStart) qs
          let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩; let b_ki := keyIndReductionBudget S qStart b
          let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (modelTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
          let cAdvK := modelAdvKMPrimCap S ℓ qep b qStart qs; let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
          KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => modelAdvRun A) ()⟩ ≤
            pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim (ramLinkFactor * D_A + D_ki) cAdvK)
    (hSessLeaf :
      LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) → SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n T_A D_A : ℕ), RAMWordWindow w → modelWireMin ≤ n →
        RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n) → Fits w (ramLinkFactor * D_A) →
        ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S B_A b qStart qs →
          GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A B_A →
          ∀ k < qStart, ∀ flip : Bool,
            let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
            let qTot := b.q_total + qStart + qDR; let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
            let T_sess := modelTimeSess S ℓ qep b qStart qs T_A n; let D_sessH := ramLinkFactor * D_A + D_sess
            let cSess := modelSessMPrimCap S ℓ qep b qStart qs; let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
            let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
            let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ => (Re.prefixRed k).eval2 o.2 flip qTot false
            ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
              (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
              𝒟[oa_dsl >>= fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_dsl o)].boolBias ≤
                𝒟[oa_ram >>= fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT) (A_sm_ram o)].boolBias ∧
              (∀ o ∈ support oa_ram, CryptoGames.SM.MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
              SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k) (fun o => o.1.2.2)
                (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
                (fun o => dslMaps (qs k) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k))) A_sm_ram) :
    ModelSecureAbstractAt (Pt := Pt) D_comp D_ki D_sess S ℓ := by
  intro hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_kem δ_dh δ_spqr hP_crypto hSpqr hKem hSG hSpqrKem
    b qStart qs hq32 w n T_A D_A nIO D_B hWin hnMin hW hFitsDB
    qDR qTot MP b_ki T_ki T_prim D_prim T_sess D_sessH cAdvK cSess sessSum A hA_inst hHC hA_ram
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEqK⟩ := hPtFixed; exact fun p => (hEqK p).le.trans hk
  have hFitsDA : Fits w (ramLinkFactor * D_A) := lt_of_le_of_lt (Nat.le_add_right _ _) hFitsDB
  let B_A := modelAdvRun A; let qInst := Finset.sup (Finset.range qStart) qs
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  have hBh := bhTargetAdvPerInstanceBounded_modelAdvRun hA_inst
  have hA_fit := allGameQueriesFit_of_gameAdvRAMWithinAt hA_ram
  have hfitIO := allGameQueriesFit_mono (n_le_sessionIOBound ℓ qep n) B_A hA_fit
  have hComposedDsl : ComposedAdvantage (modelIface (ℓ := ℓ) P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A ≤
      2 * KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ +
        (∑ k ∈ Finset.range qStart, ⨆ flip : Bool, 𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
            3 qep (configRefuseEarlyBobCorr decT encT) ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
        2 * (qDR : ℝ≥0∞) * δ_spqr := by
    have hSpqrStep := composedAdvantage_le_sessionTracked_add_two_mul_qDR_mul_delta S P C K
      hSG.encaps1_total hSpqrKem ℓ qep decT encT A hBh.dr hHC
    rw [← mul_assoc] at hSpqrStep
    exact hSpqrStep.trans
      (add_le_add (sessionTracked_bias_le_redsHalted (Pt := Pt) S ℓ P C K qep decT encT hP_crypto.toWellFormedPrimitivesδ b qStart qs B_A (targetAdvPerInstanceBounded_of_bh hBh)).2.2 le_rfl)
  have hSessSumLe :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool, 𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1) ℓ o.1.2.2)
          3 qep (configRefuseEarlyBobCorr decT encT) ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) ≤
        sessSum := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt := Finset.mem_range.mp hk
    obtain ⟨_, oa_ram, A_sm_ram, hBiasLe, hMQ_ram, hInP⟩ :=
      hSessLeaf hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP_crypto hSpqr hSG b qStart qs hq32 w n T_A D_A hWin hnMin hW hFitsDA B_A hBh hA_ram k hk_lt flip
    have hStepSess := boolBias_gameRTrackHalted_session_mixAvg_mw_le (Pt := Pt) ℓ C K Dh encPt encT decT
      hSG.encaps1_total hSG.sym_roundtrip hSG.plain_bound hSG.dh_commutes hSG.x25519_realizes
      hSG.dec_enc hSG.enc_ne_dummy hSG.dh_zero hSG.dh_ker_uniform qep (qs k) (hq32 k hk_lt) δ_dh
      hSG.dh_base_coll oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram hMQ_ram
    have hCollapse := sessionAdvantageMixAvgGMW_le_of_preds C Dh encPt encT qep (qs k) δ_dh oa_ram
      (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) _ A_sm_ram
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T_sess D_sessH (qs k) cSess)
      (toScalarVals (evalSessMPrimInSecs ℓ Pt MP qep (qs k) w T_sess D_sessH cSess))
      hInP (sessLeafPredsBounded_evalSessMPrimInSecs_eqOn ℓ Pt hPtLe MP qep (qs k) w T_sess D_sessH cSess)
    rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
    exact hBiasLe.trans (hStepSess.trans hCollapse)
  obtain ⟨_, _, _, advK_ram, _, _, hAdvK_mprim', _, hAdvK_eqOn, hAdvK_shared'⟩ :=
    hAdvK hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP_crypto hSpqr hSG b qStart qs hq32
      w n T_A D_A (modelGameAnsBudget S ℓ qep) hWin hnMin hW hFitsDB
      (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep)
      (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      B_A hBh hfitIO (allBhKiQueriesFit_of_allGameQueriesFit S ℓ n B_A hA_fit) hA_ram
  have hAdvK_real_eq := keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP_crypto hAdvK_eqOn
  have hAdvK_ro_eq := keyInd1KeyRo_advantage_eq_of_deqOnAnsAt hP_crypto hAdvK_eqOn
  refine ⟨hComposedDsl.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hAdvK_real_eq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim')) zero_le) hSessSumLe) le_rfl),
    fun hnMax ε_ro hRoSound => ?_⟩
  have hRoStep := keyInd1KeyReal_le_ro_add_of_sharedRoWitness (MP := MP) hAdvK_shared' hRoSound
  rw [← hAdvK_real_eq, ← hAdvK_ro_eq] at hRoStep
  exact hComposedDsl.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (hRoStep.trans (add_le_add (hClause2 hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_kem δ_dh hP_crypto hSpqr hKem hSG b qStart qs hq32 w n T_A D_A hWin hnMin hnMax hW hFitsDA A hA_inst hA_ram) le_rfl)) zero_le) hSessSumLe) le_rfl)

/-! ### Phase-Level `NoMPrimHkdfFree` Chain for `R_kind` (`KindNoHkdfLoop` / `KindNoHkdfChain`) -/

@[expose] def KindNoHkdfLoop {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (R : OracleRAMTransducer) : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      ∀ bOut : Bool,
        NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := W_chal) ansB)
          (MainSecurity.evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)))
  | fuel + 1, c0, c1, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      (∀ bOut : Bool,
        NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := W_chal) ansB)
          (MainSecurity.evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)))) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if CryptoVerification.E2E.bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c1 - 1 else c1
        let phase := simulateQ (restrictAnsAt (spec := W_chal) ansB)
          (MainSecurity.evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP
            (MainSecurity.stepFuel w R.tStep R.tStepK
              (CryptoVerification.E2E.RAM.bhGame S ℓ) gq) snap (BitCodec.encode gq))
        NoMPrimHkdfFree phase ∧
        ∀ p ∈ support phase, KindNoHkdfLoop S ℓ w nIO ansB R fuel c0' c1' p.2)

@[expose] def KindNoHkdfChain {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel cnt0 cnt1 : ℕ)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let initPhase := simulateQ (restrictAnsAt (spec := W_chal) ansB)
    (MainSecurity.evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
      (RAMSnapshot.empty R.r) (BitCodec.encode ()))
  NoMPrimHkdfFree initPhase ∧
  ∀ p ∈ support initPhase, KindNoHkdfLoop S ℓ w nIO ansB R qFuel cnt0 cnt1 p.2

end Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
