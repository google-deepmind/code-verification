/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MainHaltedAdapterBound
import Computational.Proofs.LibsignalCli.MainHaltedCompBound
import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.DslMaps
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Abstract Word-RAM Headline Bridge for the PQXDH CLI (`Cli/AbstractBridge`, SC6)

Untrusted, proofs only (`Computational/Proofs/`). Proves the Main abstract word-RAM CLI headline
bridges (`cliElfSecureAnyKemAbstractAt_of_cliLink`, `cliElfSecureAbstractAt_of_cliLink`,
`cliElfSecureAbstract_of_cliLink`, `cliElfSecureAbstract_of_directLinksSlack`, and their binary
counterparts `cliPqxdhBinaryCorrectAndSecure*Abstract*_of_cliLink` /
`cliPqxdhBinaryCorrectAndSecureAbstract_of_directLinksSlack`) targeting
`Computational/Specifications/LibsignalCli/HeadlineAbstract.lean`:

1. **Raw tracker-halted ELF Clause-1 spine (`cliDslRawClause1_elf` & `ClampOutBh.cliDslRawClause1_elf_of_BA`,
   100% CLOSED):**
   Combines `cliHaltedAdapterCoupling_tblAtomic`, `haltedCompositionRedsBound_redsHalted`,
   `gameRSessionTracked_kemFailCoreTracker_eq`, and `cliPqAdvantage_le_add_kemFail_and_badProb`
   to bound `CliPqxdhAdvantage` by `2 * KeyInd1KeyRealAdvantage S P advK_B` plus the raw
   `gameRTrackHalted` prefix sum on any coupled `B_A` (`cliDslBA S ℓ A`, `clampSmIdxBh`, or
   A2's `w = 64`-safe list-backed `cliDslBA_hop1`), routing directly into SC5's
   `boolBias_gameRTrackHalted_session_mixAvg_le` and direct DSL-to-Native links (`AdvKMPrimLinkBSlack`
   and `SessLeafMPrimLinkB`) with **zero** intermediate Form-1 `evalRAMPhase` wrappers (`D_comp` /
   `D_sess_fam` / `.ok`).
2. **Concrete `X25519Pt` codec, `SessionGroupAndKemOK`, `SpqrOutBounded`, 2-hop CLI `desc`
   arithmetic, `RAMWidthOK`, and `InSec*` collapses (100% CLOSED):**
   - `lawful_x25519Pt`, `x25519Pt_fixed_width` (`k = 256 ≤ 512`), `realSessionGroupAndKemOK`, and
     `modelPrims_spqrOutBounded` discharge all concrete `X25519Pt` and `modelPrims` side conditions.
   - `two_hop_cli_desc_le_cliAdviceBudget`: proves the 2-hop description recurrence
     `ramLinkFactor * (ramLinkFactor * D_A + step₁) + modelAdviceBudget ≤ ramLinkFactor ^ 2 * D_A +
     cliAdviceBudget` under KARN's Hop-1 `compNodes` bound `step₁ ≤ 2 ^ 51`.
   - `cliRAMWidthOK_model_of_addrBudget`, `cliRAMWidthOK_comp_of_addrBudget`,
     `cliRAMWidthOK_sess_of_addrBudget`, and `cliRAMWidthOK_pqxdh_of_addrBudget` derive all L3, L2,
     and L1 `RAMWidthOK` side conditions from
     `RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)`.
   - `cliElfSecureAbstractAt_of_anyKem`: unconditional Round-3 CRYSTALS-Kyber-1024 specialization
     via `kyber1024_kem_delta_correct_proof`.
3. **`w = 64`-compatible direct DSL-to-Native link bundle (`CliAbstractLinksAt` / `CliAbstractLinks`):**
   - `CliHop1AdapterMPrimLink`: bank-`1..2` (`< 3 * 2 ^ (w - 4)`) Hop-1 CLI adapter link into SC5's
     `BhMPrimOrGameRAMWithin.withMPrim` at `bhAnsBudgetTight S ℓ` (`18 * ℓ + 2 ^ 26` on `.sm`,
     with `(T_B_exec, c_B_exec, W_B_exec)` slack `T_B_exec + 640 * c_B_exec + 12 * W_B_exec ≤ cliTimeAdapted`).
   - `AdvKMPrimLinkBSlack` & `SessLeafMPrimLinkB`: shared 1:1 with SC5 (`Composition/AbstractBridge` §7).
   - `KeyIndRoLinkSlack`: Clause-2 ROM handshake link (satisfied by both `KeyIndMPrimRoLink` and
     L5's `KeyIndUnboundedRAMHyps` + SC5's `KeyIndMPrimTransducerLinksSlack` via
     `keyIndRoLinkSlack_of_kindHyps`).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAns GameAdvRAMWithinBudget
  LawfulBitCodec RAMComputesWithinAt RAMComputesWithinCanonWhere RAMWidthOK RAMWordWindow
  TargetRAMWithin eqOnAnsAt linkOverhead ramLinkFactor ramWireMax)
open _root_.MainSecurity.RAMBound (AllGameQueriesFit ramTime)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KemDeltaCorrect
  KeyInd1KeyRealAdvantage KeyInd1KeyRoAdvantage KeyIndAdversary KeyIndQuery Primitives
  QueryBounded QueryBudget Setup pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget
  keyIndAnsBudget pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.MLKEM (kyber1024KemKeyGen)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet (extractPRF rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (lChainPRG lSaltPRF32 lWire)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect
  CliReachesSampleNttStuck CliRun CliSpecPqxdh CliSpecPqxdhOrExcusedAbort
  Inputs cliRun realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliHonestSendCoins CliKemFailProb CliPqxdhAdvantage CliPqxdhExcusedAbort PEParams SessAdv
  UnreachedPqxdhPrimitives bhAdapterCostBudget bhAdapterCostBudgetByKind bhE2ECostBudget
  bhE2ECostBudgetByKindN cliGameAdversaryReassoc configRefuseEarlyBobCorr
  keyIndReductionBudget modelPrims paramsIdsWithSpqr realUnreachedPrims
  sessionSchemeFixedSpk stageOneAsProbComp v1SessionRedsHaltedClamped
  withExcusedAbortTerm)
open CryptoVerification.E2E.Abstract (BhCliGA CkaGA CliAbstractConclusion InSecKeyInd1KeyRealMPrim
  KeyIndMPrimRAMWithin KeyIndRoSoundMPrimAt ModelPrimBundle PrngGA PtPrfGA SaltPrfGA
  SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin SessionGroupAndKemOK WireGA ckaAnsBudget
  cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap cliAdviceBudget cliGameAnsBudget
  cliKeyIndPrimAdviceBudget
  cliModelPrimsA cliSessMPrimCap cliTimeAdapted cliTimeKi cliTimeSess cliWireMin evalSessMPrimInSecs
  fsQA modelAddrBudget modelAdvKMPrimCap modelAdviceBudget modelSessMPrimCap modelTimeKi
  modelTimeSess pqxdhKeyIndMPrimInSecBoundδ prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget
  sessionAbstractBound sessionAdviceBudget sessionCostSum sessionDescH sessionGameAnsBound
  sessionIOBound sessionStepTimeMax sessionTimeH sessionWireMin wireAnsBudget)
open CryptoVerification.LibsignalCli.Abstract (CliPqxdhBinaryCorrectAndSecureAbstract
  CliPqxdhBinaryCorrectAndSecureAbstractAt CliPqxdhBinaryCorrectAndSecureAnyKemAbstract
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt CliPqxdhElfSecureAbstract
  CliPqxdhElfSecureAbstractAt CliPqxdhElfSecureAnyKemAbstract CliPqxdhElfSecureAnyKemAbstractAt)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs ModelRAMFamily kindAdv kindWireN modelRAMTime
  modelRAMTimeByKind prefixStage1 prefixStage2 sessionRAMTimeMax)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_base_fiber_prob_le x25519Dh_commutes x25519Dh_kerUniform x25519Dh_zero
  x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims
  (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.MainHaltedAdapterBound (cliHaltedAdapterCoupling_tblAtomic)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh (CliHaltedPointwiseCoupled
  CliHonestModelAligned bhTargetAdvPerInstanceBounded_of_target
  cliDslRawClause1_elf_honestCoins_of_aligned cliDslRawClause1_elf_of_BA
  cliDslRawClause1_elf_of_coupled)
open Computational.Proofs.WordRAM.Form1.Cli.Link (cliDslAdvK cliDslBA cliDslRe)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkBSlack
  AllBhKiQueriesFit BhMPrimOrGameRAMWithin KeyIndMPrimRAMWithinWords KeyIndMPrimRoLink
  KeyIndMPrimSharedRoWitness KeyIndMPrimTransducerLinksSlack deqOnAnsAt
  keyInd1KeyReal_advantage_eq_of_deqOnAnsAt keyInd1KeyReal_le_ro_add_of_sharedRoWitness
  keyInd1KeyRo_advantage_eq_of_deqOnAnsAt keyIndRo_le_of_form1_slack le_inSecKeyInd1KeyRealMPrim
  modelRAMWidthOK_comp_nIO_of_addrBudget ramWidthOK_pqxdh_of_modelAddrBudget sessLeafPredsBounded_evalSessMPrimInSecs_eqOn
  sessMPrimLeafPredsEqOn sessionBoundScalar_eq_sessionAbstractBound sessionCostSum_mono toScalarVals)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB)
open Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
  (boolBias_gameRTrackHalted_session_mixAvg_mw_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  KeyIndAdvOK KeyIndUnboundedRAMHyps pqxdhKeyIndForAbstract_of_kindHyps)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessLeafPredsBounded
  SessMixMapsInPreds ramTime_mono ramWidthOK_mono sessionAdvantageMixAvgGMW_le_of_preds)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)

namespace Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge

/-! ## 1. Raw tracker-halted ELF Clause-1 spine (100% CLOSED) -/

/-- Monotonicity of `withExcusedAbortTerm` in its inner advantage bound. -/
theorem withExcusedAbortTerm_mono {Pt : Type} (S : Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (Wp : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (exc? : Option (Inputs → Prop)) {r₁ r₂ : ℝ≥0∞} (h : r₁ ≤ r₂) :
    withExcusedAbortTerm S run X Wp ℓ qep decT encT A exc? r₁ ≤
      withExcusedAbortTerm S run X Wp ℓ qep decT encT A exc? r₂ := by
  cases exc? with
  | none => exact h
  | some _ => exact add_le_add h le_rfl

/-- **Raw tracker-halted ELF Clause-1 bound (`cliDslRawClause1_elf`)** at `B_A = cliDslBA S ℓ A`. -/
theorem cliDslRawClause1_elf (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let B_A := cliDslBA S ℓ A
    QueryBounded (cliDslAdvK S ℓ X qep b qStart qs A) (keyIndReductionBudget S qStart b) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams)
              (cliDslAdvK S ℓ X qep b qStart qs A) +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o =>
                  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                    realPEParams.C.F realPEParams.Q.K
                    (sessionSchemeFixedSpk
                      (paramsIdsWithSpqr realPEParams.C
                        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                        o.1.1 o.1.2.1)
                      ℓ o.1.2.2)
                    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                    ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) := by
  intro qTot Re B_A
  have hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs :=
    (cliHaltedAdapterCoupling_tblAtomic (Pt := X25519Pt) S ℓ).2.1
      x25519DecT x25519EncT A b qStart qs hA
  obtain ⟨hQ_ki, _hQ_sm, hRaw⟩ :=
    cliDslRawClause1_elf_of_BA S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
      B_A hB_qb rfl
  exact ⟨hQ_ki, hRaw⟩

/-! ## 2. Concrete `X25519Pt` codec, `SessionGroupAndKemOK`, 2-hop `desc`, & `RAMWidthOK` (100% CLOSED) -/

/-- `instBitCodecX25519PtAbstract` (`bitCodecPt x25519EncT x25519DecT`) is unconditionally a
`LawfulBitCodec`. -/
theorem lawful_x25519Pt : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey x25519DecT_x25519EncT

/-- Every `X25519Pt` point encodes in exactly `256 ≤ 512` bits under `instBitCodecX25519PtAbstract`. -/
theorem x25519Pt_fixed_width : ∃ k ≤ 512, ∀ p : X25519Pt, (BitCodec.encode p).length = k :=
  ⟨256, by decide, fun p => pk_len (x25519EncT p)⟩

/-- Pointwise `≤ 512`-bit encoding bound on `X25519Pt`. -/
theorem x25519Pt_encode_le_512 (p : X25519Pt) : (BitCodec.encode p).length ≤ 512 := by
  have h := pk_len (x25519EncT p)
  change (BitCodec.encode (x25519EncT p)).length ≤ 512
  omega

/-- Concrete `SessionGroupAndKemOK` instance at `(realPEParams, x25519Dh, x25519Delta)` under
`ℓ < 10 ^ 6`. -/
theorem realSessionGroupAndKemOK {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) :
    SessionGroupAndKemOK ℓ realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT
      x25519DecT x25519Delta where
  encaps1_total := fun hdr rand h =>
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl).1 hdr rand h
  sym_roundtrip := aes256Dec_aes256Enc
  plain_bound := hℓ
  dh_commutes := x25519Dh_commutes
  x25519_realizes := x25519RealizesDh_realCrypto
  dec_enc := x25519DecT_x25519EncT
  enc_ne_dummy := x25519EncT_ne_dummyKey
  dh_zero := x25519Dh_zero
  dh_ker_uniform := x25519Dh_kerUniform
  dh_base_coll := x25519Dh_base_fiber_prob_le

/-- From `RAMWidthOK w (16 * cliAddrBudget …) (sessionIOBound ℓ qep n)`, derives Hop-2's
`modelAddrBudget` `RAMWidthOK` side condition at `T_B = cliTimeAdapted S ℓ qep b qStart qs T_A n`. -/
theorem cliRAMWidthOK_model_of_addrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_A n : ℕ)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n)
      (sessionIOBound ℓ qep n) :=
  hW

/-- From `RAMWidthOK w (16 * cliAddrBudget …) (sessionIOBound ℓ qep n)`, derives the L3 composition
`RAMWidthOK` side condition at `nIO = sessionIOBound ℓ qep n`. -/
theorem cliRAMWidthOK_comp_of_addrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_A n : ℕ)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO :=
  modelRAMWidthOK_comp_nIO_of_addrBudget hW

/-- From `RAMWidthOK w (16 * cliAddrBudget …) (sessionIOBound ℓ qep n)`, derives each per-session
`k < qStart` `SessionRAMLink` `RAMWidthOK` side condition at `nIO = sessionIOBound ℓ qep n`. -/
theorem cliRAMWidthOK_sess_of_addrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_A n : ℕ)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) :
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) nIO) nIO := by
  intro nIO
  let qInst := Finset.sup (Finset.range qStart) qs
  have hqk : qs k ≤ qInst := Finset.le_sup (f := qs) (Finset.mem_range.mpr hk)
  have hStep : sessionRAMTimeMax ℓ qep (qs k) nIO ≤ sessionStepTimeMax ℓ qep qInst n := by
    change ramTime (sessionCostSum ℓ qep (qs k)) (qs k + 2) nIO ≤
      ramTime (sessionCostSum ℓ qep qInst) (qInst + 2) (sessionIOBound ℓ qep n)
    exact ramTime_mono (sessionCostSum_mono hqk) (by omega) le_rfl
  refine ramWidthOK_mono ?_ le_rfl hW
  dsimp only [qInst, nIO] at hStep ⊢
  unfold cliAddrBudget modelAddrBudget sessionTimeH
  dsimp only
  omega

/-! ## 3. Description-budget monotonicity on `KeyIndMPrimRAMWithin` & `sessMPrimLeafPredsEqOn` -/

theorem keyIndMPrimRAMWithin_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ q_ki q_mprim : ℕ}
    (hD : D₁ ≤ D₂) {oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool}
    (h : KeyIndMPrimRAMWithin ℓ Pt S MP w n_ki T D₁ q_ki q_mprim oa) :
    KeyIndMPrimRAMWithin ℓ Pt S MP w n_ki T D₂ q_ki q_mprim oa := by
  rcases h with ⟨⟨g, hq1, hq2, ⟨Sp, r, p, dOut, hBits, hRun⟩, hSim⟩, hFit⟩
  exact ⟨⟨g, hq1, hq2, ⟨Sp, r, p, dOut, hBits.trans hD, hRun⟩, hSim⟩, hFit⟩

theorem keyIndMPrimRAMWithinWords_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {w n_ki T D₁ D₂ q_ki q_mprim W_mp : ℕ}
    (hD : D₁ ≤ D₂) {oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool}
    (h : KeyIndMPrimRAMWithinWords ℓ S MP w n_ki T D₁ q_ki q_mprim W_mp oa) :
    KeyIndMPrimRAMWithinWords ℓ S MP w n_ki T D₂ q_ki q_mprim W_mp oa := by
  rcases h with ⟨⟨g, hq1, hq2, ⟨Sp, r, p, dOut, hBits, hRun⟩, hSim⟩, hFit⟩
  exact ⟨⟨g, hq1, hq2, ⟨Sp, r, p, dOut, hBits.trans hD, hRun⟩, hSim⟩, hFit⟩


/-! ## 4. Named, `w = 64`-compatible link obligations (`CliHop1AdapterMPrimLink`, `CliAbstractLinksAt`) -/

/-- **OPEN obligation 1 (`CliHop1AdapterMPrimLink`, CLI Hop-1 native word-RAM adapter link):**
links any native word-RAM CLI adversary `A` in bank `0` (`< 2 ^ (w - 4)`) with the `w = 64`-safe
list-backed CLI-to-model adapter in banks `1..2` (`< 3 * 2 ^ (w - 4)`), producing a coupled `BhG S ℓ`
adversary `B_A` (matching `cliDslBA S ℓ A` on `bhE2EExpWithKiSessionTracked (kemFailCoreTracker ...)
true`) represented by SC5's `BhMPrimOrGameRAMWithin.withMPrim` at `bhAnsBudgetTight S ℓ`
(`18 * ℓ + 2 ^ 26` on `.sm`) with `(T_B_exec, c_B_exec, W_B_exec)` slack
`T_B_exec + 640 * c_B_exec + 12 * W_B_exec ≤ cliTimeAdapted`.

### Satisfiability argument (at `D_step1 = 2 ^ 51`, `w = 64` safe)
* **`w = 64`-safe DSL adapter (`Hop1AdapterList`):** replaces `cliToModelAdapterProgTblAtomic`'s
  256-bit `pack32PbytesE`/`pack392BytesE` bundle map keys with a bounded list of length
  `≤ M_spk_on := min (min b.q_on b.q_total) S.N_spk_tot` (`< 2 ^ 64` under `SetupFits32 S`) and
  guards `.sm (idx, sq)` by `idx < qStart` (`< 2 ^ (w - 4)` by `ClampOutBh.qStart_lt_of_cliAddrBudget`),
  preserving exact `bhE2EExpWithKiSessionTracked` distributions and keeping `compSize ≤ 2 ^ 19`
  (`ramDescH < 2 ^ 42`, relocated `D_step1 ≤ 2 ^ 51`).
* **Per-query `bhAnsBudgetTight` (`18 * ℓ + 2 ^ 26` on `.sm`):** `e2eEncodeSessionRecord` prepends
  `< 6,912,010 < 2 ^ 23` bits to `EpochGhost.ofGhost g`, so incoming `.sm` answers within
  `18 * ℓ + 2 ^ 26` produce CLI wire answers `< 18 * ℓ + 2 ^ 28 ≤ sessionGameAnsBound ℓ qep n`,
  keeping `p_A` within its answer allowance. -/
@[expose] def CliHop1AdapterMPrimLink (D_step1 : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  SetupFits32 S →
  ℓ < 10 ^ 6 →
  ∀ (X : UnreachedPqxdhPrimitives),
    CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
  ∀ (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_A D_A : ℕ),
    RAMWordWindow w →
    cliWireMin ≤ n →
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) nIO →
    Fits w (ramLinkFactor * D_A + D_step1) →
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A qTot D_A
        (cliGameAdversaryReassoc A) →
      let P := modelPrims X realPEParams
      let MP := cliModelPrimsA ℓ P
      ∃ B_A : OracleComp (unifSpec + BhG S ℓ) Bool,
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
        CliHaltedPointwiseCoupled S ℓ X qep A B_A ∧
        AllGameQueriesFit nIO B_A ∧
        AllBhKiQueriesFit S ℓ n B_A ∧
        BhMPrimOrGameRAMWithin S ℓ MP w nIO nAns
          (cliTimeAdapted S ℓ qep b qStart qs T_A n)
          (ramLinkFactor * D_A + D_step1)
          qTot
          (cliAdapterStepCostMin S ℓ b qStart qDR)
          B_A

/-- **Flat-linked bundle of word-RAM link obligations for the Main CLI Abstract Headline
(`CliPqxdhElfSecureAbstractAt D_cli D_ki D_sess S ℓ`, flat exponent `1` on `ramLinkFactor`):**
1. Coupled `BhG S ℓ` adversary `B_A` (`TargetAdvPerInstanceBounded` + `CliHaltedPointwiseCoupled`);
2. **Clause 1:** native `advK_ram` in `KeyIndMPrimRAMWithin` at
   `(cliTimeKi, ramLinkFactor * D_A + D_cli, cAdvK)` with `deqOnAnsAt` against `Re.kindRed.eval B_A`;
3. **Clause 2 (`n ≤ ramWireMax`):** flat 3-stage `KeyInd1KeyRoAdvantage` bound
   `≤ pqxdhKeyIndMPrimInSecBoundδ` at `(3 * pqxdhTimeH ..., ramLinkFactor * D_A + D_ki, cAdvK)`;
4. **Session leaves (`k < qStart`, `flip : Bool`):** flat Bank-`0..3` `(oa_ram, A_sm_ram)`
   matching `Re.prefixRed k` with `SessMixMapsInPreds` at
   `(cliTimeSess, ramLinkFactor * D_A + D_sess, cSess)`. -/
@[expose] def CliAbstractLinksAt (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  SetupFits32 S →
  ℓ < 10 ^ 6 →
  ∀ (X : UnreachedPqxdhPrimitives),
    CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
  ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect (modelPrims X realPEParams) δ_kem →
  ∀ (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_A D_A : ℕ),
    RAMWordWindow w →
    cliWireMin ≤ n →
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) nIO →
    Fits w (ramLinkFactor * D_A + D_cli) →
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A qTot D_A
        (cliGameAdversaryReassoc A) →
      let P := modelPrims X realPEParams
      let MP := cliModelPrimsA ℓ P
      let b_ki := keyIndReductionBudget S qStart b
      let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
      let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
      let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
      let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
      let cSess := cliSessMPrimCap S ℓ qep b qStart qs
      let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
        x25519DecT x25519EncT b qStart qDR qInst
      ∃ B_A : OracleComp (unifSpec + BhG S ℓ) Bool,
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
        CliHaltedPointwiseCoupled S ℓ X qep A B_A ∧
        CliHonestModelAligned S ℓ X qep A B_A ∧
        (∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
          KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli)
            b_ki.q_total cAdvK advK_ram.1.run ∧
          deqOnAnsAt (spec := SignalPqxdh.keyIndSpec S) (keyIndAnsBudget S)
            (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run ∧
          KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli)
            b_ki cAdvK advK_ram) ∧
        (n ≤ ramWireMax →
          KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
            pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
              (ramLinkFactor * D_A + D_ki) cAdvK) ∧
        (∀ k < qStart, ∀ flip : Bool,
          let oa_dsl := stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)
          let A_sm_dsl := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
            (Re.prefixRed k).eval2 o.2 flip qTot false
          ∃ (St : Type) (oa_ram : ProbComp ((IdentityKey × IdentityKey × BitVec 256) × St))
            (A_sm_ram : (IdentityKey × IdentityKey × BitVec 256) × St → SessAdv ℓ),
            𝒟[oa_dsl >>= fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr realPEParams.C
                      (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  (A_sm_dsl o)].boolBias ≤
              𝒟[oa_ram >>= fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr realPEParams.C
                      (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  (A_sm_ram o)].boolBias ∧
            (∀ o ∈ support oa_ram, CryptoGames.SM.MakesAtMostQueries (A_sm_ram o) (qs k)) ∧
            SessMixMapsInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep (qs k)
              (fun o => o.1.2.2)
              (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess (ramLinkFactor * D_A + D_sess)
                (qs k) cSess)
              (fun o => dslMaps (qs k)
                (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
                  o.1.1 o.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
              A_sm_ram)

/-- Default `CliAbstractLinksAt` instantiated at
`(cliAdviceBudget, cliKeyIndPrimAdviceBudget, sessionAdviceBudget) = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliAbstractLinks (S : Setup) (ℓ : ℕ) : Prop :=
  CliAbstractLinksAt cliAdviceBudget cliKeyIndPrimAdviceBudget sessionAdviceBudget S ℓ

/-! ## 5. Abstract Headline Bridges -/

/-- **Per-run abstract ELF-direct CLI conclusion (`CliAbstractConclusion`, flat exponent `1` on
`ramLinkFactor`)** from `CliAbstractLinksAt`. -/
theorem cliAbstractConclusion_elf_of_cliLink (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hSetup : SetupFits32 S)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (δ_spqr : ℝ≥0∞) (hSpqrKem : realPEParams.Q.K.CorrectWith δ_spqr)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ)
    (hwWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A)
    (hRAM : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A))
    (hLinks : CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliAbstractConclusion D_cli D_ki D_sess S ℓ w n T_A D_A (cliRun elf) X
      (modelPrims X realPEParams) (some (CliReachesSampleNttStuck elf)) δ_kem δ_spqr qep b
      qStart qs A := by
  let P := modelPrims X realPEParams
  let MP := cliModelPrimsA ℓ P
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let b_ki := keyIndReductionBudget S qStart b
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
  let D_B := ramLinkFactor * D_A + D_cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
  let D_prim := ramLinkFactor * D_A + D_ki
  let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
  let D_sessH := ramLinkFactor * D_A + D_sess
  let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
  let cSess := cliSessMPrimCap S ℓ qep b qStart qs
  let Re := cliDslRe S ℓ X qep b qStart qs
  have hSG := realSessionGroupAndKemOK hℓ
  obtain ⟨B_A, hB_tgt, _hCoupled, hAligned, ⟨advK_ram, hAdvK_mprim, hAdvK_eqOn, hAdvK_shared⟩,
      hClause2, hSessLeaf⟩ :=
    hLinks hSetup hℓ X hP δ_kem hKemBin qep b qStart qs hq32 w n T_A D_A hwWin hnMin hW hFitsD
      A hA hRAM
  obtain ⟨_hQB_dsl, _hMQ_dsl, hRaw⟩ :=
    cliDslRawClause1_elf_honestCoins_of_aligned S ℓ elf X hSpec hP δ_kem hKemBin δ_spqr hSpqrKem
      qep hℓ b qStart qs hq32 A hA hCoins B_A hB_tgt hAligned
  have hKiRealEq :
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 :=
    keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP hAdvK_eqOn
  have hKiRoEq :
      KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRoAdvantage S P advK_ram.1 :=
    keyInd1KeyRo_advantage_eq_of_deqOnAnsAt hP hAdvK_eqOn
  have hSessSum_le :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) ≤
      ∑ k ∈ Finset.range qStart,
        sessionAbstractBound realPEParams.C x25519Dh x25519EncPt qep (qs k) x25519Delta
          (evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess D_sessH cSess) := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt : k < qStart := Finset.mem_range.mp hk
    obtain ⟨St, oa_ram, A_sm_ram, hBias_le, hMQ_ram, hInP⟩ := hSessLeaf k hk_lt flip
    have hStep1 := boolBias_gameRTrackHalted_session_mixAvg_mw_le ℓ realPEParams.C realPEParams.Q.K
      x25519Dh x25519EncPt x25519EncT x25519DecT
      hSG.encaps1_total hSG.sym_roundtrip hℓ hSG.dh_commutes hSG.x25519_realizes
      hSG.dec_enc hSG.enc_ne_dummy hSG.dh_zero hSG.dh_ker_uniform
      qep (qs k) (hq32 k hk_lt) x25519Delta hSG.dh_base_coll
      oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram hMQ_ram
    have hCollapse := sessionAdvantageMixAvgGMW_le_of_preds realPEParams.C x25519Dh x25519EncPt
      x25519EncT qep (qs k) x25519Delta oa_ram (fun o => o.1.1) (fun o => o.1.2.1)
      (fun o => o.1.2.2)
      (fun o => dslMaps (qs k)
        (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
          o.1.1 o.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
      A_sm_ram
      (sessMPrimLeafPredsEqOn ℓ X25519Pt MP w T_sess D_sessH (qs k) cSess)
      (toScalarVals (evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess D_sessH cSess))
      hInP
      (sessLeafPredsBounded_evalSessMPrimInSecs_eqOn ℓ X25519Pt x25519Pt_encode_le_512 MP
        qep (qs k) w T_sess D_sessH cSess)
    rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
    exact hBias_le.trans (hStep1.trans hCollapse)
  refine ⟨?_, fun hnMax ε_ro hRo => ?_⟩
  · have hC1 : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki D_B b_ki cAdvK :=
      le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim
    refine hRaw.trans (withExcusedAbortTerm_mono S (cliRun elf) X realPEParams ℓ qep
      x25519DecT x25519EncT A _ ?_)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hKiRealEq.le.trans hC1) zero_le) hSessSum_le) le_rfl) le_rfl
  · have hRoStep : KeyInd1KeyRealAdvantage S P advK_ram.1 ≤
        KeyInd1KeyRoAdvantage S P advK_ram.1 + ε_ro :=
      keyInd1KeyReal_le_ro_add_of_sharedRoWitness (MP := MP) hAdvK_shared hRo
    have hL1Step : KeyInd1KeyRoAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK :=
      hClause2 hnMax
    have hC2 : KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK + ε_ro := by
      rw [← hKiRealEq, ← hKiRoEq] at hRoStep
      exact hRoStep.trans (add_le_add hL1Step le_rfl)
    refine hRaw.trans (withExcusedAbortTerm_mono S (cliRun elf) X realPEParams ℓ qep
      x25519DecT x25519EncT A _ ?_)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hC2 zero_le) hSessSum_le) le_rfl) le_rfl

/-- **KEM-generic abstract ELF-direct CLI security (`CliPqxdhElfSecureAnyKemAbstractAt`)** from
`CliAbstractLinksAt`. -/
theorem cliElfSecureAnyKemAbstractAt_of_cliLink (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hLinks : CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhElfSecureAnyKemAbstractAt D_cli D_ki D_sess S ℓ elf := by
  intro hSetup kemKeyGen _X _P hKemValid hKemColl δ_kem hKemBin δ_spqr hSpqrKem qep hℓ b qStart qs
    hq32 w n T_A D_A hwWin hnMin hW hFitsD A hA hCoins hRAM
  exact cliAbstractConclusion_elf_of_cliLink D_cli D_ki D_sess S ℓ elf
    (realUnreachedPrims kemKeyGen) (hSpec _) hSetup
    (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A hwWin hnMin hW hFitsD A hA
    hCoins hRAM hLinks

/-- **Unconditional Kyber-1024 specialization (`CliPqxdhElfSecureAnyKemAbstractAt` →
`CliPqxdhElfSecureAbstractAt`)** via `kyber1024_kem_delta_correct_proof`. -/
theorem cliElfSecureAbstractAt_of_anyKem (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hAny : CliPqxdhElfSecureAnyKemAbstractAt D_cli D_ki D_sess S ℓ elf) :
    CliPqxdhElfSecureAbstractAt D_cli D_ki D_sess S ℓ elf := by
  obtain ⟨hValid, hDelta⟩ := kyber1024_kem_delta_correct_proof
  intro hSetup hKemColl ε hGap δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A hwWin hnMin
    hW hFitsD A hA hCoins hRAM
  exact hAny hSetup kyber1024KemKeyGen hValid hKemColl (ε + 1 / 2 ^ 112) (hDelta ε hGap)
    δ_spqr hSpqrKem qep hℓ b qStart qs hq32 w n T_A D_A hwWin hnMin hW hFitsD A hA hCoins hRAM

/-- **Abstract ELF-direct CLI security (`CliPqxdhElfSecureAbstractAt`)** at concrete
`kyber1024KemKeyGen` from `CliAbstractLinksAt`. -/
theorem cliElfSecureAbstractAt_of_cliLink (D_cli D_ki D_sess : ℕ)
    (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hLinks : CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhElfSecureAbstractAt D_cli D_ki D_sess S ℓ elf :=
  cliElfSecureAbstractAt_of_anyKem D_cli D_ki D_sess S ℓ elf
    (cliElfSecureAnyKemAbstractAt_of_cliLink D_cli D_ki D_sess S ℓ elf hSpec hLinks)

/-- **Default-budget abstract ELF-direct CLI security (`cliElfSecureAbstract_of_cliLink`)** at
`(cliAdviceBudget, cliKeyIndPrimAdviceBudget, sessionAdviceBudget) = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliElfSecureAbstract_of_cliLink (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hLinks : CliAbstractLinks S ℓ) :
    CliPqxdhElfSecureAbstract S ℓ elf :=
  cliElfSecureAbstractAt_of_cliLink cliAdviceBudget cliKeyIndPrimAdviceBudget sessionAdviceBudget
    S ℓ elf hSpec hLinks

/-- **Default-budget KEM-generic abstract ELF-direct CLI security.** -/
theorem cliElfSecureAnyKemAbstract_of_cliLink (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hLinks : CliAbstractLinks S ℓ) :
    CliPqxdhElfSecureAnyKemAbstract S ℓ elf :=
  cliElfSecureAnyKemAbstractAt_of_cliLink cliAdviceBudget cliKeyIndPrimAdviceBudget
    sessionAdviceBudget S ℓ elf hSpec hLinks

/-- **KEM-generic top-level abstract binary correctness & security** from Lemma 4 (`hL4`) and
`CliAbstractLinksAt`. -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt_of_cliLink
    (D_cli D_ki D_sess : ℕ) {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt D_cli D_ki D_sess bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, fun S ℓ => ?_⟩
  exact cliElfSecureAnyKemAbstractAt_of_cliLink D_cli D_ki D_sess S ℓ elf
    (fun X => (hElfBin X).1)
    (hLinks S ℓ)

/-- **Top-level abstract binary correctness & security** at concrete `kyber1024KemKeyGen`,
parameterized by `(D_cli, D_ki, D_sess)`. -/
theorem cliPqxdhBinaryCorrectAndSecureAbstractAt_of_cliLink
    (D_cli D_ki D_sess : ℕ) {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliAbstractLinksAt D_cli D_ki D_sess S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAbstractAt D_cli D_ki D_sess bytes := by
  rcases cliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt_of_cliLink D_cli D_ki D_sess hL4
      hLinks with ⟨elf, hParse, hElfBin, hSec⟩
  exact ⟨elf, hParse, hElfBin, fun S ℓ =>
    cliElfSecureAbstractAt_of_anyKem D_cli D_ki D_sess S ℓ elf (hSec S ℓ)⟩

/-- **Top-level abstract binary correctness & security** at default provable advice budgets
`(cliAdviceBudget, cliKeyIndPrimAdviceBudget, sessionAdviceBudget) = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliPqxdhBinaryCorrectAndSecureAbstract_of_cliLink {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAbstractAt_of_cliLink cliAdviceBudget cliKeyIndPrimAdviceBudget
    sessionAdviceBudget hL4 hLinks

/-- **Default-budget KEM-generic top-level abstract binary correctness & security.** -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_of_cliLink {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliAbstractLinks S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes :=
  cliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt_of_cliLink cliAdviceBudget
    cliKeyIndPrimAdviceBudget sessionAdviceBudget hL4 hLinks

end Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
