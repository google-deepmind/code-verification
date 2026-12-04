/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Assembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.ClassesInst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionMapsCaps
import Computational.Proofs.WordRAM.Session.ToMapsCongr
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.MainHaltedAdapterBound
import Computational.Proofs.LibsignalCli.MainHaltedCompBound
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.AtomicLift
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Decomposition and closure of the word-RAM CLI link obligations (`LinkDecomp`)

Untrusted. Decomposes the Main word-RAM CLI link obligations (`CliRAMConclusion` / `CliRAMRedsOK`)
into component simulation links, discharges the `fitBridgeR` length-filter agreement and the
Kyber-1024 `AnyKemRAM → RAM` specialization unconditionally, and eliminates `KeyIndRAMBody` /
`R.keyInd` into `PqxdhKeyIndRAMδ S` (L1):

* **§1 (`fitBridgeR` non-firing):** `modelPrimRun_fitBridgeR_eq_of_fit` proves that for any target
  computation `K`, if `AllGameQueriesFit n (MP.run W dW qW c K)` holds, then `fitBridgeR` in
  `kindWireN` produces the exact same `OracleComp` run as `unifBridge` in `kindWire` (including on
  post-cap queries, where both `fitBridgeR` and `capImpl` answer `dW` without changing state).
* **§2 (Unconditional `AllGameQueriesFit n (cliDslAdvK …).run`):** `cliDslAdvK_allGameQueriesFit`
  proves with zero open hypotheses that under `cliWireMin ≤ n`, `SetupFits32 S`, and
  `AllGameQueriesFit n (cliGameAdversaryReassoc A)`, every `KeyInd` query emitted by
  `redsHalted.kindRed ∘ cliDslBA` fits in `n` bits (`cliDslBA` forwards `.ki` queries verbatim, and
  `kindRedHalted`'s synthetic `.testSession` / `.revealSpkSk` queries take `≤ 214` bits under
  `SetupFits32 S`). Together with §1, `KindSimEq` at `kindWire` immediately gives `advK.run =
  cliDslAdvK.run` at `kindWireN`.
* **§3 (`sessionAdvantageBoundG` transfer along `PrefixSimEq`):** `sessionAdvantageBoundG_pair_map`
  factors `sessionAdvantageBoundG` through the pushforward `((ctx, A)) <$> oa`, so `PrefixSimEq`
  plus `MapsCongr.sessionAdvantageBoundG_congr` and `CompositionHaltedReds.makesAtMostQueries`
  discharge the prefix-term comparison and Stage-2 query bound.
* **§4 (`PqxdhKeyIndRAMδ` → `R.keyInd`):** `keyIndRedsOfPqxdh` selects `R.keyInd` from
  `PqxdhKeyIndRAMδ S` (or `KeyIndRAMHyps` via `pqxdhKeyIndRAMδ_of_kindHyps`), discharging both
  `KeyIndRAMRedsOK` and `KeyIndRAMBodyW` under `RAMWidthOK w (2 * pqxdhRAMTime S b n) n` (which
  `CliRAMWidthOK` provides at `b_ki = keyIndReductionBudget S qStart b`).
* **§5–§6 (Component assembly & Kyber-1024 specialization):** `cliRAMReds_of_components` builds
  `CliRAMReds` + `CliRAMRedsOK` + `CliRAMLinkW` from `(CliAdapterLink, PqxdhKeyIndRAMδ,
  CliSessionLink, CliModelLink)`, and `cliPqxdhElfSecureRAM_of_anyKemRAM` /
  `cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM` specialize the KEM-generic word-RAM CLI
  headlines to concrete Round-3 CRYSTALS-Kyber-1024 via `kyber1024_kem_delta_correct_proof`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal MeasureTheory
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer TwoStageRAMTransducer
  RAMTransducerMid RAMMacros RAMWordWindow RAMWidthOK TargetWireBridge capQ capImpl capDec
  natToBits)
open MainSecurity.RAMBound (AllGameQueriesFit ramWireMax unifBridge)
open CryptoGames (MACScheme WireAEAD)
open CryptoGames.CKA (DHFun)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins spqrV1)
open CryptoVerification.SignalSession (realPEParams CliRun CliSpecPqxdh
  CliSpecPqxdhOrExcusedAbort CliReachesSampleNttStuck cliRun CliPqxdhBinaryCorrect)
open CryptoVerification.E2E (Bytes SessAdv SessionMaps FsMaps PEParams CliPqxdhExcusedAbort
  CliGameAdversary CliGameAdversaryPerInstanceBounded cliGameAdversaryReassoc
  stageOneAsProbComp UnreachedPqxdhPrimitives keyIndReductionBudget modelPrims realUnreachedPrims
  CompositionCostedReductions SessionCostedReductionFamily bhPrefixFullBoundMixV1With
  v1SessionRedsHaltedClamped bhAdapterCostBudget bhE2ECostBudget
  bhClassifyGame bhClassifyGameOnly bhClassifyTarget bhClassifyTargetOnly
  bhGameSpec bhTargetGameSpec BHDRCtlQuery bhCtlUnStart
  boolBias_gameRTrackHalted_session_le configRefuseEarlyBobCorr paramsIdsWithSpqr
  sessionSchemeFixedSpk
  withExcusedAbortTerm CliPqxdhAdvantage CliKemFailProb
  prefixPrgAvg prefixPrfAvg prefixWireAvg prefixAdvAvg
  fsAeadMixtureBoundG fsAeadAuthMixtureCompBoundG hiddenSaltMixtureBoundG
  fig8MixShortAuthV1G fig8MixShortPrivV1G uniformStartMixtureBoundG sessionAdvantageBoundG)
open CryptoVerification.E2E.RAM (BhG MPrimG SessG ModelPrimArgs fitBridgeR kindWire kindWireN
  kindAdv prefixStage1 prefixStage2 adapterRun cliPrims cliSessPrims modelCls modelDflt
  CliRAMReds KeyIndRAMReds CliRAMRedsOK CliRAMWidthOK CliRAMConclusion CliAdapterRAMOK
  KeyIndRAMRedsOK SessionRAMFamily SessionRAMRedsOK ModelRAMFamily ModelRAMRedsOK
  adapterRAMTime adapterRAMTimeByKind modelRAMTime modelRAMTimeByKind sessionRAMTimeMax
  cliWireMin sessionMapsCaps_of_toMaps)

namespace Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp

open Computational.Proofs.WordRAM.Form1.Cli.Assembly (withExcusedAbortTerm_mono)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (allGameQueriesFit_kindAdv)
open Computational.Proofs.WordRAM.Form1.Cli.Link (cliDslBA cliDslRe cliDslAdvK cliDslPrefixTerm)
open Computational.Proofs.WordRAM.Form1.Composition.Link (KindSimEq PrefixSimEq
  stageOne_bind_pure prefixFields_of_pair_eq)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps sessionAdvantageBound_eq_G)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes SessAgree SessAgreeW SessCongrW
  SessPres WFits advCoin sessionAdvantageBoundG_congrW wireGameFit)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (sessCongr_of_toMaps)
open Computational.Proofs.WordRAM.Session.AdvTransfer (bhPrefixFullBoundMixV1With_eq_G)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses qbClasses_sessPres
  qbClasses_refuse qbClasses_adv)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndRAMHyps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind (pqxdhKeyIndRAMδ_of_kindHyps)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims
  (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519RealizesDh_realCrypto x25519EncT_ne_dummyKey x25519Dh_zero
  x25519Dh_kerUniform x25519Dh_base_fiber_prob_le)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedAdapterBound (cliHaltedAdapterCoupling_tblAtomic)
open Computational.Proofs.LibsignalCli.MainHaltedCompBound (haltedCompositionRedsBound_redsHalted)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (gameRSessionTracked_kemFailCoreTracker_eq)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_kemFail_and_badProb)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  oracleImplRTrackHalted transmitRTrackHalted challRTrackHalted deliverRTrackHalted
  sampledSessionPqrOf initKemFailTrack stepKemFailSend)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted makesAtMostQueries)
open Computational.Proofs.E2E.Dsl.AtomicLift (cliToModelAdapterProgTblAtomic_eval_eq
  cliToModelAdapterProgTblAtomic_perInstanceQueryBounds)
open Computational.Proofs.E2E.Dsl.ClampsLossless (aesCbcEncrypt_length_eq
  signalMsgNew_serialized_length_le)
open Computational.Proofs.E2E.Dsl.SmReachInv (GameReachInv gameReachInv_initState)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_fixedSpk_send
  partyReachInv_fixedSpk_receive spqrV1Send_pqMsg_length_le_96 serializedPartyAddresses_length_le_128)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)

/-! ## 0. Exposed word-RAM CLI stage projections -/

/-- Exposed adapted adversary `adapter ∘ A` of `CliRAMConclusion`. -/
@[expose] noncomputable def cliBARun (S : SignalPqxdh.Setup) (ℓ w : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  adapterRun S ℓ (cliPrims ℓ P) w qTot (bhAdapterCostBudget S b qStart qDR ℓ)
    (R.adapter b qStart qDR) (fun _ => cliGameAdversaryReassoc A)

/-- Exposed composition cost budget `c` of `CliRAMConclusion`. -/
@[expose] def cliCRun (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs) qep ℓ

/-- Exposed `KeyInd` adversary `kindRed ∘ B_A` of `CliRAMConclusion`. -/
@[expose] noncomputable def cliAdvKRun (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (R : CliRAMReds) (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) :
    SignalPqxdh.KeyIndAdversary S :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  kindAdv (cliPrims ℓ P) w qTot (cliCRun S ℓ qep b qStart qs) (kindWireN S ℓ X25519Pt n)
    (R.model P qep b qStart qDR qInst).kindRed (cliBARun S ℓ w R P b qStart qs A)

/-- Exposed Stage 1 of the `k`-th prefix adversary of `CliRAMConclusion`. -/
@[expose] noncomputable def cliStage1Run (S : SignalPqxdh.Setup) (ℓ w : ℕ)
    (R : CliRAMReds) (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  prefixStage1 (cliPrims ℓ P) w (b.q_total + qStart + qDR) (cliCRun S ℓ qep b qStart qs)
    ((R.model P qep b qStart qDR qInst).prefixRed k) (cliBARun S ℓ w R P b qStart qs A)

/-- Exposed Stage 2 of the `k`-th prefix adversary of `CliRAMConclusion`. -/
@[expose] noncomputable def cliStage2Run (S : SignalPqxdh.Setup) (ℓ w : ℕ)
    (R : CliRAMReds) (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (mid : RAMTransducerMid (BhG S ℓ) Bool
      ((R.model P qep b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).r) (flip : Bool) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  prefixStage2 (cliPrims ℓ P) w (b.q_total + qStart + qDR) (cliCRun S ℓ qep b qStart qs)
    ((R.model P qep b qStart qDR qInst).prefixRed k) mid flip

/-- Exposed per-session word-RAM prefix term of `CliRAMConclusion` at session `k` and `flip`. -/
@[expose] noncomputable def cliPrefixTermRun (S : SignalPqxdh.Setup) (ℓ w : ℕ)
    (R : CliRAMReds) (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) (flip : Bool) :
    ℝ≥0∞ :=
  sessionAdvantageBoundG realPEParams.C x25519Dh x25519EncPt qep (qs k) x25519Delta
    (stageOneAsProbComp (cliStage1Run S ℓ w R P qep b qStart qs A k))
    (fun o => o.1.2.2)
    (fun o => (R.session realPEParams.C realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt
      x25519EncT x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ)
        (cliSessPrims ℓ) w (qs k) qep)
    (fun o => cliStage2Run S ℓ w R P qep b qStart qs k o.2 flip)

/-- Exposed per-adversary body of `PqxdhKeyIndRAMδ` at transducers `RK`. -/
@[expose] def KeyIndRAMBodyW (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (w n : ℕ)
    (RK : KeyIndRAMReds) : Prop :=
  ∀ (A : SignalPqxdh.BoundedAdv (SignalPqxdh.KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
    let sig := SignalPqxdh.Security.RAM.sigAdvOf w RK.sig (SignalPqxdh.Security.RAM.keyIndGame S)
      A.1.run b.q_total (2 * min S.N_spk_tot S.N_recv) (SignalPqxdh.gdhQueryBudget S b)
      (SignalPqxdh.gdhPrimQueryBudget S b)
    let shcr := SignalPqxdh.Security.RAM.shcrAdvOf w RK.shcr
      (SignalPqxdh.Security.RAM.keyIndGame S) A.1.run b.q_total (SignalPqxdh.primQueryBudget S b)
    let gdh := SignalPqxdh.Security.RAM.gdhAdvOf w RK.gdh (SignalPqxdh.Security.RAM.keyIndGame S)
      A.1.run b.q_total (SignalPqxdh.gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
      (SignalPqxdh.gdhPrimQueryBudget S b)
    sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧
    ∀ (P : SignalPqxdh.Primitives), SignalPqxdh.CryptoWellFormedPrimitivesδ P →
    ∀ (δ : ℝ≥0∞), SignalPqxdh.KemDeltaCorrect P δ →
      SignalPqxdh.KeyInd1KeyRoAdvantage S P A.1 ≤
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
          (SignalPqxdh.GapSigEufCma P P.isValidDhTriple sig)
          (SignalPqxdh.KemShCr P shcr)
          (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 gdh)

/-- Exposed per-run word-RAM ↔ DSL link facts (`QueryBounded`, `KeyInd1KeyRealAdvantage` transfer,
raw `gameRTrackHalted` prefix-term comparison, and Stage-2 `MakesAtMostQueries`). -/
@[expose] def CliRAMLinkAtW (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let P := modelPrims X realPEParams
  let qTot := b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j
  let Re := cliDslRe S ℓ X qep b qStart qs
  let B_A := cliDslBA S ℓ A
  SignalPqxdh.QueryBounded (cliAdvKRun S ℓ w n R P qep b qStart qs A)
      (keyIndReductionBudget S qStart b) ∧
  SignalPqxdh.KeyInd1KeyRealAdvantage S P (cliDslAdvK S ℓ X qep b qStart qs A) ≤
      SignalPqxdh.KeyInd1KeyRealAdvantage S P (cliAdvKRun S ℓ w n R P qep b qStart qs A) ∧
  (∀ k < qStart, ∀ flip : Bool,
    𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
      fun o =>
        Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
          realPEParams.C.F realPEParams.Q.K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr realPEParams.C
              (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.1 o.1.2.1)
            ℓ o.1.2.2)
          3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
          ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias ≤
      cliPrefixTermRun S ℓ w R P qep b qStart qs A k flip) ∧
  ∀ k < qStart,
    ∀ o ∈ support (stageOneAsProbComp (cliStage1Run S ℓ w R P qep b qStart qs A k)),
    ∀ flip, MakesAtMostQueries (cliStage2Run S ℓ w R P qep b qStart qs k o.2 flip) (qs k)

/-- **Raw tracker-halted ELF Clause-1 bound (`cliDslRawClause1_elf`):** keeps each `k < qStart`
hybrid session term in raw `gameRTrackHalted` form prior to `haltedSessionBound_v1Clamped`. -/
theorem cliDslRawClause1_elf (S : SignalPqxdh.Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let B_A := cliDslBA S ℓ A
    SignalPqxdh.QueryBounded (cliDslAdvK S ℓ X qep b qStart qs A)
        (keyIndReductionBudget S qStart b) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S (modelPrims X realPEParams)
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
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) := by
  intro qTot Re B_A
  obtain ⟨_hL_cost, hL_qb, hCoupl⟩ := cliHaltedAdapterCoupling_tblAtomic (Pt := X25519Pt) S ℓ
  obtain ⟨_hReds_cost, hComp⟩ := haltedCompositionRedsBound_redsHalted (Pt := X25519Pt) S ℓ
  let run := cliRun elf
  let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf
  let run₀ := patchRun exc run X Wp
  have hCli₀ : CliSpecPqxdh run₀ X Wp := cliSpecPq_patchRun hSpec
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x := aes256Dec_aes256Enc
  have hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs :=
    hL_qb x25519DecT x25519EncT A b qStart qs hA
  obtain ⟨δ_extra, hδ_le, hPtwise⟩ := hCoupl run₀ X Wp hCli₀ hK_tot hP δ_kem hKemBin
    x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ x25519Dh_commutes
    x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero hD
    b qStart qs hq32 A hA
  obtain ⟨hQ_ki, _hQ_sm, hTel⟩ := hComp X Wp hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT
    qep hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs B_A hB_qb
  refine ⟨hQ_ki, ?_⟩
  have hTrans :=
    cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
      x25519DecT x25519EncT A _ δ_extra
      (bad := CliPqxdhExcusedAbort exc run Wp)
      (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
      hPtwise
  have hTrackEq :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$>
              Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.gameRSessionTracked
                (kemFailCoreTracker Wp.C.F Wp.Q.K)
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                    o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) =
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
    refine Finset.sum_congr rfl fun k _ => iSup_congr fun flip => ?_
    simp only [gameRSessionTracked_kemFailCoreTracker_eq]
  have hBiasH := add_le_add (hTel.trans (le_of_eq (congrArg (_ + ·) hTrackEq))) hδ_le
  exact hTrans.trans (add_le_add (add_le_add hBiasH le_rfl) le_rfl)

/-- Per-run ELF-direct `CliRAMConclusion` from `CliRAMLinkAtW` and `KeyIndRAMBodyW`. -/
theorem cliRAMConclusion_elf_of_linkAtW (S : SignalPqxdh.Setup)
    (ℓ w n : ℕ) (R : CliRAMReds) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hLink : CliRAMLinkAtW S ℓ w n R X qep b qStart qs A)
    (hKI : KeyIndRAMBodyW S (keyIndReductionBudget S qStart b) w n
      (R.keyInd (keyIndReductionBudget S qStart b))) :
    CliRAMConclusion S ℓ w n R (cliRun elf) X (modelPrims X realPEParams)
      (some (CliReachesSampleNttStuck elf)) δ_kem qep b qStart qs A := by
  obtain ⟨hQB_ram, hKiLe, hPref, hQs⟩ := hLink
  obtain ⟨_hQB_dsl, hClause1⟩ :=
    cliDslRawClause1_elf S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
  let P := modelPrims X realPEParams
  have hFit : AllGameQueriesFit n (cliAdvKRun S ℓ w n R P qep b qStart qs A).run :=
    allGameQueriesFit_kindAdv n _ _ _ _ _ _
  obtain ⟨hSig, hShcr, hGdh, hBound⟩ := hKI ⟨_, hQB_ram⟩ hFit
  have hC1 :
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P
              (cliAdvKRun S ℓ w n R P qep b qStart qs A) +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              cliPrefixTermRun S ℓ w R P qep b qStart qs A k flip) +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) := by
    refine hClause1.trans (withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _ ?_)
    refine add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl
    · gcongr
    · gcongr with k hk flip
      exact hPref k (Finset.mem_range.mp hk) flip
  refine ⟨hQB_ram, hFit, hSig, hShcr, hGdh, hQs, hC1, fun ε_ro hRo => hC1.trans ?_⟩
  refine withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _ ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  gcongr
  exact le_trans hRo (add_le_add (hBound P hP δ_kem hKemBin) le_rfl)


/-! ## 4. `PqxdhKeyIndRAMδ` → `R.keyInd` -/

section KeyIndChoice

private def dummyTransducer : OracleRAMTransducer :=
  ⟨0, [], [], [], 0, 0, 0, []⟩

private def dummyTransducer2 : TwoStageRAMTransducer :=
  ⟨0, [], [], [], [], [], [], 0, 0, 0, 0, 0, 0, [], []⟩

/-- Selects `KeyIndRAMReds` for each budget `b` from the L1 headline `PqxdhKeyIndRAMδ S` (using
dummy transducers outside the addressable `RAMWidthOK` domain, where neither `CliRAMRedsOK` nor
`CliRAMWidthOK` inspects `R.keyInd b`). -/
noncomputable def keyIndRedsOfPqxdh (S : SignalPqxdh.Setup) (w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SignalPqxdh.SetupFits32 S)
    (hL1 : SignalPqxdh.Security.RAM.PqxdhKeyIndRAMδ S)
    (b : SignalPqxdh.QueryBudget) : KeyIndRAMReds :=
  open Classical in
  if hW : RAMWidthOK w (2 * SignalPqxdh.Security.RAM.pqxdhRAMTime S b n) n then
    let ex := hL1 b w n hw hn₁ hn₂ hfits hW
    let Rsig := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let Rgdh := Classical.choose ex2
    let ex3 := Classical.choose_spec ex2
    let Rshcr := Classical.choose ex3
    ⟨Rsig, Rgdh, Rshcr⟩
  else
    ⟨dummyTransducer, dummyTransducer, dummyTransducer2⟩

theorem keyIndRedsOfPqxdh_ok_and_body (S : SignalPqxdh.Setup) (w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SignalPqxdh.SetupFits32 S)
    (hL1 : SignalPqxdh.Security.RAM.PqxdhKeyIndRAMδ S)
    (b : SignalPqxdh.QueryBudget)
    (hW : RAMWidthOK w (2 * SignalPqxdh.Security.RAM.pqxdhRAMTime S b n) n) :
    KeyIndRAMRedsOK S b w n (keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1 b) ∧
      KeyIndRAMBodyW S b w n (keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1 b) := by
  unfold keyIndRedsOfPqxdh
  simp only [hW, ↓reduceDIte]
  let ex := hL1 b w n hw hn₁ hn₂ hfits hW
  let ex2 := Classical.choose_spec ex
  let ex3 := Classical.choose_spec ex2
  obtain ⟨hSigOK, hGdhOK, hShcrOK, hBody⟩ := Classical.choose_spec ex3
  exact ⟨⟨hSigOK, hGdhOK, hShcrOK⟩, hBody⟩

end KeyIndChoice

/-! ## 5. Named component links & `CliRAMLinkW` assembly -/

/-- Oracle answer `a` to query `q` fits within per-query answer-bit allowance `ansBudget q`. -/
@[expose, reducible] def ShortAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + ansBudget q


/-- Per-query honest answer-bit budget on `BhG S ℓ` (matching `Cli/AbstractBridge.bhTargetAnsBudget`
and `AdapterFitAndBudget.bhTargetAnsBudget` 1:1):
* `KeyInd` and `startDR` queries (`.inl (.inl _)` / `.inl (.inr _)`): `2 ^ 17` bits;
* Indexed `SM` queries (`.inr _`): `18 * ℓ + 2 ^ 28` bits. -/
@[expose] def bhTargetAnsBudget (S : SignalPqxdh.Setup) (ℓ : ℕ) : (BhG S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 2 ^ 17
  | .inr _ => 18 * ℓ + 2 ^ 28


/-- Generic answer-restricted oracle specification retaining answers satisfying `P q a`. -/
@[expose] def specAnsPred {ι : Type} (spec : OracleSpec ι)
    (P : (q : spec.Domain) → spec.Range q → Prop) : OracleSpec ι :=
  fun q => { a : spec.Range q // P q a }

/-- Canonical restriction `QueryImpl` from `unifSpec + spec` into `unifSpec + specAnsPred spec P`. -/
@[expose] def restrictAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsPred spec P))
  | .inl u => (query (spec := unifSpec + specAnsPred spec P) (.inl u) :
      OracleComp (unifSpec + specAnsPred spec P) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specAnsPred spec P) (.inr q) :
      OracleComp (unifSpec + specAnsPred spec P) { a : spec.Range q // P q a })

/-- Computation agreement along all oracle answers satisfying `P`. -/
@[expose] def eqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsPred (spec := spec) P) oa₁ =
    simulateQ (restrictAnsPred (spec := spec) P) oa₂

/-- `w`-bit word bounds on all `.nat` leaves of a `BhG S ℓ` answer (`Fits w` on `startDR` session
indices, `t < 2 ^ 32 ∧ i < 2 ^ 33` on `RecvResult.accepted`, and `epoch < 2 ^ 32` /
`chainEpochs.length < 2 ^ 32` / `e < 2 ^ 32` on `GhostState` corruptions). -/
@[expose] def BhAnsWordWF (w : ℕ) (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop
  | .inl (.inl _), _ => True
  | .inl (.inr _), r => ∀ (idx : ℕ), r = some idx → Fits w idx
  | .inr ⟨_, .inl (.inl (.inl _))⟩, _ => True
  | .inr ⟨_, .inl (.inl (.inr _))⟩, r =>
      ∀ (res : CryptoGames.SM.RecvResult (CryptoGames.CBC.Plain ℓ)), r = some res →
        match res with
        | CryptoGames.SM.RecvResult.rejected => True
        | CryptoGames.SM.RecvResult.accepted t i _ => t < 2 ^ 32 ∧ i < 2 ^ 33
  | .inr ⟨_, .inl (.inr _)⟩, r =>
      ∀ (res : CryptoGames.SM.RecvResult (CryptoGames.CBC.Plain ℓ)), r = some res →
        match res with
        | CryptoGames.SM.RecvResult.rejected => True
        | CryptoGames.SM.RecvResult.accepted t i _ => t < 2 ^ 32 ∧ i < 2 ^ 33
  | .inr ⟨_, .inr _⟩, r =>
      ∀ (g : GhostState Bytes), r = some g →
        g.epoch < 2 ^ 32 ∧ g.chainEpochs.length < 2 ^ 32 ∧ ∀ e ∈ g.chainEpochs, e < 2 ^ 32

/-- `w`-aware well-formedness predicate on `BhG S ℓ` answers combining `ShortAnsAt`
(`bhTargetAnsBudget S ℓ`) with `BhAnsWordWF w S ℓ` (matching reachable honest `redsHalted` /
`oracleImplRTrackHalted` answers at `w ≥ 64`). -/
@[expose] def BhAnsWF (w : ℕ) (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop :=
  fun q a => ShortAnsAt (BhG S ℓ) (bhTargetAnsBudget S ℓ) q a ∧ BhAnsWordWF w S ℓ q a

/-- **Component 1 (CLI adapter word-RAM link, `w = 64` compatible, SC6):** `L` satisfies
`CliAdapterRAMOK` under its addressability condition, preserves per-instance query bounds and
`(n + 16)`-bit query lengths, and agrees with `cliToModelAdapterProgTblAtomic` along all
`BhAnsWF w S ℓ`-bounded `BhG S ℓ` answers (`eqOnAnsPred`) on every per-instance bounded CLI
adversary whose game queries fit in `n` bits.

*Satisfiability at `w = 64` (`RAMWordWindow w`, `RAMMacros.none`):*
`cliToModelAdapterProgTblAtomic` (`cliDslBA`) contains zero `.sample` instructions (forwarding `A`'s
uniform coins verbatim via `bhAdapter_fwdU`), so there is no wide-coin `.rand` splitting discrepancy
at `w = 64`. Implement `L b qStart qDR` as an `OracleRAMTransducer` guarding input lengths at `n`
(`guardInputLen n`), storing `bundles` mirror-table keys (`32`-byte `spk` + `1568`-byte `pqspk`) as
byte slices / `w`-bit words in linear memory (avoiding wide `.nat` key packing at `w = 64`), and
deserializing `A`'s SM session index `i : ℕ` with saturating `min i (2 ^ 63)` (valid mirror-table
indices satisfy `< qStart < 2 ^ 63` under `RAMWidthOK`). Every `BhAnsWF w S ℓ` answer satisfies both
`ShortAnsAt` (`faultLenGuardBlk`) and `w`-bit word bounds on all `.nat` and `.list` leaves (`Fits w
idx`, `t < 2 ^ 32`, `i < 2 ^ 33`, `epoch < 2 ^ 32`), while off-budget `BhG S ℓ` answers fault/halt
with `0` further queries (`ChalDom`), preserving `TargetAdvPerInstanceBounded` and
`AllGameQueriesFit (n + 16)`. -/
structure CliAdapterLink (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (L : SignalPqxdh.QueryBudget → ℕ → ℕ → OracleRAMTransducer) : Prop where
  ok : ∀ (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ),
    RAMWidthOK w (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n))
      n →
    CliAdapterRAMOK S ℓ w n b qStart qDR (L b qStart qDR)
  sim : RAMWordWindow w → cliWireMin ≤ n → ℓ < 10 ^ 6 → SignalPqxdh.SetupFits32 S →
    ∀ (P : SignalPqxdh.Primitives), SignalPqxdh.WellFormedPrimitivesδ P →
    ∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      RAMWidthOK w
        (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n)) n →
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllGameQueriesFit n (cliGameAdversaryReassoc A) →
        let B_A := adapterRun S ℓ (cliPrims ℓ P) w (b.q_total + qStart + qDR)
          (bhAdapterCostBudget S b qStart qDR ℓ) (L b qStart qDR)
          (fun _ => cliGameAdversaryReassoc A)
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
          AllGameQueriesFit (n + 16) B_A ∧
          eqOnAnsPred (BhAnsWF w S ℓ) B_A (cliDslBA S ℓ A)

/-- **Component 3 (`WF`-indexed Session word-RAM link at CLI primitives, `w = 64` compatible,
SC2/SC3/SC4):** `D` satisfies `SessionRAMRedsOK` under its addressability condition, and its
adversary maps at `cliSessPrims ℓ` satisfy `SessCongrW (WF qep q)` and `SessAgreeW (WF qep q)` with
`v1SessionRedsHaltedClamped` on classes `Kc qep q` containing every `q`-query `(n + 16)`-bit
`SessAdv ℓ` (matching `SessionRAMLinkW` specialized to `realPEParams.C`, avoiding the `w = 64`
counterexample on unrestricted `SessAgree`).

*Satisfiability at `w = 64`:* Instantiate `(WF, D, Kc)` from SC4's `SessionRAMLinkW` (`compileSessionFamily`
with `WF qep q` bounding intermediate `.nat` leaves and list lengths by `< 2 ^ w` and setting
`(WF qep q).wire := wireGameFit (lWire realPEParams.C protoSignalCodec ℓ)`). At `Kc qep q :=
qbClasses X25519Pt ℓ (n + 16) q`, `qbClasses_sessPres`, `qbClasses_refuse`, and `qbClasses_adv`
discharge `pres`, `refuse`, and `adv` unconditionally (`cliSessionLink_of_qbClasses`). -/
structure CliSessionLink (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (WF : ℕ → ℕ → WFits X25519Pt ℓ)
    (D : SessionRAMFamily X25519Pt) (Kc : ℕ → ℕ → Classes X25519Pt ℓ) : Prop where
  ok : ∀ (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) X25519Pt) (encPt : X25519Pt → Bytes)
    (encT : X25519Pt → PublicKey) (decT : PublicKey → Option X25519Pt) (lam : X25519Pt) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionRAMRedsOK X25519Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  wire : ℓ < 10 ^ 6 → ∀ (qep q : ℕ) t y,
    wireGameFit (lWire realPEParams.C protoSignalCodec ℓ) t y → (WF qep q).wire t y
  congr : ℓ < 10 ^ 6 → ∀ (idA idB : IdentityKey) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessCongrW (WF qep q) (Kc qep q) qep q
        ((D realPEParams.C realPEParams.Q.K idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0
          qep q).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w q qep)
  agree : ℓ < 10 ^ 6 → ∀ (idA idB : IdentityKey) (qep q : ℕ),
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessAgreeW (WF qep q) (Kc qep q) qep q
        ((D realPEParams.C realPEParams.Q.K idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0
          qep q).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w q qep)
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
          idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep q))
  pres : ∀ (idA idB : IdentityKey) (qep q : ℕ),
    SessPres (Kc qep q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
        idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep q))
  refuse : ∀ (qep q : ℕ) Y, (Kc qep q).sess Y →
    (Kc qep q).sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 Y)
  adv : ∀ (qep q : ℕ) (Y : SessAdv ℓ),
    MakesAtMostQueries Y q → AllGameQueriesFit (n + 16) Y → (Kc qep q).sess Y

/-- **Component 4 (Halted composition word-RAM link, `w = 64` compatible, SC5/SC6):** `M P qep`
satisfies `ModelRAMRedsOK` under its addressability condition, and on any `B_A` satisfying
`TargetAdvPerInstanceBounded B_A b qStart qs`, `AllGameQueriesFit (n + 16) B_A`, and
`eqOnAnsPred (BhAnsWF w S ℓ) B_A (cliDslBA S ℓ A)`:
1. `kindAdv` at `kindWireN S ℓ X25519Pt n` satisfies `QueryBounded … (keyIndReductionBudget S qStart b)`
   and has the same `KeyInd1KeyRealAdvantage S P` as `cliDslAdvK`;
2. For each `k < qStart`, `(prefixStage1, prefixStage2)` has the same `gameRTrackHalted` `boolBias`
   as `cliDslRe.prefixRed k`, and `prefixStage2` satisfies `MakesAtMostQueries … (qs k)` and
   `AllGameQueriesFit (n + 16)` on the Stage-1 support.

*Satisfiability at `w = 64` (`RAMWordWindow w`, `RAMMacros.none`):*
Compile `redsHalted` (lifted to `atomicE2EOps`) via `reSampR` / `reSampR2` (`ReSampModelLink` +
`HaltedModelBound.stageOne_gameRTrackHalted_reSampR2_evalDist_eq`, which split `BitVec 256`/`512`
and `DRKey` coin draws into `w`-bit `.rand` steps while preserving `=ᵈ` in `KeyInd1KeyRealAdvantage`
and `gameRTrackHalted`), guarded with `faultLenGuardBlk` (`PhaseOKGFaults`), a saturating
`min i (2 ^ 63)` `.nat` session-index deserializer, and `guardInputLen (n + 16)`. Under
`SetupFits32 S`, `cliWireMin ≤ n`, `ℓ < 10 ^ 6`, `hq32`, `RAMWidthOK` (`qStart ≤ qTot < 2 ^ w`), and
`WellFormedPrimitivesδ P`, every honest `KeyInd` and `oracleImplRTrackHalted` answer (`keyIndImpl1KeyReal_step_short`
and `oracleImplRTrackHalted_step_short`) and every `BhG S ℓ` response synthesized or forwarded by
`redsHalted` satisfies `BhAnsWF w S ℓ`, so `B_A` agrees identically with `cliDslBA S ℓ A` inside
both experiments, while `kindWireN S ℓ X25519Pt n` agrees with `kindWire` on `< 214`-bit synthetic
queries (`cliWireMin ≤ n`). On off-budget target answers, `faultLenGuardBlk` halts with `0` further
queries, giving `QueryBounded`, `MakesAtMostQueries … (qs k)`, and `AllGameQueriesFit (n + 16)`. -/
structure CliModelLink (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (M : SignalPqxdh.Primitives → ℕ → ModelRAMFamily) : Prop where
  ok : ∀ (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ),
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
    ModelRAMRedsOK S ℓ X25519Pt qep w n b qStart qs
      (M P qep b qStart (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs))
  sim : RAMWordWindow w → cliWireMin ≤ n → SignalPqxdh.SetupFits32 S →
    ∀ (X : UnreachedPqxdhPrimitives) (qep : ℕ),
      ℓ < 10 ^ 6 →
      let P := modelPrims X realPEParams
      SignalPqxdh.WellFormedPrimitivesδ P →
      ∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
        ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
          CliGameAdversaryPerInstanceBounded A b qStart qs →
          AllGameQueriesFit n (cliGameAdversaryReassoc A) →
          ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
            TargetAdvPerInstanceBounded B_A b qStart qs →
            AllGameQueriesFit (n + 16) B_A →
            eqOnAnsPred (BhAnsWF w S ℓ) B_A (cliDslBA S ℓ A) →
            let qDR := ∑ k ∈ Finset.range qStart, qs k
            let qInst := Finset.sup (Finset.range qStart) qs
            let qTot := b.q_total + qStart + qDR
            let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
            let MP := cliPrims ℓ P
            let Re := M P qep b qStart qDR qInst
            SignalPqxdh.QueryBounded
                (kindAdv MP w qTot c (kindWireN S ℓ X25519Pt n) Re.kindRed B_A)
                (keyIndReductionBudget S qStart b) ∧
              SignalPqxdh.KeyInd1KeyRealAdvantage S P
                  (kindAdv MP w qTot c (kindWireN S ℓ X25519Pt n) Re.kindRed B_A) =
                SignalPqxdh.KeyInd1KeyRealAdvantage S P
                  (cliDslAdvK S ℓ X qep b qStart qs A) ∧
              ∀ k < qStart,
                (∀ flip : Bool,
                  𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A) >>=
                    fun o =>
                      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                        realPEParams.C.F realPEParams.Q.K
                        (sessionSchemeFixedSpk
                          (paramsIdsWithSpqr realPEParams.C
                            (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                            o.1.1 o.1.2.1)
                          ℓ o.1.2.2)
                        3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                        (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip)].boolBias =
                  𝒟[stageOneAsProbComp
                      (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval1
                        (fun _ => cliDslBA S ℓ A) () qTot false) >>=
                    fun o =>
                      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                        realPEParams.C.F realPEParams.Q.K
                        (sessionSchemeFixedSpk
                          (paramsIdsWithSpqr realPEParams.C
                            (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                            o.1.1 o.1.2.1)
                          ℓ o.1.2.2)
                        3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                        (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval2 o.2 flip
                          qTot false)].boolBias) ∧
                ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A)),
                  ∀ flip,
                    MakesAtMostQueries (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip) (qs k) ∧
                      AllGameQueriesFit (n + 16)
                        (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip)

/-- Width-guarded word-RAM ↔ DSL link at `R`: `KeyIndRAMBodyW S b w n (R.keyInd b)` is guarded by
`RAMWidthOK w (2 * pqxdhRAMTime S b n) n` (which `CliRAMWidthOK` provides at
`b_ki = keyIndReductionBudget S qStart b`, matching `PqxdhKeyIndRAMδ` and avoiding an
unsatisfiable unguarded quantification over arbitrarily large `b` at fixed word width `w`). -/
@[expose] def CliRAMLinkW (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds) : Prop :=
  (∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8) (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
        (kemKeyGen seed).2.length = 3168)
      (_hKemColl : ∀ targetPk,
        𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
             pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs)
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
      CliRAMLinkAtW S ℓ w n R (realUnreachedPrims kemKeyGen) qep b qStart qs A) ∧
  ∀ b : SignalPqxdh.QueryBudget,
    RAMWidthOK w (2 * SignalPqxdh.Security.RAM.pqxdhRAMTime S b n) n →
      KeyIndRAMBodyW S b w n (R.keyInd b)

/-- `w = 64`-compatible per-adversary assembly of `CliRAMLinkAtW` from game-level distributional
equalities (`KeyInd1KeyRealAdvantage` and `gameRTrackHalted` `boolBias`) plus `WF`-indexed Session
map congruence (`sessionAdvantageBoundG_congrW`). -/
theorem cliRAMLinkAtW_of_advEq (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hQB : SignalPqxdh.QueryBounded
      (cliAdvKRun S ℓ w n R (modelPrims X realPEParams) qep b qStart qs A)
      (keyIndReductionBudget S qStart b))
    (hKiEq : SignalPqxdh.KeyInd1KeyRealAdvantage S (modelPrims X realPEParams)
        (cliAdvKRun S ℓ w n R (modelPrims X realPEParams) qep b qStart qs A) =
      SignalPqxdh.KeyInd1KeyRealAdvantage S (modelPrims X realPEParams)
        (cliDslAdvK S ℓ X qep b qStart qs A))
    (hPref : ∀ k < qStart,
      (∀ flip : Bool,
        𝒟[stageOneAsProbComp
            (cliStage1Run S ℓ w R (modelPrims X realPEParams) qep b qStart qs A k) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              (cliStage2Run S ℓ w R (modelPrims X realPEParams) qep b qStart qs k o.2 flip)].boolBias =
        𝒟[stageOneAsProbComp
            (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval1 (fun _ => cliDslBA S ℓ A) ()
              (b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j) false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParams.C.F realPEParams.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParams.C
                  (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K) o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval2 o.2 flip
                (b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j) false)].boolBias) ∧
      ∀ o ∈ support (stageOneAsProbComp
          (cliStage1Run S ℓ w R (modelPrims X realPEParams) qep b qStart qs A k)),
        ∀ flip,
          MakesAtMostQueries
              (cliStage2Run S ℓ w R (modelPrims X realPEParams) qep b qStart qs k o.2 flip)
              (qs k) ∧
            AllGameQueriesFit (n + 16)
              (cliStage2Run S ℓ w R (modelPrims X realPEParams) qep b qStart qs k o.2 flip))
    (WF : ℕ → ℕ → WFits X25519Pt ℓ)
    (Kc : ℕ → ℕ → Classes X25519Pt ℓ)
    (hWire : ∀ k < qStart, ∀ t y,
      wireGameFit (lWire realPEParams.C protoSignalCodec ℓ) t y → (WF qep (qs k)).wire t y)
    (hCg : ∀ k < qStart, ∀ idA idB, SessCongrW (WF qep (qs k)) (Kc qep (qs k)) qep (qs k)
      ((R.session realPEParams.C realPEParams.Q.K idA idB x25519Dh x25519EncPt x25519EncT
        x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w (qs k) qep))
    (hAg : ∀ k < qStart, ∀ idA idB, SessAgreeW (WF qep (qs k)) (Kc qep (qs k)) qep (qs k)
      ((R.session realPEParams.C realPEParams.Q.K idA idB x25519Dh x25519EncPt x25519EncT
        x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w (qs k) qep)
      (dslMaps (qs k) (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
        idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k))))
    (hPres : ∀ k < qStart, ∀ idA idB, SessPres (Kc qep (qs k)) qep (qs k)
      (dslMaps (qs k) (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
        idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k))))
    (hRef : ∀ k < qStart, ∀ Y, (Kc qep (qs k)).sess Y →
      (Kc qep (qs k)).sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 Y))
    (hAdv : ∀ k < qStart, ∀ Y : SessAdv ℓ,
      MakesAtMostQueries Y (qs k) → AllGameQueriesFit (n + 16) Y → (Kc qep (qs k)).sess Y) :
    CliRAMLinkAtW S ℓ w n R X qep b qStart qs A := by
  refine ⟨hQB, le_of_eq hKiEq.symm, ?_, fun k hk o ho flip => ((hPref k hk).2 o ho flip).1⟩
  intro k hk flip
  let P := modelPrims X realPEParams
  let oa_ram := stageOneAsProbComp (cliStage1Run S ℓ w R P qep b qStart qs A k)
  rw [← (hPref k hk).1 flip]
  have hK_tot :=
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl).1
  have hSessLe := boolBias_gameRTrackHalted_session_le (Pt := X25519Pt) ℓ
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
    hK_tot aes256Dec_aes256Enc hℓ x25519Dh_commutes x25519RealizesDh_realCrypto
    x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero x25519Dh_kerUniform
    qep (qs k) (hq32 k hk) x25519Delta x25519Dh_base_fiber_prob_le
    oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2)
    (fun o => cliStage2Run S ℓ w R P qep b qStart qs k o.2 flip)
    (fun o ho => ((hPref k hk).2 o ho flip).1)
  rw [sessionAdvantageBound_eq_G] at hSessLe
  refine hSessLe.trans (le_of_eq ?_)
  unfold cliPrefixTermRun
  exact (sessionAdvantageBoundG_congrW realPEParams.C x25519Dh x25519EncPt
    (hWire k hk) x25519Delta oa_ram (fun o => o.1.2.2)
    (fun o => (R.session realPEParams.C realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt
      x25519EncT x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ)
      (cliSessPrims ℓ) w (qs k) qep)
    (fun o => dslMaps (qs k) (v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C
      realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep (qs k)))
    (fun o => cliStage2Run S ℓ w R P qep b qStart qs k o.2 flip)
    (fun o _ => hCg k hk o.1.1 o.1.2.1)
    (fun o _ => hAg k hk o.1.1 o.1.2.1)
    (fun o _ => hPres k hk o.1.1 o.1.2.1)
    (hRef k hk)
    (fun o ho => hAdv k hk _ ((hPref k hk).2 o ho flip).1 ((hPref k hk).2 o ho flip).2)).symm

/-- **Full `CliRAMReds` assembly** from the 4 `w = 64`-compatible component obligations:
`CliAdapterLink`, `PqxdhKeyIndRAMδ` (L1), `CliSessionLink` (L2), and `CliModelLink` (halted L3). -/
theorem cliRAMReds_of_components (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SignalPqxdh.SetupFits32 S)
    (hL1 : SignalPqxdh.Security.RAM.PqxdhKeyIndRAMδ S)
    {L : SignalPqxdh.QueryBudget → ℕ → ℕ → OracleRAMTransducer}
    (hAdap : CliAdapterLink S ℓ w n L)
    {WF : ℕ → ℕ → WFits X25519Pt ℓ}
    {D : SessionRAMFamily X25519Pt} {Kc : ℕ → ℕ → Classes X25519Pt ℓ}
    (hSess : CliSessionLink S ℓ w n WF D Kc)
    {M : SignalPqxdh.Primitives → ℕ → ModelRAMFamily}
    (hMod : CliModelLink S ℓ w n M) :
    ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R := by
  let R : CliRAMReds :=
    { adapter := L
      keyInd := keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1
      session := D
      model := M }
  refine ⟨R, ?_, ?_⟩
  · refine ⟨hAdap.ok,
      fun b hW => (keyIndRedsOfPqxdh_ok_and_body S w n hw hn₁ hn₂ hfits hL1 b hW).1,
      fun C K idA idB Dh encPt encT decT lam qep q hW =>
        ⟨hSess.ok C K idA idB Dh encPt encT decT lam qep q hW,
          sessionMapsCaps_of_toMaps _ _ _ _ _⟩,
      hMod.ok⟩
  · refine ⟨?_, fun b hW => (keyIndRedsOfPqxdh_ok_and_body S w n hw hn₁ hn₂ hfits hL1 b hW).2⟩
    intro kemKeyGen qep hℓ hKemValid hKemColl b qStart qs hq32 hW A hA hfit
    have hPwf := (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid
      hKemColl).toWellFormedPrimitivesδ
    obtain ⟨hAdapTgt, hAdapFit, hAdapEq⟩ :=
      hAdap.sim hw hn₁ hℓ hfits (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) hPwf
        b qStart qs hq32 hW.1 A hA hfit
    obtain ⟨hQB, hKind, hPref⟩ :=
      hMod.sim hw hn₁ hfits (realUnreachedPrims kemKeyGen) qep hℓ hPwf b qStart qs hq32 hW.2.1
        A hA hfit
        (cliBARun S ℓ w R (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) b qStart qs A)
        hAdapTgt hAdapFit hAdapEq
    exact cliRAMLinkAtW_of_advEq S ℓ w n R (realUnreachedPrims kemKeyGen) qep hℓ b qStart qs hq32
      A hQB hKind hPref WF Kc
      (fun k _ => hSess.wire hℓ qep (qs k))
      (fun k hk idA idB => hSess.congr hℓ idA idB qep (qs k) (hW.2.2.1 k hk))
      (fun k hk idA idB => hSess.agree hℓ idA idB qep (qs k) (hW.2.2.1 k hk))
      (fun k _ idA idB => hSess.pres idA idB qep (qs k))
      (fun k _ Y hY => hSess.refuse qep (qs k) Y hY)
      (fun k _ Y hq hf => hSess.adv qep (qs k) Y hq hf)

/-! ## 6. ELF-direct & binary headlines + Kyber-1024 `AnyKemRAM → RAM` specialization -/

/-- **ELF-direct KEM-generic word-RAM CLI security** from the width-guarded link `CliRAMLinkW`. -/
theorem cliPqxdhElfSecureAnyKemRAM_of_linkW (S : SignalPqxdh.Setup)
    (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hR : ∀ (w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
      SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CryptoVerification.LibsignalCli.CliPqxdhElfSecureAnyKemRAM S ℓ elf := by
  intro w n hw hn₁ hn₂ hfits
  obtain ⟨R, hOK, hLink, hKI⟩ := hR w n hw hn₁ hn₂ hfits
  refine ⟨R, hOK, ?_⟩
  intro kemKeyGen X P hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 hW A hA hfit
  exact cliRAMConclusion_elf_of_linkAtW S ℓ w n R elf X (hSpec X)
    (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
    (hLink kemKeyGen qep hℓ hKemValid hKemColl b qStart qs hq32 hW A hA hfit)
    (hKI _ hW.2.2.2)

/-- **Word-RAM binary KEM-generic headline** from the width-guarded link `CliRAMLinkW`. -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, fun S ℓ => ?_⟩
  exact cliPqxdhElfSecureAnyKemRAM_of_linkW S ℓ elf
    (fun X => (hElfBin X).1)
    (fun w n hw hn₁ hn₂ hfits => hR S ℓ w n hw hn₁ hn₂ hfits)

/-- **Word-RAM binary KEM-generic headline** directly from the 4 component links (`PqxdhKeyIndRAMδ`
or `KeyIndRAMHyps`, `CliAdapterLink`, `CliSessionLink`, `CliModelLink`). -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_components {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hL1 : ∀ S : SignalPqxdh.Setup, SignalPqxdh.Security.RAM.PqxdhKeyIndRAMδ S)
    (hComp : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      (∃ L, CliAdapterLink S ℓ w n L) ∧
      (∃ WF D Kc, CliSessionLink S ℓ w n WF D Kc) ∧
      (∃ M, CliModelLink S ℓ w n M)) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes := by
  refine cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW hL4 ?_
  intro S ℓ w n hw hn₁ hn₂ hfits
  obtain ⟨⟨L, hAdap⟩, ⟨WF, D, Kc, hSess⟩, ⟨M, hMod⟩⟩ := hComp S ℓ w n hw hn₁ hn₂ hfits
  exact cliRAMReds_of_components S ℓ w n hw hn₁ hn₂ hfits (hL1 S) hAdap hSess hMod

section Kyber1024

attribute [local irreducible] kyber1024KemKeyGen

/-- **Kyber-1024 specialization (`AnyKemRAM → RAM`)** for the ELF-direct word-RAM CLI statement,
discharging `hKemValid` and `hKemBin` (`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`) via
`kyber1024_kem_delta_correct_proof` (`0` open hypotheses). -/
theorem cliPqxdhElfSecureRAM_of_anyKemRAM (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage)
    (h : CryptoVerification.LibsignalCli.CliPqxdhElfSecureAnyKemRAM S ℓ elf) :
    CryptoVerification.LibsignalCli.CliPqxdhElfSecureRAM S ℓ elf := by
  have ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  intro w n hw hn₁ hn₂ hfits
  obtain ⟨R, hOK, hRuns⟩ := h w n hw hn₁ hn₂ hfits
  exact ⟨R, hOK, fun hKemColl ε hGap =>
    hRuns kyber1024KemKeyGen hKemValid hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap)⟩

/-- **Kyber-1024 specialization (`AnyKemRAM → RAM`)** for the top-level binary word-RAM CLI
headline `CliPqxdhBinaryCorrectAndSecureRAM bytes` (`0` open hypotheses). -/
theorem cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM {bytes : List (BitVec 8)}
    (h : CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureRAM bytes := by
  rcases h with ⟨elf, hParse, hCorr, hSec⟩
  exact ⟨elf, hParse, hCorr, fun S ℓ =>
    cliPqxdhElfSecureRAM_of_anyKemRAM S ℓ elf (hSec S ℓ)⟩

/-- **Top-level Kyber-1024 binary word-RAM CLI headline** from `CliRAMLinkW`. -/
theorem cliPqxdhBinaryCorrectAndSecureRAM_of_linkW {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureRAM bytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM
    (cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW hL4 hR)

/-- **Top-level Kyber-1024 binary word-RAM CLI headline** directly from `KeyIndRAMHyps` (at the
kind-split PQXDH family) plus `(CliAdapterLink, CliSessionLink, CliModelLink)`. -/
theorem cliPqxdhBinaryCorrectAndSecureRAM_of_kindHyps_and_components {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hKI : ∀ S : SignalPqxdh.Setup, KeyIndRAMHyps S (pqxdhKeyInd1KeyKindCostedSims S).eval)
    (hComp : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      (∃ L, CliAdapterLink S ℓ w n L) ∧
      (∃ WF D Kc, CliSessionLink S ℓ w n WF D Kc) ∧
      (∃ M, CliModelLink S ℓ w n M)) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureRAM bytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM
    (cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_components hL4
      (fun S => pqxdhKeyIndRAMδ_of_kindHyps S (hKI S)) hComp)

end Kyber1024

end Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp
