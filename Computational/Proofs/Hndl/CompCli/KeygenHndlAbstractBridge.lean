/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import Computational.Proofs.Hndl.CompCli.Defs
-- proof-setup: allow-public-import (CliHaltedPointwiseCoupledKeygenHndl in CliKeygenHndlAbstractLinks)
public import Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
-- proof-setup: allow-public-import (gameRTrackHalted, sampledSessionPqrOf in CliKeygenHndlAbstractLinks)
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.Hndl.CompCli.Composition
import Computational.Proofs.Hndl.CompCli.KeygenHndlOom
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import Computational.Proofs.LibsignalCli.ProcessWellBehaved
import Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound

/-!
# Abstract Word-RAM Bridge for the Promoted `keygen`-Backed Post-Quantum HNDL Headline

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), kept lightweight and
outside the Word-RAM closer cone (matching `AbstractBridgeKeygen.lean` so `ElfHeadlinePq.lean` /
`CliElfLib` do not pull in the Word-RAM closer modules):
* Defines `CliKeygenHndlAbstractLinks` (flat exponent `1` on `ramLinkFactor` for `D_sess` and
  `D_ki`, and two-hop `cliKeygenHndlPrimDesc D_A = 2 ^ 20 * D_A + 2 ^ 39 + 2 ^ 27 + 2 ^ 20` for
  `D_prim`, over `SetupMatchesKeygen S`, `realMathOracles`, `realPEParamsWithKeygen`, and
  `CliHaltedPointwiseCoupledKeygenHndl`);
* Assembles `cliSecurePostQuantumHndl_of_binaryCorrect_and_links` consuming unmodified
  `CliPqxdhBinaryCorrect bytes` + `CliKeygenHndlAbstractLinks` to prove the promoted pure-spec
  headline `CliSecurePostQuantumHndl bytes`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.MainSecurity (Fits GameAdvRAMWithinAns RAMWidthOK RAMWordWindow ramLinkFactor)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState)
open _root_.CryptoGames.MLKEM (kyber1024KemKeyGen)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect QueryBudget Setup)
open _root_.SignalPqxdh.Security (kemDecapsFailureTermActive)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (
  CliPqxdhBinaryCorrect CliPqxdhElfCorrect CliReachesSampleNttStuckKeygen cliRun realPEParams
  realPEParamsWithKeygen
)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins CliKeygenExcusedAbort
  SetupMatchesKeygen bhTargetGameSpec cliGameAdversaryReassoc configRefuseEarlyBobCorr
  keyIndReductionBudget modelPrimsWithKeygen paramsIdsWithSpqr sessionSchemeFixedSpk
  stageOneAsProbComp
)
open CryptoVerification.E2E.Abstract (
  BhKeygenCliGA cliKeygenAddrBudget cliKeygenAdvKMPrimCap cliKeygenHndlPrimDesc
  cliKeygenHndlPrimTime cliKeygenModelPrimsA cliKeygenSessMPrimCap cliKeygenTimeSess
  cliKeygenWireMin evalSessHndlMPrimInSecs hndlCliWireBound pqxdhHndlKeyIndMPrimBoundδ
  realMathOracles sessionGameAnsBound sessionHndlScalarBoundMW sessionIOBound
)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.LibsignalCli.Readable (
  AllSessionsHndlBound CliHndlAdvantage CliSecurePostQuantumHndl SampleNttDivergenceProbHndl
)
open Computational.Proofs.Hndl.CompCli.Defs (
  KeyInd1KeyHndlAdvantage bhE2EHndlExpWithKiSessionTracked bhHndlKindRedWithSessionTracked
  bhHndlPrefixRedWithSessionTracked pqxdhKeyIndImpl1KeyHndl
)
open Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge (CliHaltedPointwiseCoupledKeygenHndl)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (
  gameRTrackHalted sampledSessionPqrOf
)
open _root_.ReductionDsl (isGameQuery)

/-! ## 1. Flat-linked Word-RAM HNDL obligation bundle (`CliKeygenHndlAbstractLinks`) -/

/-- Word-RAM link obligations for `CliSecurePostQuantumHndl` (flat exponent `1` on `ramLinkFactor`
for `D_sess = 2 ^ 10 * D_A + 2 ^ 33` and two-hop `cliKeygenHndlPrimDesc D_A = 2 ^ 20 * D_A + 2 ^ 39
+ 2 ^ 27 + 2 ^ 20` for `D_prim`, over `SetupMatchesKeygen S`, `realMathOracles`,
`realPEParamsWithKeygen`, and `CliHaltedPointwiseCoupledKeygenHndl`). -/
@[expose] def CliKeygenHndlAbstractLinks (S : Setup) (ℓ : ℕ) : Prop :=
  SetupMatchesKeygen S →
  ℓ < 10 ^ 6 →
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  CryptoWellFormedPrimitivesδ P →
  ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
  ∀ (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n₀ T_A D_A : ℕ),
    RAMWordWindow w →
    cliKeygenWireMin ≤ n₀ →
    let n_h := hndlCliWireBound S b qStart n₀
    let nIO := sessionIOBound ℓ qep n_h
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    RAMWidthOK w (16 * cliKeygenAddrBudget S ℓ qep b qStart qs T_A n_h) nIO →
    Fits w (ramLinkFactor * D_A + 2 ^ 29) →
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      CliHonestSendCoins A →
      GameAdvRAMWithinAns (BhKeygenCliGA S ℓ) w n_h (sessionGameAnsBound ℓ qep n_h) T_A qTot D_A
        (cliGameAdversaryReassoc A) →
      let MP := cliKeygenModelPrimsA ℓ P
      let bK := keyIndReductionBudget S qStart b
      let T_prim := cliKeygenHndlPrimTime S ℓ qep b qStart qs T_A n_h
      let D_prim := cliKeygenHndlPrimDesc D_A
      let cAdvK := cliKeygenAdvKMPrimCap S ℓ qep b qStart qs
      let T_sess := cliKeygenTimeSess S ℓ qep b qStart qs T_A n_h
      let D_sessH := ramLinkFactor * D_A + 2 ^ 33
      let cSess := cliKeygenSessMPrimCap S ℓ qep b qStart qs
      let Tr := kemFailCoreTracker (St := GhostState CryptoVerification.E2E.Bytes) (Msg := Plain ℓ)
        (C := CryptoVerification.E2E.Bytes) realPEParamsWithKeygen.base.C.F
        realPEParamsWithKeygen.base.Q.K
      let ki := pqxdhKeyIndImpl1KeyHndl S P
      ∃ B_A : OracleComp (unifSpec + BhG S ℓ) Bool,
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
        CliHaltedPointwiseCoupledKeygenHndl S ℓ realMathOracles realPEParamsWithKeygen qep b qStart
          qs A B_A ∧
        KeyInd1KeyHndlAdvantage S P
          ⟨(bhHndlKindRedWithSessionTracked Tr P realPEParamsWithKeygen.base.C
            realPEParamsWithKeygen.base.Q.K qep x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩ ≤
          pqxdhHndlKeyIndMPrimBoundδ ℓ X25519Pt S MP bK δ_kem w T_prim D_prim cAdvK ∧
        ∀ k < qStart, ∀ flip : Bool,
          𝒟[stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked Tr P ki realPEParamsWithKeygen.base.C
                realPEParamsWithKeygen.base.Q.K qep x25519DecT x25519EncT k).eval1
                  (fun _ => B_A) () qTot false) >>=
            fun o =>
              Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParamsWithKeygen.base.C.F
                realPEParamsWithKeygen.base.Q.K
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr realPEParamsWithKeygen.base.C
                    (spqrV1SessionUniformCoins realPEParamsWithKeygen.base.C.F
                      realPEParamsWithKeygen.base.Q.K)
                    o.1.idA o.1.idB)
                  ℓ o.1.spkCoins)
                3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((bhHndlPrefixRedWithSessionTracked Tr P ki realPEParamsWithKeygen.base.C
                  realPEParamsWithKeygen.base.Q.K qep x25519DecT x25519EncT k).eval2
                    o.2 flip qTot false)].boolBias ≤
            sessionHndlScalarBoundMW realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
              (min qep (qs k + 4)) (qs k) x25519Delta
              (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)

/-! ## 2. Pure-spec promoted HNDL binary headline bridge -/

private theorem realPEParamsWithKeygen_toUnreachedPrims_eq_hndl :
    realPEParamsWithKeygen.toUnreachedPrims realMathOracles =
      CryptoVerification.E2E.realUnreachedPrims kyber1024KemKeyGen := rfl

private theorem isQueryBoundP_or_add_bridge {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    have k₁ := h₁.2 u
    have k₂ := h₂.2 u
    by_cases hp : p t
    · rcases hsplit t hp with hp1 | hp2
      · have _ := h₁.1.resolve_left (not_not.mpr hp1)
        simp only [hp1, ite_true] at k₁
        simpa only [hp, ite_true] using
          (ih u k₁ (k₂.mono (m := n₂) (by split <;> omega))).mono (by omega)
      · have _ := h₂.1.resolve_left (not_not.mpr hp2)
        simp only [hp2, ite_true] at k₂
        simpa only [hp, ite_true] using
          (ih u (k₁.mono (m := n₁) (by split <;> omega)) k₂).mono (by omega)
    · simp only [hp, ite_false]
      exact (ih u (k₁.mono (m := n₁) (by split <;> omega))
        (k₂.mono (m := n₂) (by split <;> omega))).mono le_rfl

private theorem isGameQuery_bound_of_targetAdvPerInstanceBounded_bridge {S : Setup} {ℓ : ℕ}
    {B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  exact isQueryBoundP_or_add_bridge
    (p₁ := fun q =>
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget
        (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget
        (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q =>
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTarget
        (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp [isGameQuery])
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add_bridge (fun _ hq => hq) hTot hStart) hDr

/-- **L4-decoupled promoted post-quantum HNDL binary security (`CliSecurePostQuantumHndl`):**
consumes unmodified `hL4 : CliPqxdhBinaryCorrect bytes` and `hLinks : ∀ S ℓ, CliKeygenHndlAbstractLinks S ℓ`
purely on the proof side and outputs the pure-specification headline `CliSecurePostQuantumHndl bytes`
(including `CliProcessWellBehaved elf`). -/
theorem cliSecurePostQuantumHndl_of_binaryCorrect_and_links {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hLinks : ∀ (S : Setup) (ℓ : ℕ), CliKeygenHndlAbstractLinks S ℓ) :
    CliSecurePostQuantumHndl bytes := by
  rcases hL4 with ⟨elf, hParse, hElf⟩
  obtain ⟨hValid, hDelta⟩ :=
    Computational.Proofs.Kyber1024Delta.HeadlineProof.kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse,
    Computational.Proofs.LibsignalCli.ProcessWellBehaved.cliProcessWellBehaved_of_elfCorrect hElf, ?_⟩
  intro d budget A hHonestSendCoins hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let δ_kem : ℝ≥0∞ := ε_kyber + 1 / (2 : ℝ≥0∞) ^ 112
  have hP : CryptoWellFormedPrimitivesδ P := by
    change CryptoWellFormedPrimitivesδ
      (CryptoVerification.E2E.modelPrims
        (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq_hndl]
    exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cryptoWellFormedPrimitivesδ_realUnreachedPrims
      kyber1024KemKeyGen hValid hKemColl
  have hKemBin : KemDeltaCorrect P δ_kem := by
    change KemDeltaCorrect
      (CryptoVerification.E2E.modelPrims
        (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams) δ_kem
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq_hndl]
    exact hDelta ε_kyber hKyberNoise
  let slack := 290 * min (min d.b_ki.q_on d.b_ki.q_total) d.setup.N_dh
  let n₀ := budget.n - slack
  have hWireLe : cliKeygenWireMin + slack ≤ budget.n := budget.hWireMin
  have hn₀Min : cliKeygenWireMin ≤ n₀ := by omega
  have hn_h : hndlCliWireBound d.setup d.queries.b d.queries.qStart n₀ = budget.n := by
    change n₀ + slack = budget.n
    omega
  have hW : RAMWidthOK budget.w
      (16 * cliKeygenAddrBudget d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
        d.queries.qs budget.steps (hndlCliWireBound d.setup d.queries.b d.queries.qStart n₀))
      (sessionIOBound d.msgLen d.maxEpochs
        (hndlCliWireBound d.setup d.queries.b d.queries.qStart n₀)) := by
    rw [hn_h]
    exact budget.hWidthOK
  have hFitsD : Fits budget.w (ramLinkFactor * budget.advice + 2 ^ 29) := budget.hAdviceFits
  have hRAM : GameAdvRAMWithinAns (BhKeygenCliGA d.setup d.msgLen) budget.w
      (hndlCliWireBound d.setup d.queries.b d.queries.qStart n₀)
      (sessionGameAnsBound d.msgLen d.maxEpochs
        (hndlCliWireBound d.setup d.queries.b d.queries.qStart n₀))
      budget.steps d.queries.qTot budget.advice (cliGameAdversaryReassoc A.adv) := by
    rw [hn_h]
    exact A.hWordRAM
  obtain ⟨B_A, hB_tgt, hCoupled, hKiBnd, hSessBnd⟩ :=
    hLinks d.setup d.msgLen d.hSetup d.hMsgLen hP δ_kem hKemBin d.maxEpochs d.queries.b
      d.queries.qStart d.queries.qs d.queries.hCounterFits32 budget.w n₀ budget.steps budget.advice
      budget.hWindow hn₀Min hW hFitsD A.adv A.hQueryBounded hHonestSendCoins hRAM
  let run := cliRun elf
  let exc6 := CliReachesSampleNttStuckKeygen elf
  let run₀ := Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.patchRunWithKeygen
    exc6 run X realPEParams
  obtain ⟨hSpec5, _hNoMatch, hKg, hDir⟩ := hElf X
  have hImp : ∀ i, CryptoVerification.SignalSession.CliReachesSampleNttStuck elf i → exc6 i :=
    fun _ h =>
      Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas.cliReachesSampleNttStuck_imp_keygen h
  have hCli₀ : CryptoVerification.SignalSession.CliSpecPqxdh run₀ X realPEParams :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecPq_patchRunWithKeygen hImp hSpec5
  have hKg₀ : CryptoVerification.SignalSession.CliSpecPqxdhKeygen run₀ realPEParams :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecPqxdhKeygen_patchRunWithKeygen hKg
  have hDir₀ : Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase.CliSpecDirReadEquivTotal
      run₀ realPEParams :=
    Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.cliSpecDirReadEquiv_patchRunWithKeygen
      hImp hSpec5 hDir
  have hTrans :=
    Computational.Proofs.Hndl.CompCli.KeygenHndlOom.cliPqHndlWithKeygenAdvantage_le_add_badProb
      d.setup (run := run) (run₀ := run₀) realMathOracles realPEParamsWithKeygen d.msgLen
      d.maxEpochs x25519DecT x25519EncT A.adv
      (bad := CliKeygenExcusedAbort exc6 run)
      (fun i hi =>
        (Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun.patchRunWithKeygen_eq_of_not
          (run := run) (X := X) hi).symm)
  have hRun0 := hCoupled run₀ hCli₀ hKg₀ hDir₀ δ_kem hKemBin δ_spqr hSpqrKem
  let Tr := kemFailCoreTracker (St := GhostState CryptoVerification.E2E.Bytes) (Msg := Plain d.msgLen)
    (C := CryptoVerification.E2E.Bytes) realPEParamsWithKeygen.base.C.F
    realPEParamsWithKeygen.base.Q.K
  have hHop1 :=
    Computational.Proofs.Hndl.CompCli.Composition.boolBias_bhE2EHndlExpWithKiSessionTracked_true_le
      Tr P realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
      x25519DecT x25519EncT B_A
  have hHop2 :=
    Computational.Proofs.Hndl.CompCli.Composition.boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum
      Tr P realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
      x25519DecT x25519EncT d.queries.qStart d.queries.qTot B_A hB_tgt.2.2.2.2.2.2.1
      (isGameQuery_bound_of_targetAdvPerInstanceBounded_bridge hB_tgt)
  have hSessSum :
      (∑ k ∈ Finset.range d.queries.qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
              realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
              x25519DecT x25519EncT k).eval1 (fun _ => B_A) () d.queries.qTot false) >>=
          fun o =>
            Prod.fst <$>
              Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.gameRSessionTracked Tr
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr realPEParamsWithKeygen.base.C
                    (spqrV1SessionUniformCoins realPEParamsWithKeygen.base.C.F
                      realPEParamsWithKeygen.base.Q.K)
                    o.1.idA o.1.idB)
                  d.msgLen o.1.spkCoins)
                (2 + 1) d.maxEpochs (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
                  realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
                  x25519DecT x25519EncT k).eval2 o.2 flip d.queries.qTot false)].boolBias) ≤
        AllSessionsHndlBound d budget.w
          (cliKeygenTimeSess d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs
            budget.steps budget.n)
          (2 ^ 10 * budget.advice + 2 ^ 33)
          (cliKeygenSessMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
            d.queries.qs) := by
    refine Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_
    have hk_lt : k < d.queries.qStart := Finset.mem_range.mp hk
    have hTrack :
        𝒟[stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
              realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
              x25519DecT x25519EncT k).eval1 (fun _ => B_A) () d.queries.qTot false) >>=
          fun o =>
            Prod.fst <$>
              Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.gameRSessionTracked Tr
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr realPEParamsWithKeygen.base.C
                    (spqrV1SessionUniformCoins realPEParamsWithKeygen.base.C.F
                      realPEParamsWithKeygen.base.Q.K)
                    o.1.idA o.1.idB)
                  d.msgLen o.1.spkCoins)
                (2 + 1) d.maxEpochs (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
                  realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
                  x25519DecT x25519EncT k).eval2 o.2 flip d.queries.qTot false)].boolBias =
        𝒟[stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
              realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
              x25519DecT x25519EncT k).eval1 (fun _ => B_A) () d.queries.qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf realPEParamsWithKeygen.base.C.F
              realPEParamsWithKeygen.base.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr realPEParamsWithKeygen.base.C
                  (spqrV1SessionUniformCoins realPEParamsWithKeygen.base.C.F
                    realPEParamsWithKeygen.base.Q.K)
                  o.1.idA o.1.idB)
                d.msgLen o.1.spkCoins)
              3 d.maxEpochs (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((bhHndlPrefixRedWithSessionTracked Tr P (pqxdhKeyIndImpl1KeyHndl d.setup P)
                realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
                x25519DecT x25519EncT k).eval2 o.2 flip d.queries.qTot false)].boolBias := by
      simp only [Tr,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.gameRSessionTracked_kemFailCoreTracker_eq]
    rw [hTrack]
    have hSb := hSessBnd k hk_lt flip
    rw [hn_h] at hSb
    exact hSb
  rw [hn_h] at hKiBnd
  have hModelLe :
      𝒟[bhE2EHndlExpWithKiSessionTracked Tr true d.setup P (pqxdhKeyIndImpl1KeyHndl d.setup P)
          realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K d.maxEpochs
          x25519DecT x25519EncT B_A].boolBias ≤
        2 * pqxdhHndlKeyIndMPrimBoundδ d.msgLen X25519Pt d.setup (cliKeygenModelPrimsA d.msgLen P)
              d.b_ki δ_kem budget.w
              (cliKeygenHndlPrimTime d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                d.queries.qs budget.steps budget.n)
              (cliKeygenHndlPrimDesc budget.advice)
              (cliKeygenAdvKMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                d.queries.qs) +
          AllSessionsHndlBound d budget.w
            (cliKeygenTimeSess d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs
              budget.steps budget.n)
            (2 ^ 10 * budget.advice + 2 ^ 33)
            (cliKeygenSessMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
              d.queries.qs) :=
    hHop1.trans (add_le_add (mul_le_mul_of_nonneg_left hKiBnd zero_le) (hHop2.trans hSessSum))
  have hFinal :
      CliHndlAdvantage elf d A.adv ≤
        ((2 * pqxdhHndlKeyIndMPrimBoundδ d.msgLen X25519Pt d.setup (cliKeygenModelPrimsA d.msgLen P)
              d.b_ki δ_kem budget.w
              (cliKeygenHndlPrimTime d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                d.queries.qs budget.steps budget.n)
              (cliKeygenHndlPrimDesc budget.advice)
              (cliKeygenAdvKMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
                d.queries.qs) +
          AllSessionsHndlBound d budget.w
            (cliKeygenTimeSess d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs
              budget.steps budget.n)
            (2 ^ 10 * budget.advice + 2 ^ 33)
            (cliKeygenSessMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
              d.queries.qs)) +
          2 * kemDecapsFailureTermActive d.setup d.queries.b.q_on δ_kem +
          2 * (d.queries.qDR : ℝ≥0∞) * δ_spqr) +
          2 * SampleNttDivergenceProbHndl elf d A.adv :=
    hTrans.trans (add_le_add (hRun0.trans (add_le_add (add_le_add hModelLe le_rfl) le_rfl)) le_rfl)
  simpa [δ_kem, pqxdhHndlKeyIndMPrimBoundδ,
    CryptoVerification.LibsignalCli.Readable.InSec_Kyber1024_KemIndCca_MPrim,
    CryptoVerification.LibsignalCli.Readable.InSec_HKDF_Prf_MPrim,
    CryptoVerification.E2E.Abstract.keygenModelPrimsBundle,
    CryptoVerification.E2E.Abstract.keygenPrimitives, P, add_assoc] using hFinal

end Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge
