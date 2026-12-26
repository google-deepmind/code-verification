/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.Session.AbstractInSec
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
import VCVio.EvalDist.Monad.Measure

/-!
# Non-Vacuity, Soundness, and Finiteness Witnesses (`NonVacuityWitness`)

Untrusted machine-checked witnesses for `MainSecurity/RAMAdversaryNative.lean` and the four
`HeadlineAbstract.lean` statements (`0 sorry`, `std3` axioms only):

1. **Soundness of `eqOnAnsLe` and `RAMPhaseHaltsStep`:**
   * `simulateQ_eq_of_eqOnAnsLe` & `statefulSimulateQ_eq_of_eqOnAnsLe`: answer-bounded tree
     equivalence implies exact `ProbComp` equality against any challenger whose answers satisfy
     `AnswersFitLe` / `AnswersFitLeStateful`.
   * `ramPhaseHaltsStep_implies_ramPhaseHalts`: step-inductive halting strengthens
     `OracleWordRAM.RAMPhaseHalts` and preserves `memOK σ.touched`.
2. **1-query and 2-query answer-inspecting `GameAdvRAMWithin` witnesses (`a < 2 ^ (w - 4)`):**
   * `oneQueryKeyIndAdv_gameAdvRAMWithin` and `twoQueryKeyIndAdv_gameAdvRAMWithin`: explicit
     native `OracleWordRAM` programs (`RAMMacros.none`) that issue 1 and 2 `.revealDhSecrets`
     queries in `keyIndSpec S`, inspect bit 10 of `mem[4]` (`0` on `.noneResp`, `1` otherwise),
     branch genuinely on `ShortAns`-admissible answers, touch only addresses `< 2 ^ (w - 4)`,
     and satisfy `QueryBounded` at `q_total ≥ 1` / `q_total ≥ 2`.
3. **Nontriviality (`≤ 1`, never `⊤`) and inhabitedness of every `InSec*` class:**
   * Every `InSec*` function in Lemma 1, Lemma 2, Lemma 3, and Main is at most `1` (`≠ ⊤`), and
     its cost-bounded word-RAM adversary class is inhabited whenever `16 ≤ T` and `256 ≤ D` on
     `(RAMWordWindow w, n ≤ ramWireMax)`.
4. **Non-vacuity & consistency of Clause 2 (shared-RO `KeyIndRoSoundMPrimAt`):**
   * `keyIndRoSoundAt_one` & `keyIndRoSoundMPrimAt_one`: hold unconditionally at `ε_ro = 1`.
   * `keyIndRoSoundAt_zero_of_ro` & `keyIndRoSoundMPrimAt_zero_of_ro`: hold at `ε_ro = 0` under
     `pqxdhKeyIndImpl1KeyReal = pqxdhKeyIndImpl1KeyRo` / `evalHkdfOrRo false = evalHkdfOrRo true`.
   * `keyInd1KeyRealMPrimAdvantage_eq_realAdvantage` & `keyInd1KeyRoMPrimSharedAdvantage_eq_routeRo`:
     exact real-world and shared-RO forwarding identities.
   * `consistencyDetectorRoThenMPrim_always_true`, `consistencyDetectorMPrimThenRo_always_true`,
     `consistencyDetectorRoThenMPrim_sharedRo_advantage_zero`, and
     `consistencyDetectorMPrimThenRo_sharedRo_advantage_zero`: under the shared lazy RO game,
     querying `.roQuery x` and `primSpec.hkdfDerive96 x` on the same `x` ALWAYS returns identical
     `DRKey`s (1-query consistency detector advantage = `0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.NonVacuityWitness

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithin GameAdvRAMWithinAns
  GameAdvRAMWithinAt GameAdvRAMWithinBudget RAMCfg RAMComputesWithin RAMComputesWithinAt
  RAMComputesWithinCanonWhere RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesAt
  RAMPhaseCanonQueriesWhere RAMPhaseHalts RAMPhaseHaltsStep RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAns ShortAnsAt TargetRAMWithin
  TargetRAMWithin2 ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt eqOnAnsLe evalOracleRAM
  evalRAMPhase instBitCodecBool instBitCodecList instBitCodecNat instBitCodecProd instBitCodecUnit
  natFieldBits natToBits packBits packBitsAux ramCanonQueriesAt ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramQueryPreOK ramRunHalts ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt restrictAnsLe routeUnifAssoc
  specAnsAt specAnsLe supportAnsAt supportAnsLe unpackWords wordBits wordsFor writeWords)
open SignalPqxdh (AeadIndCpa AeadIndCpaAdv BoundedAdv Bytes DRKey GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyInd1KeyRealAdvantage KeyInd1KeyRoAdvantage
  KeyIndAdversary KeyIndQuery KeyIndResponse KeyIndState PrimBaseSpec PrimQuery Primitives
  PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys PrfMsgKeysAdv QueryBounded QueryBudget
  SessionId Setup evalHkdfOrRo isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery
  isKeyIndSendQuery isPrimQuery isPrimQuery₀ keyIndSpec pqxdhKeyInd1KeyExpForHandshake
  pqxdhKeyInd1KeyExpForShared pqxdhKeyInd1KeyRealExp pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  pqxdhKeyIndImpl1KeyRo prfHmacSpec prfMsgKeysSpec primImpl primImplSharedHkdf primSpec
  sigAndDdhSpec)
open SignalPqxdh.NativeCodecs (dec enc instBitCodecKeyIndQuery instBitCodecKeyIndResponse)
open SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin
  GapSigNativeRAMWithin InSecAeadCpa InSecGapDh InSecGapSig InSecKemShCr
  InSecPrfCk InSecPrfHmac InSecPrfMsgKeys KemShCrNativeRAMWithin
  PrfCkNativeRAMWithin PrfHmacNativeRAMWithin PrfMsgKeysNativeRAMWithin SetupFits32
  authAdviceBudget authWireMin instBitCodecKeyIndSigma keyIndAdviceBudget keyIndAnsBudget
  pqxdhAddrBudget prfHmacAnsBudget prfMsgKeysAnsBudget primAnsBudget ramWireMin sigAndDdhAnsBudget)
open PRGScheme (PRGAdversary)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto)
open CryptoGames.Ratchet.LibsignalInst (macForgeryProb)
open CryptoGames.Ratchet.LibsignalSim (spuriousStepTerm)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (BHDRCtlQuery epoch0ChainForgeryTerm eps0IdealUnit hop2CreateCollTerm
  refineConst spkSwapCreationPointHitTerm spkSwapHiddenScalarGuessTerm spkSwapHybridCount
  spkSwapSpuriousStepTerm)
open CryptoVerification.LibsignalSession (macForgeryTerm)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA CkaGA GapDhMPrimRAMWithin GapSigMPrimRAMWithin
  InSecChainPrg InSecCka InSecExpandPrg InSecExtractPrf InSecGapDhMPrim InSecGapSigMPrim
  InSecKemShCrMPrim InSecKeyInd1KeyRealMPrim InSecMultiWireOtcca InSecPrng InSecRootPrg
  InSecSaltPrf KemShCrMPrimRAMWithin KeyInd1KeyRealMPrimAdvantage KeyInd1KeyRoMPrimSharedAdvantage
  KeyIndMPrimRAMWithin KeyIndRoSoundMPrimAt MPrimGA ModelPrimBundle MultiSlotWireGA PrngGA PtPrfGA
  SaltPrfGA SessGA SessInSecValues SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin
  SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle ckaAnsBudget cliAddrBudget
  cliAdviceBudget cliGameAnsBudget cliWireMin evalSessMPrimInSecs fig8AuthScalarBound
  fig8PrivScalarBound fsAuthSlotScalarBound fsPrivScalarBound fsQA hiddenSaltScalarBound
  isSharedRoSafeMPrimQuery isSharedRoSafePrimQuery isSharedRoSafeSessOp
  modelAddrBudget modelAdviceBudget modelGameAnsBudget modelWireMin mprimAnsBudget
  mprimKeyIndSharedImpl multiSlotWireAnsBudget pqxdhKeyInd1KeyRealMPrimExp
  pqxdhKeyInd1KeyRoMPrimSharedExp prngAnsBudget ptPrfAnsBudget routeMPrimHkdfToRo
  routeMPrimToPrimBase routeMPrimToSigDdh saltPrfAnsBudget sessGameAnsBudget sessPrimAnsBudget
  sessionAbstractBound sessionAdviceBudget sessionGameAnsBound sessionIOBound sessionTimeH
  sessionWireMin simMPrimAdv simMPrimCoin simSessAdv simSessCoin)
open SessionPrim (sessPrimSpec)

/-! ## 1. Soundness of `eqOnAnsAt` / `eqOnAnsLe` and `RAMPhaseHaltsStep` -/

/-- Stateless per-query answer-length fit: every answer in the support of `impl q` satisfies
`ShortAnsAt spec ansBudget q`. -/
@[expose] def AnswersFitAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) → ShortAnsAt spec ansBudget q a

/-- Uniform stateless answer-length fit (`ansBudget = fun _ => nAns`). -/
abbrev AnswersFitLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  AnswersFitAt (fun _ => nAns) impl

/-- Lift an `AnswersFitAt` oracle implementation onto `specAnsAt spec ansBudget`. -/
@[expose] def implAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec ProbComp}
    (hFit : AnswersFitAt ansBudget impl) :
    QueryImpl (specAnsAt spec ansBudget) ProbComp :=
  QueryImpl.mk fun q => (fun x => ⟨x.1, hFit q x.1 x.2⟩) <$> MonadAttach.attach (impl q)

private theorem implAnsAt_apply {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec ProbComp}
    (hFit : AnswersFitAt ansBudget impl) (q : (specAnsAt spec ansBudget).Domain) :
    implAnsAt hFit q = (fun x => ⟨x.1, hFit q x.1 x.2⟩) <$> MonadAttach.attach (impl q) := rfl

private theorem restrictAnsAt_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (u : unifSpec.Domain) :
    restrictAnsAt (spec := spec) ansBudget (.inl u) =
      (query (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec ansBudget) (unifSpec.Range u)) := rfl

private theorem restrictAnsAt_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) :
    restrictAnsAt (spec := spec) ansBudget (.inr q) =
      Subtype.val <$> (query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a }) := rfl

theorem simulateQ_implAnsAt_restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec ProbComp}
    (hFit : AnswersFitAt ansBudget impl)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + implAnsAt hFit)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa) =
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · simp [restrictAnsAt_inl]
      exact bind_congr fun x => by simpa using ih x
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt_inr, QueryImpl.add_apply_inr]
      rw [simulateQ_bind]
      simp [implAnsAt_apply]
      have h1 : (do let a ← MonadAttach.attach (impl q)
                    simulateQ (QueryImpl.id' unifSpec + implAnsAt hFit)
                      (simulateQ (restrictAnsAt ansBudget) (mx a.1))) =
                (do let a ← MonadAttach.attach (impl q)
                    simulateQ (QueryImpl.id' unifSpec + impl) (mx a.1)) :=
        bind_congr fun a => by simpa using ih a.1
      rw [h1]
      exact WeaklyLawfulMonadAttach.attach_bind_val (x := impl q)
        (f := fun u => simulateQ (QueryImpl.id' unifSpec + impl) (mx u))

/-- **Stateless soundness of `eqOnAnsAt`:** under `AnswersFitAt ansBudget impl`, per-query
answer-bounded equivalence implies exact `ProbComp` equality. -/
theorem simulateQ_eq_of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec ProbComp}
    (hFit : AnswersFitAt ansBudget impl)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa₁ =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa₂ := by
  rw [← simulateQ_implAnsAt_restrictAnsAt hFit oa₁,
      ← simulateQ_implAnsAt_restrictAnsAt hFit oa₂, hEq]

/-- **Stateless soundness of `eqOnAnsLe`** (`ansBudget = fun _ => nAns`). -/
theorem simulateQ_eq_of_eqOnAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {impl : QueryImpl spec ProbComp} (hFit : AnswersFitLe nAns impl)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsLe (spec := spec) nAns oa₁ oa₂) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa₁ =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa₂ :=
  simulateQ_eq_of_eqOnAnsAt hFit hEq

/-- Stateful per-query answer-length fit for `StateT σ ProbComp` challengers. -/
@[expose] def AnswersFitAtStateful {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp)) : Prop :=
  ∀ (q : spec.Domain) (s₀ : σ) (a : spec.Range q) (s₁ : σ),
    (a, s₁) ∈ support ((impl q).run s₀) → ShortAnsAt spec ansBudget q a

/-- Uniform stateful answer-length fit (`ansBudget = fun _ => nAns`). -/
abbrev AnswersFitLeStateful {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (impl : QueryImpl spec (StateT σ ProbComp)) : Prop :=
  AnswersFitAtStateful (fun _ => nAns) impl

/-- Lift a stateful `AnswersFitAtStateful` challenger onto `specAnsAt spec ansBudget`. -/
@[expose] def statefulImplAnsAt {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (hFit : AnswersFitAtStateful ansBudget impl) :
    QueryImpl (specAnsAt spec ansBudget) (StateT σ ProbComp) :=
  QueryImpl.mk fun q => StateT.mk fun s₀ =>
    (fun x => (⟨x.1.1, hFit q s₀ x.1.1 x.1.2 x.2⟩, x.1.2)) <$>
      MonadAttach.attach ((impl q).run s₀)

private theorem statefulImplAnsAt_apply {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (hFit : AnswersFitAtStateful ansBudget impl) (q : (specAnsAt spec ansBudget).Domain) :
    statefulImplAnsAt hFit q = StateT.mk fun s₀ =>
      (fun x => (⟨x.1.1, hFit q s₀ x.1.1 x.1.2 x.2⟩, x.1.2)) <$>
        MonadAttach.attach ((impl q).run s₀) := rfl

theorem statefulSimulateQ_implAnsAt_restrictAnsAt {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (hFit : AnswersFitAtStateful ansBudget impl)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (s₀ : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) +
        statefulImplAnsAt hFit)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa)).run s₀ =
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · simp [restrictAnsAt_inl]
      exact bind_congr fun x => by simpa using ih x s₀
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt_inr, QueryImpl.add_apply_inr, StateT.run_bind]
      rw [simulateQ_bind]
      simp [statefulImplAnsAt_apply]
      have h1 : (do let a ← MonadAttach.attach ((impl q).run s₀)
                    (simulateQ (QueryImpl.liftTarget (StateT σ ProbComp) (QueryImpl.id' unifSpec) +
                      statefulImplAnsAt hFit) (simulateQ (restrictAnsAt ansBudget) (mx a.1.1))).run a.1.2) =
                (do let a ← MonadAttach.attach ((impl q).run s₀)
                    (simulateQ (QueryImpl.liftTarget (StateT σ ProbComp) (QueryImpl.id' unifSpec) +
                      impl) (mx a.1.1)).run a.1.2) :=
        bind_congr fun a => by simpa using ih a.1.1 a.1.2
      rw [h1]
      exact WeaklyLawfulMonadAttach.attach_bind_val (x := (impl q).run s₀)
        (f := fun p =>
          (simulateQ (QueryImpl.liftTarget (StateT σ ProbComp) (QueryImpl.id' unifSpec) + impl)
            (mx p.1)).run p.2)

/-- **Stateful soundness of `eqOnAnsAt`:** under `AnswersFitAtStateful ansBudget impl`, per-query
answer-bounded equivalence implies exact `ProbComp` equality of stateful game runs. -/
theorem statefulSimulateQ_eq_of_eqOnAnsAt {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (hFit : AnswersFitAtStateful ansBudget impl)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) (s₀ : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      oa₁).run s₀ =
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      oa₂).run s₀ := by
  rw [← statefulSimulateQ_implAnsAt_restrictAnsAt hFit oa₁ s₀,
      ← statefulSimulateQ_implAnsAt_restrictAnsAt hFit oa₂ s₀, hEq]

/-- **Stateful soundness of `eqOnAnsLe`** (`ansBudget = fun _ => nAns`). -/
theorem statefulSimulateQ_eq_of_eqOnAnsLe {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {impl : QueryImpl spec (StateT σ ProbComp)}
    (hFit : AnswersFitLeStateful nAns impl)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsLe (spec := spec) nAns oa₁ oa₂) (s₀ : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      oa₁).run s₀ =
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      oa₂).run s₀ :=
  statefulSimulateQ_eq_of_eqOnAnsAt hFit hEq s₀

theorem supportAnsAt_eq_supportAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) (fun _ => nAns) oa = supportAnsLe (spec := spec) nAns oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [supportAnsAt, supportAnsLe]
  | query_bind t mx ih =>
    ext y
    rcases t with u | q
    · simp [supportAnsAt, restrictAnsAt, supportAnsLe]
      refine exists_congr fun i => ?_
      change y ∈ supportAnsAt (fun _ => nAns) (mx i) ↔ y ∈ supportAnsLe nAns (mx i)
      rw [ih]
    · simp [supportAnsAt, restrictAnsAt, supportAnsLe, ShortAnsAt]
      refine exists_congr fun a => and_congr_right fun _ => ?_
      change y ∈ supportAnsAt (fun _ => nAns) (mx a) ↔ y ∈ supportAnsLe nAns (mx a)
      rw [ih]

theorem supportAnsAt_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α β : Type} (oa : OracleComp (unifSpec + spec) α)
    (f : α → OracleComp (unifSpec + spec) β) :
    supportAnsAt (spec := spec) ansBudget (oa >>= f) =
      ⋃ a ∈ supportAnsAt (spec := spec) ansBudget oa, supportAnsAt (spec := spec) ansBudget (f a) := by
  simp [supportAnsAt, simulateQ_bind]

theorem ramRunHaltsAt_implies_supportAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {maxTime Q S : ℕ}
    {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c →
      ∀ o ∈ supportAnsAt (spec := spec) ansBudget
          (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c),
        ∃ out c', o = some (out, c') ∧ c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧
          c'.touched.card ≤ S ∧ memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩
  | 0, _, h => False.elim h
  | fuel + 1, c, ⟨_, _, _, _, _, hStep⟩ => by
      intro o ho
      simp only [ramRunWithin] at ho
      rw [supportAnsAt_bind] at ho
      simp only [Set.mem_iUnion, exists_prop] at ho
      obtain ⟨st, hst, ho'⟩ := ho
      have h := hStep st hst
      cases st with
      | fault => exact False.elim h
      | next c' => exact ramRunHaltsAt_implies_supportAnsAt spec h o ho'
      | halt out c' =>
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'
          exact ⟨out, c', ho', h⟩

/-- Step-inductive `RAMPhaseHaltsStep` strengthens `OracleWordRAM.RAMPhaseHalts`. -/
theorem ramPhaseHaltsStep_implies_ramPhaseHalts {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {T Q S nAns : ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStep spec w p T Q S nAns memOK post snap bs) :
    RAMPhaseHalts spec w RAMMacros.none p T Q S nAns
      (fun out σ => post out σ ∧ memOK σ.touched) snap bs := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  intro o ho
  rw [← supportAnsAt_eq_supportAnsLe] at ho
  simp only [ramRunPhase, hLoad] at ho
  obtain ⟨out, c', rfl, ht, hq, hs, hm, hp⟩ := ramRunHaltsAt_implies_supportAnsAt spec hRun o ho
  exact ⟨out, c', rfl, ht, hq, hs, hp, hm⟩

/-! ## 2. 1-Query and 2-Query Answer-Inspecting `GameAdvRAMWithin` Witnesses -/

/-- Packed 10-bit `BitCodec` encoding of `KeyIndQuery.revealDhSecrets` (`tag = 10`, value `221`). -/
def revealDhQueryBits : List Bool :=
  [true, false, true, true, true, false, true, true, false, false]

theorem encode_revealDhSecrets_eq (S : Setup) :
    BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) = revealDhQueryBits := by
  simp [BitCodec.encode, enc, natToBits, revealDhQueryBits]

theorem decode_revealDhQueryBits (S : Setup) :
    BitCodec.decode (α := KeyIndQuery S) revealDhQueryBits = some (.revealDhSecrets, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, revealDhQueryBits]

theorem bitsToNat_lt_pow : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: rest => by
      have ih := bitsToNat_lt_pow rest
      have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by ring
      rw [List.length_cons, hpow, bitsToNat]
      cases b <;> (simp; omega)

theorem bitsToNat_testBit : ∀ (bs : List Bool) (i : ℕ),
    (bitsToNat bs).testBit i = bs.getD i false
  | [], _ => by simp [bitsToNat]
  | b :: rest, 0 => by
      cases b <;> simp [bitsToNat, Nat.testBit_zero]
  | b :: rest, i + 1 => by
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat rest) / 2 = bitsToNat rest := by
        cases b
        · simp
        · simp; omega
      rw [bitsToNat, Nat.testBit_succ, hdiv]
      exact bitsToNat_testBit rest i

private theorem wordsFor_eq_one {w k : ℕ} (hw : 64 ≤ w) (hk1 : 1 ≤ k) (hk : k ≤ 64) :
    wordsFor w k = 1 := by
  unfold wordsFor
  rw [ite_eq_right_iff.mpr fun h => by omega]
  have heq : k + w - 1 = (k - 1) + w := by omega
  rw [heq, Nat.add_div_right (k - 1) (by omega), Nat.div_eq_of_lt (by omega)]

private theorem wordsFor_le_succ {w k : ℕ} (hw : 1 ≤ w) :
    wordsFor w k ≤ k + 1 := by
  unfold wordsFor
  rw [ite_eq_right_iff.mpr fun h => by omega]
  have hmul : k ≤ k * w := Nat.le_mul_of_pos_right k hw
  have hadd : (k + 1) * w = k * w + w := by simpa using Nat.add_mul k 1 w
  have hlt : (k + w - 1) / w < k + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  omega

theorem unpackWords_221_eq {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ) (hm : mem 2 = 221) :
    unpackWords w mem 2 10 = revealDhQueryBits := by
  have hwf : wordsFor w 10 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  unfold unpackWords
  rw [hwf, show List.range 1 = [0] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, hm]
  apply List.ext_getElem
  · have hlen : revealDhQueryBits.length = 10 := rfl
    simp [wordBits, hlen]; omega
  · intro i _ h2
    have hi : i < 10 := by change i < revealDhQueryBits.length at h2; simpa [revealDhQueryBits] using h2
    rw [List.getElem_take]
    simp only [wordBits, List.getElem_ofFn]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

theorem unpackWords_bit0_eq {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ) {v : ℕ}
    (hm : mem 3 = v) (hv : v ≤ 1) :
    unpackWords w mem 3 1 = [decide (v = 1)] := by
  have hwf : wordsFor w 1 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  unfold unpackWords
  rw [hwf, show List.range 1 = [0] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, hm]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl
  · apply List.ext_getElem
    · simp [wordBits]; omega
    · intro i _ h2
      have hi : i = 0 := by simp at h2; omega
      subst hi; simp [wordBits]
  · apply List.ext_getElem
    · simp [wordBits]; omega
    · intro i _ h2
      have hi : i = 0 := by simp at h2; omega
      subst hi; simp [wordBits]

theorem encode_keyIndResponse_nonempty (r : KeyIndResponse) :
    2 ≤ (BitCodec.encode r).length ∧
      (BitCodec.encode r).getD 0 false = decide (r ≠ .noneResp) := by
  cases r <;> simp [BitCodec.encode, enc, natToBits]

theorem packBits_length_le (w : ℕ) (bs : List Bool) :
    (packBits w bs).length ≤ wordsFor w bs.length := by
  unfold packBits
  generalize wordsFor w bs.length = fuel
  induction fuel generalizing bs with
  | zero => simp [packBitsAux]
  | succ k ih =>
      cases bs with
      | nil => simp [packBitsAux]
      | cons b rest =>
          simp only [packBitsAux, List.length_cons]
          exact Nat.succ_le_succ (ih _)

theorem packBits_word0_bit10 (S : Setup) {w : ℕ} (hw : 64 ≤ w) (ans : KeyIndResponse) :
    let bits := BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
      Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)
    let ws := packBits w bits
    1 ≤ ws.length ∧
      Fits w (ws.getD 0 0) ∧
      ((ws.getD 0 0 >>> 10) &&& 1) = (if ans ≠ .noneResp then 1 else 0) := by
  intro bits ws
  have hbits : bits = revealDhQueryBits ++ BitCodec.encode ans := by
    change BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++ BitCodec.encode ans = _
    rw [encode_revealDhSecrets_eq]
  obtain ⟨hlenAns, hbit0⟩ := encode_keyIndResponse_nonempty ans
  have hbitsLen : 12 ≤ bits.length := by
    rw [hbits, List.length_append]
    have : revealDhQueryBits.length = 10 := rfl
    omega
  have hwfPos : 0 < wordsFor w bits.length := by
    unfold wordsFor; rw [ite_eq_right_iff.mpr fun h => by omega]
    exact Nat.div_pos (by omega) (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hwfPos)
  obtain ⟨b0, brest, hbsCons⟩ := List.exists_cons_of_length_pos (by omega : 0 < bits.length)
  have hws0 : ws = bitsToNat (bits.take w) :: packBitsAux w k (bits.drop w) := by
    unfold ws packBits; rw [hk, hbsCons]; rfl
  have hget0 : ws.getD 0 0 = bitsToNat (bits.take w) := by rw [hws0]; rfl
  have hfits0 : Fits w (ws.getD 0 0) := by
    rw [hget0]; unfold Fits
    exact lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  refine ⟨by rw [hws0]; simp, hfits0, ?_⟩
  rw [hget0]
  have htb : ((bitsToNat (bits.take w) >>> 10) &&& 1) =
      if (bits.take w).getD 10 false then 1 else 0 := by
    have h1 : ((bitsToNat (bits.take w) >>> 10) &&& 1) =
        if (bitsToNat (bits.take w)).testBit 10 then 1 else 0 := by
      rw [Nat.testBit, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (bitsToNat (bits.take w) >>> 10) with h | h <;> simp [h]
    rw [h1, bitsToNat_testBit]
  have htake10 : (bits.take w).getD 10 false = (BitCodec.encode ans).getD 0 false := by
    have h10w : 10 < w := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h10w,
      ← List.getD_eq_getElem?_getD, hbits]
    have hlenQ : revealDhQueryBits.length = 10 := rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenQ,
      Nat.sub_self, ← List.getD_eq_getElem?_getD]
  rw [htb, htake10, hbit0]
  by_cases hne : ans ≠ .noneResp <;> simp [hne]

/-- 1-query native word-RAM program (`14` instructions over `8` registers): queries
`.revealDhSecrets` once, extracts bit 10 of `mem[4]`, and halts with `decide (ans ≠ .noneResp)`. -/
def pOneQuery : RAMProgram 8 :=
  [ .const 0 2
  , .const 4 221
  , .store 0 4
  , .const 1 10
  , .const 2 4
  , .query 0 1 2 3
  , .load 5 2
  , .const 6 10
  , .bin .shiftRight 5 5 6
  , .const 6 1
  , .bin .and 5 5 6
  , .const 7 3
  , .store 7 5
  , .halt 7 6 ]

/-- 2-query native word-RAM program (`15` instructions over `8` registers): queries
`.revealDhSecrets` twice and halts with `decide (ans₂ ≠ .noneResp)`. -/
def pTwoQuery : RAMProgram 8 :=
  [ .const 0 2
  , .const 4 221
  , .store 0 4
  , .const 1 10
  , .const 2 4
  , .query 0 1 2 3
  , .query 0 1 2 3
  , .load 5 2
  , .const 6 10
  , .bin .shiftRight 5 5 6
  , .const 6 1
  , .bin .and 5 5 6
  , .const 7 3
  , .store 7 5
  , .halt 7 6 ]

/-- 1-query answer-inspecting `KeyInd` adversary computation. -/
def oneQueryKeyIndAdvComp (S : Setup) : OracleComp (unifSpec + keyIndSpec S) Bool := do
  let r ← (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
  pure (decide (r ≠ .noneResp))

/-- 2-query answer-inspecting `KeyInd` adversary computation. -/
def twoQueryKeyIndAdvComp (S : Setup) : OracleComp (unifSpec + keyIndSpec S) Bool := do
  let _ ← (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
  let r₂ ← (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
  pure (decide (r₂ ≠ .noneResp))

/-- Bundled `KeyIndAdversary S` for `oneQueryKeyIndAdvComp S`. -/
def oneQueryKeyIndAdv (S : Setup) : KeyIndAdversary S := ⟨oneQueryKeyIndAdvComp S⟩

/-- Bundled `KeyIndAdversary S` for `twoQueryKeyIndAdvComp S`. -/
def twoQueryKeyIndAdv (S : Setup) : KeyIndAdversary S := ⟨twoQueryKeyIndAdvComp S⟩

theorem oneQueryKeyIndAdv_queryBounded (S : Setup) (b : QueryBudget)
    (hq : 1 ≤ b.q_total) (hqOn : 1 ≤ b.q_on) :
    QueryBounded (oneQueryKeyIndAdv S) b := by
  change IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧
    IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [oneQueryKeyIndAdv, oneQueryKeyIndAdvComp, isKeyIndRoQuery]
  · simp [oneQueryKeyIndAdv, oneQueryKeyIndAdvComp, isKeyIndSendQuery]
  · simp [oneQueryKeyIndAdv, oneQueryKeyIndAdvComp, isKeyIndRecvQuery]
  · simp [oneQueryKeyIndAdv, oneQueryKeyIndAdvComp, isGameQuery]; omega
  · simp [oneQueryKeyIndAdv, oneQueryKeyIndAdvComp, isKeyIndOnlineQuery]; omega

theorem twoQueryKeyIndAdv_queryBounded (S : Setup) (b : QueryBudget)
    (hq : 2 ≤ b.q_total) (hqOn : 2 ≤ b.q_on) :
    QueryBounded (twoQueryKeyIndAdv S) b := by
  change IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _ ∧
    IsQueryBoundP _ _ _ ∧ IsQueryBoundP _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [twoQueryKeyIndAdv, twoQueryKeyIndAdvComp, isKeyIndRoQuery]
  · simp [twoQueryKeyIndAdv, twoQueryKeyIndAdvComp, isKeyIndSendQuery]
  · simp [twoQueryKeyIndAdv, twoQueryKeyIndAdvComp, isKeyIndRecvQuery]
  · simp [twoQueryKeyIndAdv, twoQueryKeyIndAdvComp, isGameQuery]
    exact ⟨by omega, fun _ => by omega⟩
  · simp [twoQueryKeyIndAdv, twoQueryKeyIndAdvComp, isKeyIndOnlineQuery]
    exact ⟨by omega, fun _ => by omega⟩

/-- Non-vacuous branching witness on `ShortAns`: both `.noneResp` (yielding `false`) and
`.acceptFreshResp` (yielding `true`) satisfy `ShortAns (keyIndSpec S) n .revealDhSecrets` for every
`10 ≤ n`. -/
theorem shortAns_revealDhSecrets_both_branches (S : Setup) {n : ℕ} (hn : 10 ≤ n) :
    ShortAns (keyIndSpec S) n .revealDhSecrets .noneResp ∧
      ShortAns (keyIndSpec S) n .revealDhSecrets .acceptFreshResp ∧
      decide ((KeyIndResponse.noneResp : KeyIndResponse) ≠ .noneResp) = false ∧
      decide ((KeyIndResponse.acceptFreshResp : KeyIndResponse) ≠ .noneResp) = true := by
  have h0 : (BitCodec.encode (KeyIndResponse.noneResp : KeyIndResponse)).length = 2 := by
    simp [BitCodec.encode, enc, natToBits]
  have h7 : (BitCodec.encode (KeyIndResponse.acceptFreshResp : KeyIndResponse)).length = 8 := by
    simp [BitCodec.encode, enc, natToBits]
  refine ⟨?_, ?_, by decide, by decide⟩
  · change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
      BitCodec.encode KeyIndResponse.noneResp).length ≤
      (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length + n
    rw [List.length_append, encode_revealDhSecrets_eq, h0]
    have : revealDhQueryBits.length = 10 := rfl
    omega
  · change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
      BitCodec.encode KeyIndResponse.acceptFreshResp).length ≤
      (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length + n
    rw [List.length_append, encode_revealDhSecrets_eq, h7]
    have : revealDhQueryBits.length = 10 := rfl
    omega

theorem pOneQuery_bits_le : ramProgramBits pOneQuery + 1 ≤ 512 := by
  simp [pOneQuery, ramProgramBits, ramInstrBits, natFieldBits, natToBits]

theorem pTwoQuery_bits_le : ramProgramBits pTwoQuery + 1 ≤ 512 := by
  simp [pTwoQuery, ramProgramBits, ramInstrBits, natToBits, natFieldBits]

private theorem fits_of_bank0 {w x : ℕ} (hx : x < 2 ^ (w - 4)) : Fits w x := by
  unfold Fits
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))

private theorem bank0_fits_of_le {w x : ℕ} (hw : 64 ≤ w) (hx : x ≤ 2 ^ 22) :
    x < 2 ^ (w - 4) ∧ Fits w x := by
  have h1 : (2 : ℕ) ^ 22 < 2 ^ 60 := by decide
  have h2 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨by omega, fits_of_bank0 (by omega)⟩

private theorem det_step_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp fuel : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c c' : RAMCfg r}
    (hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c'))
    (ht : c.time ≤ maxTime) (hq : c.queries ≤ Q) (hs : c.touched.card ≤ Sp)
    (hm : memOK c.touched) (hpre : ramQueryPreOK w p Q Sp memOK c)
    (hnext : ramRunHaltsAt spec w p maxTime Q Sp ansBudget memOK post fuel c') :
    ramRunHaltsAt spec w p maxTime Q Sp ansBudget memOK post (fuel + 1) c := by
  refine ⟨ht, hq, hs, hm, hpre, fun st hst => ?_⟩
  rw [hstep] at hst
  simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
  subst hst; exact hnext

private theorem det_halt_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q Sp fuel : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c c' : RAMCfg r} {out : List Bool}
    (hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.halt out c'))
    (ht : c.time ≤ maxTime) (hq : c.queries ≤ Q) (hs : c.touched.card ≤ Sp)
    (hm : memOK c.touched) (hpre : ramQueryPreOK w p Q Sp memOK c)
    (ht' : c'.time ≤ maxTime) (hq' : c'.queries ≤ Q) (hs' : c'.touched.card ≤ Sp)
    (hm' : memOK c'.touched) (hpost : post out ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt spec w p maxTime Q Sp ansBudget memOK post (fuel + 1) c := by
  refine ⟨ht, hq, hs, hm, hpre, fun st hst => ?_⟩
  rw [hstep] at hst
  simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
  subst hst; exact ⟨ht', hq', hs', hm', hpost⟩

private theorem det_step_canon {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime fuel : ℕ} {qBufOK : ℕ → List Bool → Prop} {ansBudget : spec.Domain → ℕ}
    {p : RAMProgram r} {c c' : RAMCfg r}
    (hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c'))
    (hnoq : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen))
    (hnext : ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget fuel c') :
    ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget (fuel + 1) c := by
  refine ⟨?_, fun st hst => ?_⟩
  · cases hp : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len out outLen => exact False.elim (hnoq ptr len out outLen hp)
        | _ => trivial
  · rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; exact hnext

private theorem det_halt_canon {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime fuel : ℕ} {qBufOK : ℕ → List Bool → Prop} {ansBudget : spec.Domain → ℕ}
    {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool}
    (hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.halt out c'))
    (hnoq : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen)) :
    ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget (fuel + 1) c := by
  refine ⟨?_, fun st hst => ?_⟩
  · cases hp : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len out outLen => exact False.elim (hnoq ptr len out outLen hp)
        | _ => trivial
  · rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; trivial

theorem ramCanonQueriesWhere_of_noQuery {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    (hp : ∀ (pc : ℕ) ptr len out outLen, p[pc]? ≠ some (RAMInstr.query ptr len out outLen))
    (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r), ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget fuel c
  | 0, _ => trivial
  | fuel + 1, c =>
      ⟨by cases h : p[c.pc]? with
          | none => trivial
          | some ins =>
              cases ins with
              | query ptr len out outLen => exact False.elim (hp c.pc ptr len out outLen h)
              | _ => trivial,
       fun st _ => by
         cases st with
         | next c' => exact ramCanonQueriesWhere_of_noQuery spec w qBufOK p hp maxTime ansBudget fuel c'
         | _ => trivial⟩

private theorem card_insert_le {α : Type*} [DecidableEq α] (x : α) (s : Finset α) :
    (insert x s).card ≤ s.card + 1 := Finset.card_insert_le x s

/-- Executes the 8-instruction post-query tail (`pc = base .. base + 7`) on `p`. -/
private theorem tail_halts_and_eval (S : Setup) {w maxTime Q Sp n : ℕ} {p : RAMProgram 8}
    {base : ℕ} (hw : 64 ≤ w)
    (hp0 : p[base]? = some (.load 5 2))
    (hp1 : p[base + 1]? = some (.const 6 10))
    (hp2 : p[base + 2]? = some (.bin .shiftRight 5 5 6))
    (hp3 : p[base + 3]? = some (.const 6 1))
    (hp4 : p[base + 4]? = some (.bin .and 5 5 6))
    (hp5 : p[base + 5]? = some (.const 7 3))
    (hp6 : p[base + 6]? = some (.store 7 5))
    (hp7 : p[base + 7]? = some (.halt 7 6))
    {c : RAMCfg 8} {ans : KeyIndResponse} {fuel : ℕ}
    (hpc : c.pc = base)
    (hr2 : c.data.regs 2 = 4)
    (hm4f : Fits w (c.data.mem 4))
    (hm4 : ((c.data.mem 4 >>> 10) &&& 1) = if ans ≠ .noneResp then 1 else 0)
    (htime : c.time + 9 ≤ maxTime)
    (hq : c.queries ≤ Q)
    (hcard : c.touched.card + 3 ≤ Sp)
    (hmem : ∀ a ∈ c.touched, a < 2 ^ (w - 4))
    (hfuel : 9 ≤ fuel) :
    ramRunHalts (keyIndSpec S) w p maxTime Q Sp n
      (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c ∧
    (∀ qBufOK : ℕ → List Bool → Prop,
      ramCanonQueriesWhere (keyIndSpec S) w qBufOK p maxTime (fun _ => n) fuel c) ∧
    ∃ cFinal,
      ramRunWithin (spec := keyIndSpec S) w RAMMacros.none p maxTime fuel c =
        pure (some ([decide (ans ≠ .noneResp)], cFinal)) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 9 := ⟨fuel - 9, by omega⟩
  have hwf1 : wordsFor w 1 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  have hb4 := bank0_fits_of_le hw (show 4 ≤ 2 ^ 22 by decide)
  have hb3 := bank0_fits_of_le hw (show 3 ≤ 2 ^ 22 by decide)
  have hb10 := bank0_fits_of_le hw (show 10 ≤ 2 ^ 22 by decide)
  have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
  have hfShr : Fits w (c.data.mem 4 >>> 10) := by
    unfold Fits at hm4f ⊢
    exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hm4f
  have hfAnd : Fits w ((c.data.mem 4 >>> 10) &&& 1) := by
    rw [hm4]
    by_cases hne : ans ≠ .noneResp <;> simp [hne, hb1.2, (bank0_fits_of_le hw (by decide : 0 ≤ 2 ^ 22)).2]
  -- Step 0: load 5 2
  let c1 : RAMCfg 8 :=
    { c with pc := base + 1, data := c.data.set 5 (c.data.mem 4), time := c.time + 1,
             touched := insert 4 c.touched }
  have hs0 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c = pure (.next c1) := by
    simp [ramStepWithin, ramStep, hpc, hp0, hr2, ramInstrPreCost, show c.time + 1 ≤ maxTime by omega, c1]
  -- Step 1: const 6 10
  let c2 : RAMCfg 8 :=
    { c1 with pc := base + 2, data := c1.data.set 6 10, time := c.time + 2 }
  have hs1 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c1 = pure (.next c2) := by
    simp only [ramStepWithin, ramStep, c1, hp1, hb10.2, ramInstrPreCost,
      show c.time + 1 + 1 ≤ maxTime by omega, ↓reduceIte, pure_bind, c2]
  -- Step 2: bin shiftRight 5 5 6
  let c3 : RAMCfg 8 :=
    { c2 with pc := base + 3, data := c2.data.set 5 (c.data.mem 4 >>> 10), time := c.time + 3 }
  have hs2 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c2 = pure (.next c3) := by
    have hr5 : c2.data.regs 5 = c.data.mem 4 := by simp [c2, c1, RAMData.set]
    have hr6 : c2.data.regs 6 = 10 := by simp [c2, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c2.pc = base + 2 from rfl, hp2, ramInstrPreCost,
      show c2.time = c.time + 2 from rfl, show c.time + 2 + 1 ≤ maxTime by omega, ↓reduceIte,
      hr5, hr6, MainSecurity.RAMBinOp.eval, hfShr, pure_bind, c3]
  -- Step 3: const 6 1
  let c4 : RAMCfg 8 :=
    { c3 with pc := base + 4, data := c3.data.set 6 1, time := c.time + 4 }
  have hs3 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c3 = pure (.next c4) := by
    simp only [ramStepWithin, ramStep, c3, hp3, hb1.2, ramInstrPreCost,
      show c.time + 3 + 1 ≤ maxTime by omega, ↓reduceIte, pure_bind, c4]
  -- Step 4: bin and 5 5 6
  let v := if ans ≠ .noneResp then 1 else 0
  let c5 : RAMCfg 8 :=
    { c4 with pc := base + 5, data := c4.data.set 5 v, time := c.time + 5 }
  have hs4 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c4 = pure (.next c5) := by
    have hr5 : c4.data.regs 5 = c.data.mem 4 >>> 10 := by simp [c4, c3, RAMData.set]
    have hr6 : c4.data.regs 6 = 1 := by simp [c4, RAMData.set]
    have hv : Fits w v := by
      simp only [v]
      split_ifs <;> simp [hb1.2, (bank0_fits_of_le hw (by decide : 0 ≤ 2 ^ 22)).2]
    unfold ramStepWithin ramStep
    simp only [show c4.pc = base + 4 from rfl, hp4, ramInstrPreCost,
      show c4.time = c.time + 4 from rfl, show c.time + 4 + 1 ≤ maxTime by omega, ↓reduceIte,
      hr5, hr6, MainSecurity.RAMBinOp.eval, hm4, show (if ans ≠ .noneResp then 1 else 0) = v from rfl,
      hv, pure_bind, c5]
  -- Step 5: const 7 3
  let c6 : RAMCfg 8 :=
    { c5 with pc := base + 6, data := c5.data.set 7 3, time := c.time + 6 }
  have hs5 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c5 = pure (.next c6) := by
    simp only [ramStepWithin, ramStep, c5, hp5, hb3.2, ramInstrPreCost,
      show c.time + 5 + 1 ≤ maxTime by omega, ↓reduceIte, pure_bind, c6]
  -- Step 6: store 7 5
  let c7 : RAMCfg 8 :=
    { c6 with pc := base + 7,
              data := ⟨c6.data.regs, Function.update c6.data.mem 3 v⟩,
              time := c.time + 7,
              touched := insert 3 c6.touched }
  have hs6 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c6 = pure (.next c7) := by
    have hr7 : c6.data.regs 7 = 3 := by simp [c6, RAMData.set]
    have hr5 : c6.data.regs 5 = v := by simp [c6, c5, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c6.pc = base + 6 from rfl, hp6, ramInstrPreCost,
      show c6.time = c.time + 6 from rfl, show c.time + 6 + 1 ≤ maxTime by omega, ↓reduceIte,
      hr7, hr5, pure_bind, c7]
  -- Step 7: halt 7 6
  let c8 : RAMCfg 8 :=
    { c7 with time := c.time + 9, touched := c7.touched ∪ Finset.Ico 3 4 }
  have hs7 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c7 =
      pure (.halt [decide (ans ≠ .noneResp)] c8) := by
    have hr7 : c7.data.regs 7 = 3 := by simp [c7, c6, RAMData.set]
    have hr6 : c7.data.regs 6 = 1 := by simp [c7, c6, c5, c4, RAMData.set]
    have hvle : v ≤ 1 := by simp only [v]; split_ifs <;> omega
    have hunp : unpackWords w c7.data.mem 3 1 = [decide (ans ≠ .noneResp)] := by
      have h1 := unpackWords_bit0_eq hw c7.data.mem (v := v) (by simp [c7]) hvle
      have h2 : decide (v = 1) = decide (ans ≠ .noneResp) := by
        by_cases hne : ans ≠ .noneResp <;> simp [v, hne]
      rw [h1, h2]
    unfold ramStepWithin ramStep
    simp only [show c7.pc = base + 7 from rfl, hp7, ramInstrPreCost,
      show c7.time = c.time + 7 from rfl, hr7, hr6, hwf1,
      show c.time + 7 + (1 + 1) ≤ maxTime by omega, ↓reduceIte,
      show Fits w (3 + 1) from hb4.2, hunp, pure_bind, c8]
  have hm1 : ∀ a ∈ c1.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb4.1
    · exact hmem a ha'
  have hm7 : ∀ a ∈ c7.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb3.1
    · exact hm1 a ha'
  have hm8 : ∀ a ∈ c8.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_union.mp ha with ha' | ha'
    · exact hm7 a ha'
    · simp only [Finset.mem_Ico] at ha'; have : a = 3 := by omega
      subst a; exact hb3.1
  have hcard1 : c1.touched.card ≤ c.touched.card + 1 := card_insert_le 4 c.touched
  have hcard7 : c7.touched.card ≤ c.touched.card + 2 := by
    have h := card_insert_le 3 c1.touched
    change (insert 3 c1.touched).card ≤ _
    omega
  have hcard8 : c8.touched.card ≤ Sp := by
    have hsub : c8.touched = c7.touched := by
      ext x; dsimp only [c8, c7]
      by_cases hx : x ∈ c6.touched <;> simp [hx]
    rw [hsub]; omega
  have hh7 : ramRunHalts (keyIndSpec S) w p maxTime Q Sp n
      (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (f + 2) c7 :=
    det_halt_halts hs7 (by dsimp only [c7]; omega) hq (by omega) hm7
      (by simp [ramQueryPreOK, c7, hp7])
      (by dsimp only [c8]; omega) hq hcard8 hm8 ⟨decide (ans ≠ .noneResp), [], rfl⟩
  have hh6 := det_step_halts hs6 (by dsimp only [c6]; omega) hq
    (by dsimp only [c6, c5, c4, c3, c2]; omega) hm1
    (by simp [ramQueryPreOK, c6, hp6]) hh7
  have hh5 := det_step_halts hs5 (by dsimp only [c5]; omega) hq
    (by dsimp only [c5, c4, c3, c2]; omega) hm1
    (by simp [ramQueryPreOK, c5, hp5]) hh6
  have hh4 := det_step_halts hs4 (by dsimp only [c4]; omega) hq
    (by dsimp only [c4, c3, c2]; omega) hm1
    (by simp [ramQueryPreOK, c4, hp4]) hh5
  have hh3 := det_step_halts hs3 (by dsimp only [c3]; omega) hq
    (by dsimp only [c3, c2]; omega) hm1
    (by simp [ramQueryPreOK, c3, hp3]) hh4
  have hh2 := det_step_halts hs2 (by dsimp only [c2]; omega) hq
    (by dsimp only [c2]; omega) hm1
    (by simp [ramQueryPreOK, c2, hp2]) hh3
  have hh1 := det_step_halts hs1 (by dsimp only [c1]; omega) hq (by omega) hm1
    (by simp [ramQueryPreOK, c1, hp1]) hh2
  have hh0 := det_step_halts hs0 (by omega) hq (by omega) hmem
    (by simp [ramQueryPreOK, hpc, hp0]) hh1
  have hcan : ∀ qBufOK : ℕ → List Bool → Prop,
      ramCanonQueriesWhere (keyIndSpec S) w qBufOK p maxTime (fun _ => n) (f + 9) c := by
    intro qBufOK
    have hc7 : ramCanonQueriesWhere (keyIndSpec S) w qBufOK p maxTime (fun _ => n) (f + 2) c7 :=
      det_halt_canon hs7 (by simp [c7, hp7])
    have hc6 := det_step_canon hs6 (by simp [c6, hp6]) hc7
    have hc5 := det_step_canon hs5 (by simp [c5, hp5]) hc6
    have hc4 := det_step_canon hs4 (by simp [c4, hp4]) hc5
    have hc3 := det_step_canon hs3 (by simp [c3, hp3]) hc4
    have hc2 := det_step_canon hs2 (by simp [c2, hp2]) hc3
    have hc1 := det_step_canon hs1 (by simp [c1, hp1]) hc2
    simpa [Nat.add_assoc] using det_step_canon hs0 (by simp [hpc, hp0]) hc1
  refine ⟨by simpa [Nat.add_assoc] using hh0, hcan, c8, ?_⟩
  simp only [ramRunWithin, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, pure_bind]

/-- Single `.query 0 1 2 3` step certificate at `.revealDhSecrets` (`mem[2] = 221`, `r₀ = 2`,
`r₁ = 10`, `r₂ = 4`). -/
private theorem query_revealDh_step (S : Setup) {w maxTime Q Sp n : ℕ} {p : RAMProgram 8}
    {qpc : ℕ} (hw : 64 ≤ w) (hnFit : n + 20 < 2 ^ (w - 4))
    (hpq : p[qpc]? = some (.query 0 1 2 3))
    {c : RAMCfg 8} (hpc : c.pc = qpc)
    (hr0 : c.data.regs 0 = 2) (hr1 : c.data.regs 1 = 10) (hr2 : c.data.regs 2 = 4)
    (hm2 : c.data.mem 2 = 221)
    (htime : c.time + n + 16 ≤ maxTime)
    (hq : c.queries + 1 ≤ Q)
    (hcard : c.touched.card + n + 16 ≤ Sp)
    (hmem : ∀ a ∈ c.touched, a < 2 ^ (w - 4)) :
    ramQueryPreOK w p Q Sp (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) c ∧
    (∀ ans : KeyIndResponse, ShortAns (keyIndSpec S) n .revealDhSecrets ans →
      let bits := BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
        Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)
      let ws := packBits w bits
      let c' : RAMCfg 8 :=
        { pc := qpc + 1
          data := ⟨Function.update c.data.regs 3 bits.length, writeWords c.data.mem 4 ws⟩
          time := c.time + 2 + ws.length
          queries := c.queries + 1
          touched := c.touched ∪ Finset.Ico 2 3 ∪ Finset.Ico 4 (4 + ws.length) }
      c'.data.regs 0 = 2 ∧ c'.data.regs 1 = 10 ∧ c'.data.regs 2 = 4 ∧
        c'.data.mem 2 = 221 ∧
        Fits w (c'.data.mem 4) ∧
        ((c'.data.mem 4 >>> 10) &&& 1) = (if ans ≠ .noneResp then 1 else 0) ∧
        c'.time ≤ c.time + n + 15 ∧
        c'.touched.card ≤ c.touched.card + n + 14 ∧
        (∀ a ∈ c'.touched, a < 2 ^ (w - 4))) ∧
    ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c =
      (do
        let ans ← (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
          OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
        let bits := BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)
        let ws := packBits w bits
        let c' : RAMCfg 8 :=
          { pc := qpc + 1
            data := ⟨Function.update c.data.regs 3 bits.length, writeWords c.data.mem 4 ws⟩
            time := c.time + 2 + ws.length
            queries := c.queries + 1
            touched := c.touched ∪ Finset.Ico 2 3 ∪ Finset.Ico 4 (4 + ws.length) }
        if Fits w bits.length ∧ Fits w (4 + ws.length) then
          if c'.time ≤ maxTime then pure (.next c') else pure .fault
        else pure .fault) := by
  have hwf10 : wordsFor w 10 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  have hb2 := bank0_fits_of_le hw (show 2 ≤ 2 ^ 22 by decide)
  have hb3 := bank0_fits_of_le hw (show 3 ≤ 2 ^ 22 by decide)
  have hpre : ramQueryPreOK w p Q Sp (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) c := by
    simp only [ramQueryPreOK, hpc, hpq, hr0, hr1, hwf10]
    refine ⟨hq, ?_, ?_⟩
    · change (c.touched ∪ Finset.Ico 2 3).card ≤ Sp
      have hc1 : (c.touched ∪ Finset.Ico 2 3).card ≤ c.touched.card + (Finset.Ico 2 3).card :=
        Finset.card_union_le _ _
      have hc2 : (Finset.Ico 2 3).card = 1 := by simp
      omega
    · intro a ha; rcases Finset.mem_union.mp ha with ha' | ha'
      · exact hmem a ha'
      · simp only [Finset.mem_Ico] at ha'; have : a = 2 := by omega
        subst a; exact hb2.1
  refine ⟨hpre, ?_, ?_⟩
  · intro ans hShort
    have hqLen : (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length = 10 := by
      rw [encode_revealDhSecrets_eq]; rfl
    have hwsPos_f0_b10 := packBits_word0_bit10 S hw ans
    dsimp only at hwsPos_f0_b10 ⊢
    obtain ⟨hwsPos, hf0, hbit10⟩ := hwsPos_f0_b10
    set bits := BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
      Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)
    set ws := packBits w bits
    have hbitsLe : bits.length ≤ 10 + n := by
      simpa [ShortAns, hqLen, bits] using hShort
    have hwsLe : ws.length ≤ n + 11 := by
      have h1 : ws.length ≤ wordsFor w bits.length := packBits_length_le w bits
      have h2 : wordsFor w bits.length ≤ bits.length + 1 := wordsFor_le_succ (by omega)
      omega
    obtain ⟨w0, ws', hwsCons⟩ := List.exists_cons_of_length_pos hwsPos
    have hm4eq : writeWords c.data.mem 4 ws 4 = ws.getD 0 0 := by
      rw [hwsCons]; simp [writeWords]
    have hm2eq : writeWords c.data.mem 4 ws 2 = 221 := by
      simp [writeWords, hm2]
    have hcardU : (c.touched ∪ Finset.Ico 2 3 ∪ Finset.Ico 4 (4 + ws.length)).card ≤
        c.touched.card + n + 14 := by
      have u1 := Finset.card_union_le (c.touched ∪ Finset.Ico 2 3) (Finset.Ico 4 (4 + ws.length))
      have u2 := Finset.card_union_le c.touched (Finset.Ico 2 3)
      have cI1 : (Finset.Ico 2 3).card = 1 := by simp
      have cI2 : (Finset.Ico 4 (4 + ws.length)).card = ws.length := by simp
      omega
    have hmemU : ∀ a ∈ c.touched ∪ Finset.Ico 2 3 ∪ Finset.Ico 4 (4 + ws.length),
        a < 2 ^ (w - 4) := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · rcases Finset.mem_union.mp ha1 with ha0 | haI
        · exact hmem a ha0
        · simp only [Finset.mem_Ico] at haI; have : a = 2 := by omega
          subst a; exact hb2.1
      · simp only [Finset.mem_Ico] at ha2; omega
    refine ⟨by simp [hr0], by simp [hr1], by simp [hr2], hm2eq, ?_, ?_, by omega, hcardU, hmemU⟩
    · rw [hm4eq]; exact hf0
    · rw [hm4eq]; exact hbit10
  · have hunp := unpackWords_221_eq hw c.data.mem hm2
    have hdec := decode_revealDhQueryBits S
    simp only [ramStepWithin, ramStep, hpc, hpq, ramInstrPreCost, hr0, hr1, hr2, hwf10,
      show c.time + (1 + 1) ≤ maxTime by omega, hb3.2, ↓reduceIte, hunp, hdec, bind_assoc]
    refine bind_congr fun ans => ?_
    by_cases hf : Fits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
        Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ∧
      Fits w (4 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
        Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length)
    · simp [hf, Nat.add_assoc]
    · simp [hf]

private theorem prefix5_steps (S : Setup) {w maxTime Q Sp n fuel : ℕ} {p : RAMProgram 8}
    (hw : 64 ≤ w)
    (hp0 : p[0]? = some (.const 0 2))
    (hp1 : p[1]? = some (.const 4 221))
    (hp2 : p[2]? = some (.store 0 4))
    (hp3 : p[3]? = some (.const 1 10))
    (hp4 : p[4]? = some (.const 2 4))
    (htime : 5 ≤ maxTime) (hcard : 2 ≤ Sp) :
    ∃ c₀ c₅,
      ramLoad w (RAMSnapshot.empty 8) ([] : List Bool) = some c₀ ∧
      c₅.pc = 5 ∧ c₅.time = 5 ∧ c₅.queries = 0 ∧
      c₅.data.regs 0 = 2 ∧ c₅.data.regs 1 = 10 ∧ c₅.data.regs 2 = 4 ∧ c₅.data.mem 2 = 221 ∧
      c₅.touched.card ≤ 2 ∧ (∀ a ∈ c₅.touched, a < 2 ^ (w - 4)) ∧
      (ramRunHalts (keyIndSpec S) w p maxTime Q Sp n
        (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c₅ →
        ramRunHalts (keyIndSpec S) w p maxTime Q Sp n
          (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel + 5) c₀) ∧
      (∀ qBufOK : ℕ → List Bool → Prop,
        ramCanonQueriesWhere (keyIndSpec S) w qBufOK p maxTime (fun _ => n) fuel c₅ →
        ramCanonQueriesWhere (keyIndSpec S) w qBufOK p maxTime (fun _ => n) (fuel + 5) c₀) ∧
      ramRunWithin (spec := keyIndSpec S) w RAMMacros.none p maxTime (fuel + 5) c₀ =
        ramRunWithin (spec := keyIndSpec S) w RAMMacros.none p maxTime fuel c₅ := by
  have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
  have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
  have hb2 := bank0_fits_of_le hw (show 2 ≤ 2 ^ 22 by decide)
  have hb4 := bank0_fits_of_le hw (show 4 ≤ 2 ^ 22 by decide)
  have hb10 := bank0_fits_of_le hw (show 10 ≤ 2 ^ 22 by decide)
  have hb221 := bank0_fits_of_le hw (show 221 ≤ 2 ^ 22 by decide)
  have hps : packBits w ([] : List Bool) = [] := by
    unfold packBits wordsFor
    rw [ite_eq_right_iff.mpr fun h => by omega]
    have hd : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
    simp [hd, packBitsAux]
  let c₀ : RAMCfg 8 :=
    { pc := 0
      data := ⟨(RAMData.zero 8).regs, writeWords (RAMData.zero 8).mem 0 [0]⟩
      time := 0
      queries := 0
      touched := ∅ ∪ Finset.range 1 }
  have hLoad : ramLoad w (RAMSnapshot.empty 8) ([] : List Bool) = some c₀ := by
    simp [ramLoad, RAMSnapshot.empty, hps, hb0.2, hb1.2, c₀]
  let c₁ : RAMCfg 8 := { c₀ with pc := 1, data := c₀.data.set 0 2, time := 1 }
  let c₂ : RAMCfg 8 := { c₁ with pc := 2, data := c₁.data.set 4 221, time := 2 }
  let c₃ : RAMCfg 8 :=
    { c₂ with pc := 3, data := ⟨c₂.data.regs, Function.update c₂.data.mem 2 221⟩,
              time := 3, touched := insert 2 c₂.touched }
  let c₄ : RAMCfg 8 := { c₃ with pc := 4, data := c₃.data.set 1 10, time := 4 }
  let c₅ : RAMCfg 8 := { c₄ with pc := 5, data := c₄.data.set 2 4, time := 5 }
  have hs0 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c₀ = pure (.next c₁) := by
    simp [ramStepWithin, ramStep, c₀, hp0, hb2.2, ramInstrPreCost, show 1 ≤ maxTime by omega, c₁]
  have hs1 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c₁ = pure (.next c₂) := by
    simp [ramStepWithin, ramStep, c₁, hp1, hb221.2, ramInstrPreCost, show 2 ≤ maxTime by omega, c₂]
  have hs2 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c₂ = pure (.next c₃) := by
    have hr0 : c₂.data.regs 0 = 2 := by simp [c₂, c₁, RAMData.set]
    have hr4 : c₂.data.regs 4 = 221 := by simp [c₂, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c₂.pc = 2 from rfl, hp2, ramInstrPreCost, show c₂.time = 2 from rfl,
      show 2 + 1 ≤ maxTime by omega, ↓reduceIte, hr0, hr4, pure_bind, c₃]
  have hs3 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c₃ = pure (.next c₄) := by
    simp [ramStepWithin, ramStep, c₃, hp3, hb10.2, ramInstrPreCost, show 4 ≤ maxTime by omega, c₄]
  have hs4 : ramStepWithin (spec := keyIndSpec S) w RAMMacros.none maxTime p c₄ = pure (.next c₅) := by
    simp [ramStepWithin, ramStep, c₄, hp4, hb4.2, ramInstrPreCost, show 5 ≤ maxTime by omega, c₅]
  have hm0 : ∀ a ∈ c₀.touched, a < 2 ^ (w - 4) := by
    intro a ha; simp [c₀] at ha; subst a; exact hb0.1
  have hm3 : ∀ a ∈ c₃.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb2.1
    · exact hm0 a ha'
  have hc0_card : c₀.touched.card = 1 := by simp [c₀]
  have hc3_card : c₃.touched.card ≤ 2 := by
    have := card_insert_le 2 c₀.touched
    change (insert 2 c₀.touched).card ≤ 2
    omega
  refine ⟨c₀, c₅, hLoad, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hc3_card, hm3, ?_, ?_, ?_⟩
  · simp [c₅, c₄, c₃, c₂, c₁, RAMData.set]
  · simp [c₅, c₄, RAMData.set]
  · simp [c₅, RAMData.set]
  · simp [c₅, c₄, c₃, RAMData.set]
  · intro h5
    have h4 := det_step_halts hs4 (by dsimp only [c₄]; omega) (Nat.zero_le _)
      (by dsimp only [c₄]; omega) hm3 (by simp [ramQueryPreOK, c₄, hp4]) h5
    have h3 := det_step_halts hs3 (by dsimp only [c₃]; omega) (Nat.zero_le _)
      (by omega) hm3 (by simp [ramQueryPreOK, c₃, hp3]) h4
    have h2 := det_step_halts hs2 (by dsimp only [c₂]; omega) (Nat.zero_le _)
      (by dsimp only [c₂, c₁]; omega) hm0 (by simp [ramQueryPreOK, c₂, hp2]) h3
    have h1 := det_step_halts hs1 (by dsimp only [c₁]; omega) (Nat.zero_le _)
      (by dsimp only [c₁]; omega) hm0 (by simp [ramQueryPreOK, c₁, hp1]) h2
    exact det_step_halts hs0 (by dsimp only [c₀]; omega) (Nat.zero_le _)
      (by omega) hm0 (by simp [ramQueryPreOK, c₀, hp0]) h1
  · intro qBufOK hc5
    have hc4 := det_step_canon hs4 (by simp [c₄, hp4]) hc5
    have hc3 := det_step_canon hs3 (by simp [c₃, hp3]) hc4
    have hc2 := det_step_canon hs2 (by simp [c₂, hp2]) hc3
    have hc1 := det_step_canon hs1 (by simp [c₁, hp1]) hc2
    exact det_step_canon hs0 (by simp [c₀, hp0]) hc1
  · simp only [ramRunWithin, hs0, hs1, hs2, hs3, hs4, pure_bind]

private theorem simulateQ_restrictAnsLe_query_bind (S : Setup) (n : ℕ) {α : Type}
    (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) α) :
    simulateQ (restrictAnsLe (spec := keyIndSpec S) n)
      ((query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= k) =
    (query (spec := unifSpec + specAnsLe (keyIndSpec S) n) (.inr .revealDhSecrets) :
      OracleComp (unifSpec + specAnsLe (keyIndSpec S) n)
        { a : KeyIndResponse // ShortAns (keyIndSpec S) n .revealDhSecrets a }) >>=
      fun a => simulateQ (restrictAnsLe (spec := keyIndSpec S) n) (k a.1) := by
  simp [restrictAnsLe, restrictAnsAt]

private theorem mem_supportAnsAt_query_bind (S : Setup) (n : ℕ) {α : Type}
    (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) α) (x : α) :
    x ∈ supportAnsAt (spec := keyIndSpec S) (fun _ => n)
      ((query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) :
        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= k) ↔
    ∃ ans : KeyIndResponse, ShortAns (keyIndSpec S) n .revealDhSecrets ans ∧
      x ∈ supportAnsAt (spec := keyIndSpec S) (fun _ => n) (k ans) := by
  simp [supportAnsAt, restrictAnsAt]

private theorem allQueriesFit_query_bind {ι α : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) (t : G.Domain) (k : G.Range t → OracleComp (unifSpec + G) α) :
    AllQueriesFit n ((query (spec := unifSpec + G) (.inr t) :
      OracleComp (unifSpec + G) (G.Range t)) >>= k) ↔
    (BitCodec.encode t).length ≤ n ∧ ∀ u, AllQueriesFit n (k u) :=
  Iff.rfl

/-- **1-Query `GameAdvRAMWithinAns` Witness (`a < 2 ^ (w - 4)`):** `oneQueryKeyIndAdv S` satisfies
`GameAdvRAMWithinAns` on every `RAMWordWindow w`, `10 ≤ n`, and `nAns + 20 < 2 ^ (w - 4)` (no
`n ≤ 2 ^ 20` cap!) with `nAns + 32 ≤ T`, `1 ≤ Q`, and `512 ≤ D`. -/
theorem oneQueryKeyIndAdv_gameAdvRAMWithinAns (S : Setup) {w n nAns T Q D : ℕ}
    (hw : RAMWordWindow w) (hnMin : 10 ≤ n) (hnFit : nAns + 20 < 2 ^ (w - 4))
    (hT : nAns + 32 ≤ T) (hQ : 1 ≤ Q) (hD : 512 ≤ D) :
    GameAdvRAMWithinAns (keyIndSpec S) w n nAns T Q D (oneQueryKeyIndAdv S).run := by
  refine ⟨⟨nAns + 20, 8, pOneQuery, false, ?_, fun () _ => ?_⟩, ?_⟩
  · have := pOneQuery_bits_le
    have hfalse : (BitCodec.encode false).length = 1 := rfl
    omega
  · obtain ⟨f, rfl⟩ : ∃ f, T = f + 15 := ⟨T - 15, by omega⟩
    obtain ⟨c₀, c₅, hLoad, hpc5, ht5, hq5, hr0, hr1, hr2, hm2, hcard5, hm5, hLift, hLiftC, hRun5⟩ :=
      prefix5_steps S (p := pOneQuery) (maxTime := f + 15) (Q := Q) (Sp := nAns + 20) (n := nAns)
        (fuel := f + 10) hw.1 rfl rfl rfl rfl rfl (by omega) (by omega)
    obtain ⟨hpre5, hPostAns, hStep5⟩ :=
      query_revealDh_step S (p := pOneQuery) (maxTime := f + 15) (Q := Q) (Sp := nAns + 20)
        (n := nAns) (qpc := 5) hw.1 hnFit rfl hpc5 hr0 hr1 hr2 hm2 (by omega) (by omega)
        (by omega) hm5
    have hShortFits : ∀ ans : KeyIndResponse, ShortAns (keyIndSpec S) nAns .revealDhSecrets ans →
        (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ 11 + nAns ∧
        Fits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ∧
        Fits w (4 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length) := by
      intro ans hShort
      have hqLen : (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length = 10 := by
        rw [encode_revealDhSecrets_eq]; rfl
      have hbitsLe : (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ≤ 10 + nAns := by
        simpa [ShortAns, hqLen] using hShort
      have hwsLe := packBits_length_le w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
        Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))
      have hwfLe : wordsFor w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ≤ 11 + nAns :=
        (wordsFor_le_succ (by have := hw.1; omega)).trans (by omega)
      have hplen : (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ 11 + nAns := hwsLe.trans hwfLe
      exact ⟨hplen, fits_of_bank0 (by omega), fits_of_bank0 (by omega)⟩
    refine ⟨⟨c₀, ?_, ?_⟩, ?_, ?_⟩
    · simpa [BitCodec.encode] using hLoad
    · apply hLift
      refine ⟨by omega, by omega, by omega, hm5, hpre5, fun st hst => ?_⟩
      rw [hStep5, mem_supportAnsAt_query_bind] at hst
      obtain ⟨ans, hShort, hst'⟩ := hst
      obtain ⟨hr0', hr1', hr2', hm2', hm4f', hm4', ht', hcard', hmem'⟩ := hPostAns ans hShort
      obtain ⟨hplen, hf1, hf2⟩ := hShortFits ans hShort
      have htLim : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 15 := by omega
      dsimp only at hst'
      simp only [hf1, hf2, htLim, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
        support_pure, Set.mem_singleton_iff] at hst'
      subst hst'
      exact (tail_halts_and_eval S (p := pOneQuery) (base := 6) hw.1
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2' hm4f' hm4'
        (by dsimp only at ht' ⊢; omega) (by dsimp only; omega)
        (by dsimp only at hcard' ⊢; omega) hmem' (by omega)).1
    · intro c₀' hc₀'
      have hEqC : c₀' = c₀ := Option.some.inj (by simpa [BitCodec.encode, hLoad] using hc₀'.symm)
      subst hEqC
      apply hLiftC
      refine ⟨?_, fun st hst => ?_⟩
      · simp only [hpc5, show pOneQuery[5]? = some (.query 0 1 2 3) from rfl, hr0, hr1]
        intro _
        exact ⟨hnMin, KeyIndQuery.revealDhSecrets,
          (unpackWords_221_eq hw.1 c₅.data.mem hm2).trans (encode_revealDhSecrets_eq S).symm⟩
      · rw [hStep5, mem_supportAnsAt_query_bind] at hst
        obtain ⟨ans, hShort, hst'⟩ := hst
        obtain ⟨_, _, hr2', _, hm4f', hm4', ht', hcard', hmem'⟩ := hPostAns ans hShort
        obtain ⟨hplen, hf1, hf2⟩ := hShortFits ans hShort
        have htLim : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
            Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 15 := by omega
        dsimp only at hst'
        simp only [hf1, hf2, htLim, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hst'
        subst hst'
        exact (tail_halts_and_eval S (p := pOneQuery) (base := 6) (maxTime := f + 15) (Q := Q)
          (Sp := nAns + 20) (n := nAns) (ans := ans) (fuel := f + 9) hw.1
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2' hm4f' hm4'
          (by dsimp only at ht' ⊢; omega) (by dsimp only; omega)
          (by dsimp only at hcard' ⊢; omega) hmem' (by omega)).2.1 _
    · unfold eqOnAnsAt evalOracleRAM oneQueryKeyIndAdv oneQueryKeyIndAdvComp
      have hLoadUnit : ramRunPhase (spec := keyIndSpec S) w RAMMacros.none pOneQuery (f + 15)
          (RAMSnapshot.empty 8) (BitCodec.encode ()) =
          ramRunWithin (spec := keyIndSpec S) w RAMMacros.none pOneQuery (f + 15) (f + 15) c₀ := by
        simp [ramRunPhase, BitCodec.encode, hLoad]
      rw [hLoadUnit, show f + 15 = (f + 10) + 5 by omega, hRun5]
      change simulateQ (restrictAnsLe nAns) ((ramStepWithin w RAMMacros.none ((f + 10) + 5) pOneQuery c₅ >>= _) >>= _) = _
      rw [show (f + 10) + 5 = f + 15 by omega, hStep5, bind_assoc, bind_assoc,
        simulateQ_restrictAnsLe_query_bind, simulateQ_restrictAnsLe_query_bind]
      refine bind_congr fun ⟨ans, hShort⟩ => ?_
      obtain ⟨_, _, hr2', _, hm4f', hm4', ht', hcard', hmem'⟩ := hPostAns ans hShort
      obtain ⟨hplen, hf1, hf2⟩ := hShortFits ans hShort
      have htLim : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 15 := by omega
      obtain ⟨_, _, cFinal, hTailEval⟩ := tail_halts_and_eval S (p := pOneQuery) (base := 6)
        (maxTime := f + 15) (Q := Q) (Sp := nAns + 20) (n := nAns) (ans := ans) (fuel := f + 9)
        hw.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2' hm4f' hm4'
        (by dsimp only at ht' ⊢; omega) (by dsimp only; omega)
        (by dsimp only at hcard' ⊢; omega) hmem' (by omega)
      dsimp only
      simp only [hf1, hf2, htLim, and_self, ↓reduceIte, pure_bind]
      rw [hTailEval]
      simp [BitCodec.decode]
  · unfold oneQueryKeyIndAdv oneQueryKeyIndAdvComp
    rw [allQueriesFit_query_bind]
    exact ⟨by rw [encode_revealDhSecrets_eq]; exact hnMin, fun _ => trivial⟩

/-- **1-Query `GameAdvRAMWithin` Witness (`nAns = n`).** -/
theorem oneQueryKeyIndAdv_gameAdvRAMWithin (S : Setup) {w n T Q D : ℕ}
    (hw : RAMWordWindow w) (hnMin : 10 ≤ n) (hnFit : n + 20 < 2 ^ (w - 4))
    (hT : n + 32 ≤ T) (hQ : 1 ≤ Q) (hD : 512 ≤ D) :
    GameAdvRAMWithin (keyIndSpec S) w n T Q D (oneQueryKeyIndAdv S).run :=
  oneQueryKeyIndAdv_gameAdvRAMWithinAns S hw hnMin hnFit hT hQ hD

/-- **2-Query `GameAdvRAMWithinAns` Witness (`a < 2 ^ (w - 4)`):** `twoQueryKeyIndAdv S` satisfies
`GameAdvRAMWithinAns` on every `RAMWordWindow w`, `10 ≤ n`, and `nAns + 20 < 2 ^ (w - 4)` with
`2 * nAns + 48 ≤ T`, `2 ≤ Q`, and `512 ≤ D`. -/
theorem twoQueryKeyIndAdv_gameAdvRAMWithinAns (S : Setup) {w n nAns T Q D : ℕ}
    (hw : RAMWordWindow w) (hnMin : 10 ≤ n) (hnFit : nAns + 20 < 2 ^ (w - 4))
    (hT : 2 * nAns + 48 ≤ T) (hQ : 2 ≤ Q) (hD : 512 ≤ D) :
    GameAdvRAMWithinAns (keyIndSpec S) w n nAns T Q D (twoQueryKeyIndAdv S).run := by
  refine ⟨⟨2 * nAns + 36, 8, pTwoQuery, false, ?_, fun () _ => ?_⟩, ?_⟩
  · have := pTwoQuery_bits_le
    have hfalse : (BitCodec.encode false).length = 1 := rfl
    omega
  · obtain ⟨f, rfl⟩ : ∃ f, T = f + 16 := ⟨T - 16, by omega⟩
    obtain ⟨c₀, c₅, hLoad, hpc5, ht5, hq5, hr0, hr1, hr2, hm2, hcard5, hm5, hLift, hLiftC, hRun5⟩ :=
      prefix5_steps S (p := pTwoQuery) (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36)
        (n := nAns) (fuel := f + 11) hw.1 rfl rfl rfl rfl rfl (by omega) (by omega)
    obtain ⟨hpre5, hPostAns1, hStep5⟩ :=
      query_revealDh_step S (p := pTwoQuery) (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36)
        (n := nAns) (qpc := 5) hw.1 hnFit rfl hpc5 hr0 hr1 hr2 hm2 (by omega) (by omega)
        (by omega) hm5
    have hShortFits : ∀ ans : KeyIndResponse, ShortAns (keyIndSpec S) nAns .revealDhSecrets ans →
        (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ 11 + nAns ∧
        Fits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ∧
        Fits w (4 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length) := by
      intro ans hShort
      have hqLen : (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length = 10 := by
        rw [encode_revealDhSecrets_eq]; rfl
      have hbitsLe : (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ≤ 10 + nAns := by
        simpa [ShortAns, hqLen] using hShort
      have hwsLe := packBits_length_le w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
        Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))
      have hwfLe : wordsFor w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q)).length ≤ 11 + nAns :=
        (wordsFor_le_succ (by have := hw.1; omega)).trans (by omega)
      have hplen : (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ 11 + nAns := hwsLe.trans hwfLe
      exact ⟨hplen, fits_of_bank0 (by omega), fits_of_bank0 (by omega)⟩
    refine ⟨⟨c₀, ?_, ?_⟩, ?_, ?_⟩
    · simpa [BitCodec.encode] using hLoad
    · apply hLift
      refine ⟨by omega, by omega, by omega, hm5, hpre5, fun st1 hst1 => ?_⟩
      rw [hStep5, mem_supportAnsAt_query_bind] at hst1
      obtain ⟨ans1, hShort1, hst1'⟩ := hst1
      obtain ⟨hr0_1, hr1_1, hr2_1, hm2_1, _, _, ht_1, hcard_1, hmem_1⟩ := hPostAns1 ans1 hShort1
      obtain ⟨hplen1, hf1_1, hf2_1⟩ := hShortFits ans1 hShort1
      have htLim1 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
      dsimp only at hst1'
      simp only [hf1_1, hf2_1, htLim1, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
        support_pure, Set.mem_singleton_iff] at hst1'
      subst hst1'
      obtain ⟨hpre6, hPostAns2, hStep6⟩ :=
        query_revealDh_step S (p := pTwoQuery) (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36)
          (n := nAns) (qpc := 6) hw.1 hnFit rfl rfl hr0_1 hr1_1 hr2_1 hm2_1
          (by dsimp only at ht_1 ⊢; omega) (by dsimp only; omega)
          (by dsimp only at hcard_1 ⊢; omega) hmem_1
      refine ⟨by dsimp only at ht_1 ⊢; omega, by dsimp only; omega,
        by dsimp only at hcard_1 ⊢; omega, hmem_1, hpre6, fun st2 hst2 => ?_⟩
      rw [hStep6, mem_supportAnsAt_query_bind] at hst2
      obtain ⟨ans2, hShort2, hst2'⟩ := hst2
      obtain ⟨_, _, hr2_2, _, hm4f_2, hm4_2, ht_2, hcard_2, hmem_2⟩ := hPostAns2 ans2 hShort2
      obtain ⟨hplen2, hf1_2, hf2_2⟩ := hShortFits ans2 hShort2
      have htLim2 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length + 2 +
          (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans2⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
      dsimp only at hst2'
      simp only [hf1_2, hf2_2, htLim2, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
        support_pure, Set.mem_singleton_iff] at hst2'
      subst hst2'
      exact (tail_halts_and_eval S (p := pTwoQuery) (base := 7) hw.1
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2_2 hm4f_2 hm4_2
        (by dsimp only at ht_1 ht_2 ⊢; omega) (by dsimp only; omega)
        (by dsimp only at hcard_1 hcard_2 ⊢; omega) hmem_2 (by omega)).1
    · intro c₀' hc₀'
      have hEqC : c₀' = c₀ := Option.some.inj (by simpa [BitCodec.encode, hLoad] using hc₀'.symm)
      subst hEqC
      apply hLiftC
      refine ⟨?_, fun st1 hst1 => ?_⟩
      · simp only [hpc5, show pTwoQuery[5]? = some (.query 0 1 2 3) from rfl, hr0, hr1]
        intro _
        exact ⟨hnMin, KeyIndQuery.revealDhSecrets,
          (unpackWords_221_eq hw.1 c₅.data.mem hm2).trans (encode_revealDhSecrets_eq S).symm⟩
      · rw [hStep5, mem_supportAnsAt_query_bind] at hst1
        obtain ⟨ans1, hShort1, hst1'⟩ := hst1
        obtain ⟨hr0_1, hr1_1, hr2_1, hm2_1, _, _, ht_1, hcard_1, hmem_1⟩ := hPostAns1 ans1 hShort1
        obtain ⟨hplen1, hf1_1, hf2_1⟩ := hShortFits ans1 hShort1
        have htLim1 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
            Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
        dsimp only at hst1'
        simp only [hf1_1, hf2_1, htLim1, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hst1'
        subst hst1'
        obtain ⟨_, hPostAns2, hStep6⟩ :=
          query_revealDh_step S (p := pTwoQuery) (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36)
            (n := nAns) (qpc := 6) hw.1 hnFit rfl rfl hr0_1 hr1_1 hr2_1 hm2_1
            (by dsimp only at ht_1 ⊢; omega) (by dsimp only; omega)
            (by dsimp only at hcard_1 ⊢; omega) hmem_1
        refine ⟨?_, fun st2 hst2 => ?_⟩
        · simp only [show pTwoQuery[6]? = some (.query 0 1 2 3) from rfl]
          dsimp only at hr0_1 hr1_1 hm2_1 ⊢
          rw [hr0_1, hr1_1]
          intro _
          exact ⟨hnMin, KeyIndQuery.revealDhSecrets,
            (unpackWords_221_eq hw.1 _ hm2_1).trans (encode_revealDhSecrets_eq S).symm⟩
        · rw [hStep6, mem_supportAnsAt_query_bind] at hst2
          obtain ⟨ans2, hShort2, hst2'⟩ := hst2
          obtain ⟨_, _, hr2_2, _, hm4f_2, hm4_2, ht_2, hcard_2, hmem_2⟩ := hPostAns2 ans2 hShort2
          obtain ⟨hplen2, hf1_2, hf2_2⟩ := hShortFits ans2 hShort2
          have htLim2 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
              Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length + 2 +
              (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans2⟩ :
              Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
          dsimp only at hst2'
          simp only [hf1_2, hf2_2, htLim2, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hst2'
          subst hst2'
          exact (tail_halts_and_eval S (p := pTwoQuery) (base := 7) (maxTime := f + 16) (Q := Q)
            (Sp := 2 * nAns + 36) (n := nAns) (ans := ans2) (fuel := f + 9) hw.1
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2_2 hm4f_2 hm4_2
            (by dsimp only at ht_1 ht_2 ⊢; omega) (by dsimp only; omega)
            (by dsimp only at hcard_1 hcard_2 ⊢; omega) hmem_2 (by omega)).2.1 _
    · unfold eqOnAnsAt evalOracleRAM twoQueryKeyIndAdv twoQueryKeyIndAdvComp
      have hLoadUnit : ramRunPhase (spec := keyIndSpec S) w RAMMacros.none pTwoQuery (f + 16)
          (RAMSnapshot.empty 8) (BitCodec.encode ()) =
          ramRunWithin (spec := keyIndSpec S) w RAMMacros.none pTwoQuery (f + 16) (f + 16) c₀ := by
        simp [ramRunPhase, BitCodec.encode, hLoad]
      rw [hLoadUnit, show f + 16 = (f + 11) + 5 by omega, hRun5]
      change simulateQ (restrictAnsLe nAns) ((ramStepWithin w RAMMacros.none ((f + 11) + 5) pTwoQuery c₅ >>= _) >>= _) = _
      rw [show (f + 11) + 5 = f + 16 by omega, hStep5, bind_assoc, bind_assoc,
        simulateQ_restrictAnsLe_query_bind, simulateQ_restrictAnsLe_query_bind]
      refine bind_congr fun ⟨ans1, hShort1⟩ => ?_
      obtain ⟨hr0_1, hr1_1, hr2_1, hm2_1, _, _, ht_1, hcard_1, hmem_1⟩ := hPostAns1 ans1 hShort1
      obtain ⟨hplen1, hf1_1, hf2_1⟩ := hShortFits ans1 hShort1
      have htLim1 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
      dsimp only
      simp only [hf1_1, hf2_1, htLim1, and_self, ↓reduceIte, pure_bind]
      obtain ⟨_, hPostAns2, hStep6⟩ :=
        query_revealDh_step S (p := pTwoQuery) (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36)
          (n := nAns) (qpc := 6) hw.1 hnFit rfl rfl hr0_1 hr1_1 hr2_1 hm2_1
          (by dsimp only at ht_1 ⊢; omega) (by dsimp only; omega)
          (by dsimp only at hcard_1 ⊢; omega) hmem_1
      change simulateQ (restrictAnsLe nAns) ((ramStepWithin w RAMMacros.none (f + 16) pTwoQuery _ >>= _) >>= _) = _
      rw [hStep6, bind_assoc, bind_assoc,
        simulateQ_restrictAnsLe_query_bind, simulateQ_restrictAnsLe_query_bind]
      refine bind_congr fun ⟨ans2, hShort2⟩ => ?_
      obtain ⟨_, _, hr2_2, _, hm4f_2, hm4_2, ht_2, hcard_2, hmem_2⟩ := hPostAns2 ans2 hShort2
      obtain ⟨hplen2, hf1_2, hf2_2⟩ := hShortFits ans2 hShort2
      have htLim2 : c₅.time + 2 + (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans1⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length + 2 +
          (packBits w (BitCodec.encode (⟨KeyIndQuery.revealDhSecrets, ans2⟩ :
          Σ q : (keyIndSpec S).Domain, (keyIndSpec S).Range q))).length ≤ f + 16 := by omega
      obtain ⟨_, _, cFinal, hTailEval⟩ := tail_halts_and_eval S (p := pTwoQuery) (base := 7)
        (maxTime := f + 16) (Q := Q) (Sp := 2 * nAns + 36) (n := nAns) (ans := ans2) (fuel := f + 9)
        hw.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hr2_2 hm4f_2 hm4_2
        (by dsimp only at ht_1 ht_2 ⊢; omega) (by dsimp only; omega)
        (by dsimp only at hcard_1 hcard_2 ⊢; omega) hmem_2 (by omega)
      dsimp only
      simp only [hf1_2, hf2_2, htLim2, and_self, ↓reduceIte, pure_bind]
      rw [hTailEval]
      simp [BitCodec.decode]
  · unfold twoQueryKeyIndAdv twoQueryKeyIndAdvComp
    rw [allQueriesFit_query_bind]
    refine ⟨by rw [encode_revealDhSecrets_eq]; exact hnMin, fun _ => ?_⟩
    rw [allQueriesFit_query_bind]
    exact ⟨by rw [encode_revealDhSecrets_eq]; exact hnMin, fun _ => trivial⟩

/-- **2-Query `GameAdvRAMWithin` Witness (`nAns = n`).** -/
theorem twoQueryKeyIndAdv_gameAdvRAMWithin (S : Setup) {w n T Q D : ℕ}
    (hw : RAMWordWindow w) (hnMin : 10 ≤ n) (hnFit : n + 20 < 2 ^ (w - 4))
    (hT : 2 * n + 48 ≤ T) (hQ : 2 ≤ Q) (hD : 512 ≤ D) :
    GameAdvRAMWithin (keyIndSpec S) w n T Q D (twoQueryKeyIndAdv S).run :=
  twoQueryKeyIndAdv_gameAdvRAMWithinAns S hw hnMin hnFit hT hQ hD

/-! ## 3. Nontriviality (`InSec* ≤ 1`, never `⊤`) across all 4 Abstract Headlines -/

theorem evalDist_true_le_one (oa : ProbComp Bool) : 𝒟[oa] {true} ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ _)).trans (evalDist_apply_univ_le_one oa)

theorem evalDist_boolBias_le_one (oa : ProbComp Bool) : 𝒟[oa].boolBias ≤ 1 :=
  (ENNReal.absDiff_le_add _ _).trans <| by
    rw [MeasureTheory.Measure.apply_true_add_apply_false]
    exact evalDist_apply_univ_le_one oa

theorem evalDist_boolDist_le_one (oa₁ oa₂ : ProbComp Bool) : 𝒟[oa₁].boolDist 𝒟[oa₂] ≤ 1 := by
  have h1 := evalDist_true_le_one oa₁
  have h2 := evalDist_true_le_one oa₂
  change ENNReal.absDiff (𝒟[oa₁] {true}) (𝒟[oa₂] {true}) ≤ 1
  rcases le_total (𝒟[oa₁] {true}) (𝒟[oa₂] {true}) with hab | hba
  · simp [ENNReal.absDiff, tsub_eq_zero_of_le hab, tsub_le_self.trans h2]
  · simp [ENNReal.absDiff, tsub_eq_zero_of_le hba, tsub_le_self.trans h1]

theorem inSecGapSig_le_one (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) :
    InSecGapSig P w T D q_sig q_ddh q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem inSecGapDh_le_one (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) :
    InSecGapDh P w T D q_ddh q_sig q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem inSecKemShCr_le_one (P : Primitives) (w T D q_prim : ℕ) :
    InSecKemShCr P w T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem inSecPrfCk_le_one (P : Primitives) (w T D q_prim : ℕ) :
    InSecPrfCk P w T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecPrfMsgKeys_le_one (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecPrfMsgKeys P w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecAeadCpa_le_one (P : Primitives) (w n T D q_prim : ℕ) :
    InSecAeadCpa P w n T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecPrfHmac_le_one (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecPrfHmac P w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

section SessionAndMPrimLeOne

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

theorem inSecCka_le_one (sP : SessPrimBundle ℓ Pt) (qep w T D q_cka q_prim : ℕ) :
    InSecCka ℓ Pt sP qep w T D q_cka q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecPrng_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_prng q_prim : ℕ) :
    InSecPrng ℓ Pt sP w T D q_prng q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecChainPrg_le_one (sP : SessPrimBundle ℓ Pt) (nSlots w T D q_prim : ℕ) :
    InSecChainPrg ℓ Pt sP nSlots w T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _

theorem inSecSaltPrf_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_prf q_prim : ℕ) :
    InSecSaltPrf ℓ Pt sP w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecMultiWireOtcca_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_otcca q_prim : ℕ) :
    InSecMultiWireOtcca ℓ Pt sP w T D q_otcca q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecRootPrg_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ) :
    InSecRootPrg ℓ Pt sP w T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _

theorem inSecExtractPrf_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_prf q_prim : ℕ) :
    InSecExtractPrf ℓ Pt sP w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecExpandPrg_le_one (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ) :
    InSecExpandPrg ℓ Pt sP w T D q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _

theorem inSecKeyInd1KeyRealMPrim_le_one (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) :
    InSecKeyInd1KeyRealMPrim ℓ Pt S MP w n_ki T D b q_mprim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecGapSigMPrim_le_one (MP : ModelPrimBundle ℓ Pt)
    (w T D q_sig q_ddh q_prim q_sess : ℕ) :
    InSecGapSigMPrim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem inSecGapDhMPrim_le_one (MP : ModelPrimBundle ℓ Pt)
    (w T D q_ddh q_sig q_prim q_sess : ℕ) :
    InSecGapDhMPrim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem inSecKemShCrMPrim_le_one (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prim q_sess : ℕ) :
    InSecKemShCrMPrim ℓ Pt MP w T D q_prim q_sess ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_true_le_one _

theorem evalSessMPrimInSecs_le_one (MP : ModelPrimBundle ℓ Pt)
    (qep q w T D q_mprim : ℕ) :
    let E := evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim
    E.cka ≤ 1 ∧ E.prng ≤ 1 ∧ E.chainPrg ≤ 1 ∧ E.saltPrf ≤ 1 ∧
      E.multiWireOtcca ≤ 1 ∧ E.rootPrg ≤ 1 ∧ E.extractPrf ≤ 1 ∧ E.expandPrg ≤ 1 :=
  ⟨iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _,
   iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _,
   iSup_le fun _ => iSup_le fun _ => evalDist_boolDist_le_one _ _⟩

end SessionAndMPrimLeOne

/-! ## 4. Inhabitedness of Every `InSec*` Adversary Class (`16 ≤ T`, `256 ≤ D`) -/

/-- Universal 5-instruction zero-query native word-RAM program emitting `m` `false` bits. -/
def pConstZeroBits (m : ℕ) : RAMProgram 2 :=
  [.const 0 0, .const 1 0, .store 0 1, .const 1 m, .halt 0 1]

private theorem unpackWords_zero_mem0 {w m : ℕ} (hw : 64 ≤ w) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (mem : ℕ → ℕ) (h0 : mem 0 = 0) :
    unpackWords w mem 0 m = List.replicate m false := by
  have hwf : wordsFor w m = 1 := wordsFor_eq_one hw hm1 (by omega)
  unfold unpackWords
  rw [hwf, show List.range 1 = [0] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, h0]
  apply List.ext_getElem
  · simp [wordBits]; omega
  · intro i _ _
    rw [List.getElem_take, List.getElem_replicate]
    simp [wordBits]

private theorem pConstZeroBits_bits_le {m : ℕ} (hm : m ≤ 4) :
    ramProgramBits (pConstZeroBits m) ≤ 96 := by
  rcases m with _ | _ | _ | _ | _ | m
  · simp [pConstZeroBits, ramProgramBits, ramInstrBits, natFieldBits, natToBits]
  · simp [pConstZeroBits, ramProgramBits, ramInstrBits, natFieldBits, natToBits]
  · simp [pConstZeroBits, ramProgramBits, ramInstrBits, natFieldBits, natToBits]
  · simp [pConstZeroBits, ramProgramBits, ramInstrBits, natFieldBits, natToBits]
  · simp [pConstZeroBits, ramProgramBits, ramInstrBits, natFieldBits, natToBits]
  · omega

/-- Explicit final configuration reached by `pConstZeroBits m` from `snap` on `bs`. -/
def cfgConstZero (w m : ℕ) (snap : RAMSnapshot 2) (bs : List Bool) : RAMCfg 2 :=
  let ws := packBits w bs
  let mem0 := writeWords snap.data.mem 0 (bs.length :: ws)
  let regs4 := Function.update (Function.update snap.data.regs 0 0) 1 m
  let mem2 := Function.update mem0 0 0
  let touched0 := snap.touched ∪ Finset.range (ws.length + 1)
  { pc := 4
    data := ⟨regs4, mem2⟩
    time := 6
    queries := 0
    touched := insert 0 touched0 ∪ Finset.Ico 0 1 }

/-- Explicit final snapshot reached by `pConstZeroBits m` from `snap` on `bs`. -/
def snapConstZero (w m : ℕ) (snap : RAMSnapshot 2) (bs : List Bool) : RAMSnapshot 2 :=
  let c := cfgConstZero w m snap bs
  ⟨c.data, c.touched⟩

private theorem pConstZeroBits_phase {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T Q Sp m : ℕ} {ansBudget : W.Domain → ℕ} {post : List Bool → RAMSnapshot 2 → Prop}
    (hw : 64 ≤ w) (hnFit : n_in + 4 < 2 ^ (w - 4)) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hT : 8 ≤ T) (snap : RAMSnapshot 2) (bs : List Bool) (hbs : bs.length ≤ n_in)
    (hSp : snap.touched.card + n_in + 4 ≤ Sp)
    (hSnapMem : ∀ a ∈ snap.touched, a < 2 ^ (w - 4))
    (hPost : post (List.replicate m false) (snapConstZero w m snap bs)) :
    (∀ a ∈ (snapConstZero w m snap bs).touched, a < 2 ^ (w - 4)) ∧
      (snapConstZero w m snap bs).touched.card ≤ snap.touched.card + n_in + 4 ∧
      RAMPhaseHaltsStepAt W w (pConstZeroBits m) T Q Sp ansBudget
        (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) post snap bs ∧
      ramRunPhase (spec := W) w RAMMacros.none (pConstZeroBits m) T snap bs =
        pure (some (List.replicate m false, cfgConstZero w m snap bs)) ∧
      evalRAMPhase (spec := W) w RAMMacros.none (pConstZeroBits m) T snap bs =
        pure (List.replicate m false, snapConstZero w m snap bs) := by
  obtain ⟨f, rfl⟩ : ∃ f, T = f + 6 := ⟨T - 6, by omega⟩
  have hwfM : wordsFor w m = 1 := wordsFor_eq_one hw hm1 (by omega)
  set ws := packBits w bs
  have hwsLe : ws.length ≤ n_in + 1 :=
    (packBits_length_le w bs).trans ((wordsFor_le_succ (by omega)).trans (by omega))
  have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
  have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
  have hbM := bank0_fits_of_le hw (show m ≤ 2 ^ 22 by omega)
  have hfBs : Fits w bs.length := fits_of_bank0 (by omega)
  have hfWs : Fits w (ws.length + 1) := fits_of_bank0 (by omega)
  let c₀ : RAMCfg 2 :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: ws)⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range (ws.length + 1) }
  have hLoad : ramLoad w snap bs = some c₀ := by
    simp [ramLoad, hfBs, hfWs, c₀, ws]
  let c₁ : RAMCfg 2 := { c₀ with pc := 1, data := c₀.data.set 0 0, time := 1 }
  let c₂ : RAMCfg 2 := { c₁ with pc := 2, data := c₁.data.set 1 0, time := 2 }
  let c₃ : RAMCfg 2 :=
    { c₂ with pc := 3, data := ⟨c₂.data.regs, Function.update c₂.data.mem 0 0⟩,
              time := 3, touched := insert 0 c₂.touched }
  let c₄ : RAMCfg 2 := { c₃ with pc := 4, data := c₃.data.set 1 m, time := 4 }
  let c₅ : RAMCfg 2 := cfgConstZero w m snap bs
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₀ =
      pure (.next c₁) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₀, hb0.2, ramInstrPreCost, c₁]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₁ =
      pure (.next c₂) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₁, hb0.2, ramInstrPreCost, c₂]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₂ =
      pure (.next c₃) := by
    have hr0 : c₂.data.regs 0 = 0 := by simp [c₂, c₁, RAMData.set]
    have hr1 : c₂.data.regs 1 = 0 := by simp [c₂, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c₂.pc = 2 from rfl, pConstZeroBits, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₂.time = 2 from rfl,
      show 2 + 1 ≤ f + 6 by omega, ↓reduceIte, hr0, hr1, pure_bind, c₃]
  have hs3' : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₃ =
      pure (.next c₄) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₃, hbM.2, ramInstrPreCost, c₄]
  have hc5_eq : c₅ = { c₄ with time := 6, touched := c₄.touched ∪ Finset.Ico 0 1 } := by
    dsimp only [c₅, cfgConstZero, c₄, c₃, c₂, c₁, c₀, ws, RAMData.set]
    congr 1
    congr 1
    funext r
    rcases r with ⟨i, hi⟩
    rcases i with _ | _ | i <;> try omega
    · simp
    · simp
  have hs4 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₄ =
      pure (.halt (List.replicate m false) c₅) := by
    have hr0 : c₄.data.regs 0 = 0 := by simp [c₄, c₃, c₂, c₁, RAMData.set]
    have hr1 : c₄.data.regs 1 = m := by simp [c₄, RAMData.set]
    have hunp : unpackWords w c₄.data.mem 0 m = List.replicate m false :=
      unpackWords_zero_mem0 hw hm1 hm4 c₄.data.mem (by simp [c₄, c₃, RAMData.set])
    rw [hc5_eq]
    unfold ramStepWithin ramStep
    simp only [show c₄.pc = 4 from rfl, pConstZeroBits, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₄.time = 4 from rfl, hr0, hr1, hwfM,
      show 4 + (1 + 1) ≤ f + 6 by omega, ↓reduceIte, show Fits w (0 + 1) from hb1.2, hunp,
      pure_bind]
  have hm0 : ∀ a ∈ c₀.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact hSnapMem a ha1
    · simp only [Finset.mem_range] at ha2; omega
  have hm3 : ∀ a ∈ c₃.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb0.1
    · exact hm0 a ha'
  have hm5 : ∀ a ∈ c₅.touched, a < 2 ^ (w - 4) := by
    rw [hc5_eq]; intro a ha; rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact hm3 a ha1
    · simp only [Finset.mem_Ico] at ha2; have : a = 0 := by omega
      subst a; exact hb0.1
  have hcard0 : c₀.touched.card ≤ snap.touched.card + ws.length + 1 := by
    have u := Finset.card_union_le snap.touched (Finset.range (ws.length + 1))
    have r : (Finset.range (ws.length + 1)).card = ws.length + 1 := Finset.card_range _
    dsimp only [c₀]; omega
  have hcard3 : c₃.touched.card ≤ snap.touched.card + n_in + 3 := by
    have h := card_insert_le 0 c₀.touched
    change (insert 0 c₀.touched).card ≤ _
    omega
  have hcard5 : c₅.touched.card ≤ snap.touched.card + n_in + 4 := by
    rw [hc5_eq]
    have u := Finset.card_union_le c₃.touched (Finset.Ico 0 1)
    have cI : (Finset.Ico 0 1).card = 1 := by simp
    dsimp only [c₄]
    omega
  have hh4 : ramRunHaltsAt W w (pConstZeroBits m) (f + 6) Q Sp ansBudget
      (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) post (f + 2) c₄ :=
    det_halt_halts hs4 (by dsimp only [c₄]; omega) (Nat.zero_le _)
      (by dsimp only [c₄]; omega) hm3
      (by simp [ramQueryPreOK, pConstZeroBits, c₄])
      (by show 6 ≤ f + 6; omega) (Nat.zero_le _) (by omega) hm5 hPost
  have hh3 := det_step_halts hs3' (by dsimp only [c₃]; omega) (Nat.zero_le _) (by omega) hm3
    (by simp [ramQueryPreOK, pConstZeroBits, c₃]) hh4
  have hh2 := det_step_halts hs2 (by dsimp only [c₂]; omega) (Nat.zero_le _)
    (by change c₀.touched.card ≤ Sp; omega) hm0
    (by simp [ramQueryPreOK, pConstZeroBits, c₂]) hh3
  have hh1 := det_step_halts hs1 (by dsimp only [c₁]; omega) (Nat.zero_le _)
    (by change c₀.touched.card ≤ Sp; omega) hm0
    (by simp [ramQueryPreOK, pConstZeroBits, c₁]) hh2
  have hh0 := det_step_halts hs0 (by dsimp only [c₀]; omega) (Nat.zero_le _) (by omega) hm0
    (by simp [ramQueryPreOK, pConstZeroBits, c₀]) hh1
  have hRun : ramRunWithin (spec := W) w RAMMacros.none (pConstZeroBits m) (f + 6) (f + 6) c₀ =
      pure (some (List.replicate m false, c₅)) := by
    simp only [ramRunWithin, hs0, hs1, hs2, hs3', hs4, pure_bind]
  have hPhase : ramRunPhase (spec := W) w RAMMacros.none (pConstZeroBits m) (f + 6) snap bs =
      pure (some (List.replicate m false, c₅)) := by
    simp [ramRunPhase, hLoad, hRun]
  refine ⟨hm5, hcard5, ⟨c₀, hLoad, hh0⟩, hPhase, ?_⟩
  simp [evalRAMPhase, hPhase, snapConstZero, c₅]

private theorem ramRunHaltsAt_mono_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime Q Sp : ℕ} {ansBudget : W.Domain → ℕ} {p : RAMProgram r}
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hImp : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₁ post fuel c →
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₂ post fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨ht, hq, hs, hm, hpre, hst⟩ =>
      ⟨ht, hq, hs, hImp _ hm, by
        unfold ramQueryPreOK at hpre ⊢
        split at hpre
        · exact ⟨hpre.1, hpre.2.1, hImp _ hpre.2.2⟩
        · exact trivial,
       fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact False.elim h
        | next c' => exact ramRunHaltsAt_mono_memOK hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, hImp _ h.2.2.2.1, h.2.2.2.2⟩⟩

private theorem ramPhaseHaltsStepAt_mono_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q Sp : ℕ} {ansBudget : W.Domain → ℕ} {p : RAMProgram r}
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hImp : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T Q Sp ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt W w p T Q Sp ansBudget memOK₂ post snap bs := by
  obtain ⟨c₀, hL, hR⟩ := h
  exact ⟨c₀, hL, ramRunHaltsAt_mono_memOK hImp hR⟩

/-- Generic inhabitedness builder for 1-stage `TargetRAMWithin`. -/
theorem targetRAMWithin_constZero {ι : Type} (W : OracleSpec ι) {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T Q D m : ℕ} (ansBudget : W.Domain → ℕ) (dOut : Out)
    (hw : 64 ≤ w) (hnFit : n_in + 4 < 2 ^ (w - 4)) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hDec : BitCodec.decode (α := Out) (List.replicate m false) = some (dOut, []))
    (hBits : 96 + (BitCodec.encode dOut).length ≤ D) (hT : 8 ≤ T) :
    TargetRAMWithin W w n_in ansBudget T Q D (fun _ : In => pure dOut) := by
  refine ⟨n_in + 4, 2, pConstZeroBits m, dOut, ?_, fun x hx => ?_⟩
  · have := pConstZeroBits_bits_le hm4; omega
  · obtain ⟨_, _, hHalts, hPhase, _⟩ :=
      pConstZeroBits_phase W (ansBudget := ansBudget) (Q := Q) (Sp := n_in + 4)
        (post := fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
        hw hnFit hm1 hm4 hT (RAMSnapshot.empty 2) (BitCodec.encode x) hx
        (by simp [RAMSnapshot.empty]) (by simp [RAMSnapshot.empty])
        ⟨dOut, [], hDec⟩
    refine ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hHalts, ?_⟩
    unfold eqOnAnsAt evalOracleRAM
    simp [hPhase, hDec]

private theorem pConstZeroBits_eval {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T m : ℕ} (hw : 64 ≤ w) (hnFit : n_in + 4 < 2 ^ (w - 4)) (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hT : 8 ≤ T) (snap : RAMSnapshot 2) (bs : List Bool) (hbs : bs.length ≤ n_in) :
    evalRAMPhase (spec := W) w RAMMacros.none (pConstZeroBits m) T snap bs =
      pure (List.replicate m false, snapConstZero w m snap bs) := by
  obtain ⟨f, rfl⟩ : ∃ f, T = f + 6 := ⟨T - 6, by omega⟩
  have hwfM : wordsFor w m = 1 := wordsFor_eq_one hw hm1 (by omega)
  set ws := packBits w bs
  have hwsLe : ws.length ≤ n_in + 1 :=
    (packBits_length_le w bs).trans ((wordsFor_le_succ (by omega)).trans (by omega))
  have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
  have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
  have hbM := bank0_fits_of_le hw (show m ≤ 2 ^ 22 by omega)
  have hfBs : Fits w bs.length := fits_of_bank0 (by omega)
  have hfWs : Fits w (ws.length + 1) := fits_of_bank0 (by omega)
  let c₀ : RAMCfg 2 :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: ws)⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range (ws.length + 1) }
  have hLoad : ramLoad w snap bs = some c₀ := by simp [ramLoad, hfBs, hfWs, c₀, ws]
  let c₁ : RAMCfg 2 := { c₀ with pc := 1, data := c₀.data.set 0 0, time := 1 }
  let c₂ : RAMCfg 2 := { c₁ with pc := 2, data := c₁.data.set 1 0, time := 2 }
  let c₃ : RAMCfg 2 :=
    { c₂ with pc := 3, data := ⟨c₂.data.regs, Function.update c₂.data.mem 0 0⟩,
              time := 3, touched := insert 0 c₂.touched }
  let c₄ : RAMCfg 2 := { c₃ with pc := 4, data := c₃.data.set 1 m, time := 4 }
  let c₅ : RAMCfg 2 := cfgConstZero w m snap bs
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₀ =
      pure (.next c₁) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₀, hb0.2, ramInstrPreCost, c₁]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₁ =
      pure (.next c₂) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₁, hb0.2, ramInstrPreCost, c₂]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₂ =
      pure (.next c₃) := by
    have hr0 : c₂.data.regs 0 = 0 := by simp [c₂, c₁, RAMData.set]
    have hr1 : c₂.data.regs 1 = 0 := by simp [c₂, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c₂.pc = 2 from rfl, pConstZeroBits, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₂.time = 2 from rfl,
      show 2 + 1 ≤ f + 6 by omega, ↓reduceIte, hr0, hr1, pure_bind, c₃]
  have hs3 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₃ =
      pure (.next c₄) := by
    simp [ramStepWithin, ramStep, pConstZeroBits, c₃, hbM.2, ramInstrPreCost, c₄]
  have hc5_eq : c₅ = { c₄ with time := 6, touched := c₄.touched ∪ Finset.Ico 0 1 } := by
    dsimp only [c₅, cfgConstZero, c₄, c₃, c₂, c₁, c₀, ws, RAMData.set]
    congr 1
    congr 1
    funext r
    rcases r with ⟨i, hi⟩
    rcases i with _ | _ | i <;> try omega
    · simp
    · simp
  have hs4 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) (pConstZeroBits m) c₄ =
      pure (.halt (List.replicate m false) c₅) := by
    have hr0 : c₄.data.regs 0 = 0 := by simp [c₄, c₃, c₂, c₁, RAMData.set]
    have hr1 : c₄.data.regs 1 = m := by simp [c₄, RAMData.set]
    have hunp : unpackWords w c₄.data.mem 0 m = List.replicate m false :=
      unpackWords_zero_mem0 hw hm1 hm4 c₄.data.mem (by simp [c₄, c₃, RAMData.set])
    rw [hc5_eq]
    unfold ramStepWithin ramStep
    simp only [show c₄.pc = 4 from rfl, pConstZeroBits, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₄.time = 4 from rfl, hr0, hr1, hwfM,
      show 4 + (1 + 1) ≤ f + 6 by omega, ↓reduceIte, show Fits w (0 + 1) from hb1.2, hunp,
      pure_bind]
  have hRun : ramRunWithin (spec := W) w RAMMacros.none (pConstZeroBits m) (f + 6) (f + 6) c₀ =
      pure (some (List.replicate m false, c₅)) := by
    simp only [ramRunWithin, hs0, hs1, hs2, hs3, hs4, pure_bind]
  simp [evalRAMPhase, ramRunPhase, hLoad, hRun, snapConstZero, c₅]

/-- Generic inhabitedness builder for 2-stage `TargetRAMWithin2`. -/
theorem targetRAMWithin2_constZero {ι : Type} (W : OracleSpec ι) {In₁ Ch In₂ Out : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in₁ n_in₂ T Q D m₁ m₂ : ℕ} (ansBudget : W.Domain → ℕ) (dCh : Ch) (dOut : Out)
    (hw : 64 ≤ w) (hnFit : n_in₁ + n_in₂ + 8 < 2 ^ (w - 4))
    (hm1₁ : 1 ≤ m₁) (hm4₁ : m₁ ≤ 4) (hm1₂ : 1 ≤ m₂) (hm4₂ : m₂ ≤ 4)
    (hDec₁ : BitCodec.decode (α := Ch) (List.replicate m₁ false) = some (dCh, []))
    (hDec₂ : BitCodec.decode (α := Out) (List.replicate m₂ false) = some (dOut, []))
    (hBits : 192 + (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ D)
    (hT : 16 ≤ T) :
    TargetRAMWithin2 W w n_in₁ n_in₂ ansBudget T Q D
      (fun x₁ : In₁ =>
        pure (dCh, snapConstZero w m₁ (RAMSnapshot.empty 2) (BitCodec.encode x₁)))
      (fun (_ : RAMSnapshot 2) (_ : In₂) => pure dOut) := by
  refine ⟨2, pConstZeroBits m₁, pConstZeroBits m₂, dCh, dOut, id, 8, 8, n_in₁ + n_in₂ + 8,
    by omega, ?_, ?_, ?_⟩
  · have b1 := pConstZeroBits_bits_le hm4₁
    have b2 := pConstZeroBits_bits_le hm4₂
    omega
  · intro x₁ hx₁
    have hStage2 : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
        RAMPhaseHaltsStepAt W w (pConstZeroBits m₂) 8 Q (n_in₁ + n_in₂ + 8) ansBudget
          (fun _ => True)
          (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
          (snapConstZero w m₁ (RAMSnapshot.empty 2) (BitCodec.encode x₁))
          (BitCodec.encode x₂) := by
      intro x₂ hx₂
      obtain ⟨hMem₁, hCard₁, _, _, _⟩ :=
        pConstZeroBits_phase W (ansBudget := ansBudget) (Q := Q) (Sp := n_in₁ + 4)
          (post := fun _ _ => True)
          hw (by omega) hm1₁ hm4₁ le_rfl (RAMSnapshot.empty 2) (BitCodec.encode x₁) hx₁
          (by simp [RAMSnapshot.empty]) (by simp [RAMSnapshot.empty]) trivial
      obtain ⟨_, _, hH₂, _, _⟩ :=
        pConstZeroBits_phase W (ansBudget := ansBudget) (Q := Q) (Sp := n_in₁ + n_in₂ + 8)
          (post := fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
          hw (by omega) hm1₂ hm4₂ le_rfl
          (snapConstZero w m₁ (RAMSnapshot.empty 2) (BitCodec.encode x₁))
          (BitCodec.encode x₂) hx₂
          (by simp only [RAMSnapshot.empty, Finset.card_empty] at hCard₁ ⊢; omega)
          hMem₁ ⟨dOut, [], hDec₂⟩
      exact ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hH₂
    obtain ⟨_, _, hH₁, _, hEval₁⟩ :=
      pConstZeroBits_phase W (ansBudget := ansBudget) (Q := Q) (Sp := n_in₁ + n_in₂ + 8)
        (post := fun out σ =>
          (∃ c rem, BitCodec.decode (α := Ch) out = some (c, rem)) ∧
          ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
            RAMPhaseHaltsStepAt W w (pConstZeroBits m₂) 8 Q (n_in₁ + n_in₂ + 8) ansBudget
              (fun _ => True)
              (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
              σ (BitCodec.encode x₂))
        hw (by omega) hm1₁ hm4₁ le_rfl (RAMSnapshot.empty 2) (BitCodec.encode x₁) hx₁
        (by simp [RAMSnapshot.empty]; omega) (by simp [RAMSnapshot.empty])
        ⟨⟨dCh, [], hDec₁⟩, hStage2⟩
    refine ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hH₁, ?_⟩
    unfold eqOnAnsAt
    simp [hEval₁, decodeOrDefault, hDec₁]
  · intro st x₂ hx₂
    have hEval₂ := pConstZeroBits_eval W hw (by omega) hm1₂ hm4₂ (T := 8) le_rfl st
      (BitCodec.encode x₂) hx₂
    unfold eqOnAnsAt
    simp [hEval₂, decodeOrDefault, hDec₂]

/-- Generic inhabitedness of `RAMComputesWithinCanonWhere` at any `2 ^ (w - 4) ≤ addrBound`,
any `qBufOK`, and any `ansBudget` (since `pConstZeroBits 1` contains zero `.query` instructions). -/
theorem ramComputesWithinCanonWhere_constFalse {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w T Q D : ℕ} (qBufOK : ℕ → List Bool → Prop) (ansBudget : G.Domain → ℕ)
    (hw : 64 ≤ w) (hBank : 2 ^ (w - 4) ≤ addrBound) (hT : 8 ≤ T) (hD : 128 ≤ D) :
    ∃ Sp, RAMComputesWithinCanonWhere G w (fun touched => ∀ a ∈ touched, a < addrBound) qBufOK
      (fun () => pure false) 0 ansBudget T Q Sp D := by
  refine ⟨4, 2, pConstZeroBits 1, false, ?_, fun () _ => ?_⟩
  · have := pConstZeroBits_bits_le (m := 1) (by decide)
    have hf : (BitCodec.encode false).length = 1 := rfl
    omega
  · have h4 : 0 + 4 < 2 ^ (w - 4) := (bank0_fits_of_le hw (by decide : 4 ≤ 2 ^ 22)).1
    obtain ⟨_, _, hHalts, hPhase, _⟩ :=
      pConstZeroBits_phase G (n_in := 0) (ansBudget := ansBudget) (Q := Q) (Sp := 4) (m := 1)
        (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        hw h4 (by decide) (by decide) hT (RAMSnapshot.empty 2) [] (by simp)
        (by simp [RAMSnapshot.empty]) (by simp [RAMSnapshot.empty]) ⟨false, [], rfl⟩
    have hnoq : ∀ (pc : ℕ) ptr len out outLen,
        (pConstZeroBits 1)[pc]? ≠ some (RAMInstr.query ptr len out outLen) := by
      intro pc ptr len out outLen
      rcases pc with _ | _ | _ | _ | _ | pc <;> simp [pConstZeroBits]
    refine ⟨ramPhaseHaltsStepAt_mono_memOK
      (fun _ hm a ha => lt_of_lt_of_le (hm a ha) hBank) hHalts,
      fun c₀ _ => ramCanonQueriesWhere_of_noQuery G w qBufOK (pConstZeroBits 1) hnoq T ansBudget T c₀,
      ?_⟩
    unfold eqOnAnsAt evalOracleRAM
    simp [BitCodec.encode, BitCodec.decode, hPhase]

/-- Generic inhabitedness of `GameAdvRAMWithinAt` at any `2 ^ (w - 4) ≤ addrBound` and any
`(n, ansBudget)` (no upper cap on `n` or `ansBudget`). -/
theorem gameAdvRAMWithinAt_constFalse {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w n T Q D : ℕ} (ansBudget : G.Domain → ℕ) (hw : 64 ≤ w)
    (hBank : 2 ^ (w - 4) ≤ addrBound) (hT : 8 ≤ T) (hD : 128 ≤ D) :
    GameAdvRAMWithinAt G addrBound w n ansBudget T Q D (pure false) :=
  ⟨ramComputesWithinCanonWhere_constFalse G _ ansBudget hw hBank hT hD,
   by simp [AllQueriesFit]⟩

/-- Inhabitedness of all 7 L1 PQXDH primitive adversary classes plus the `keyIndSpec` class. -/
theorem l1_inSec_classes_inhabited (S : Setup) (b : QueryBudget) {w n T D : ℕ}
    (hw : RAMWordWindow w) (hnFit : n + 2 ^ 16 + 8 < 2 ^ (w - 4)) (hT : 16 ≤ T) (hD : 256 ≤ D)
    (q_sig q_ddh q_prim q_prf : ℕ) :
    (∃ A : GapSigEufCmaAdv,
      (A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w T D A) ∧
    (∃ A : GapDhWithSignAdv,
      (A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w T D A) ∧
    (∃ A : KemShCrAdv, (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ KemShCrNativeRAMWithin w T D A) ∧
    (∃ A : PrfCkAdv, (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ PrfCkNativeRAMWithin w T D A) ∧
    (∃ A : PrfMsgKeysAdv,
      (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧ PrfMsgKeysNativeRAMWithin w T D A) ∧
    (∃ A : AeadIndCpaAdv, (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ AeadCpaNativeRAMWithin w n T D A) ∧
    (∃ A : PrfHmacAdv,
      (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧ PrfHmacNativeRAMWithin w T D A) ∧
    (∃ B : BoundedAdv (KeyIndAdversary S) b,
      GameAdvRAMWithinAt (keyIndSpec S) (4 * 2 ^ (w - 4)) w n (fun _ => n) T b.q_total D B.1.run) := by
  have hDec1B : BitCodec.decode (α := Bytes) (List.replicate 1 false) = some ([], []) := rfl
  have hDec2BB : BitCodec.decode (α := Bytes × Bytes) (List.replicate 2 false) =
      some (([], []), []) := rfl
  have hDec3BBB : BitCodec.decode (α := Bytes × Bytes × Bytes) (List.replicate 3 false) =
      some (([], [], []), []) := rfl
  have hEnc1B : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
  have hEnc2BB : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := rfl
  have hEnc3BBB : (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))).length = 3 := rfl
  have hDec1Bool : BitCodec.decode (α := Bool) (List.replicate 1 false) = some (false, []) := rfl
  have hMinFit : 2 * ramWireMin + 8 < 2 ^ (w - 4) := by
    unfold ramWireMin
    exact (bank0_fits_of_le hw.1 (by decide : 2 * 2 ^ 16 + 8 ≤ 2 ^ 22)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => pure ([], []), 0, 0, 0⟩,
      ⟨⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => pure ([], []), ?_, fun _ _ => by simp⟩
    exact targetRAMWithin_constZero (primSpec + sigAndDdhSpec) _ ([], [])
      hw.1 (by omega) (by decide) (by decide) hDec2BB (by omega) (by omega)
  · refine ⟨⟨fun _ _ => pure [], 0, 0, 0⟩,
      ⟨⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => pure [], ?_, fun _ _ _ => by simp⟩
    exact targetRAMWithin_constZero (primSpec + sigAndDdhSpec) _ ([] : Bytes)
      hw.1 (by omega) (by decide) (by decide) hDec1B (by omega) (by omega)
  · refine ⟨⟨RAMSnapshot 2,
      fun pk sk => pure ([], snapConstZero w 1 (RAMSnapshot.empty 2) (BitCodec.encode (pk, sk))),
      fun _ _ _ => pure [], 0⟩,
      ⟨⟨fun _ _ => by simp, fun _ _ _ => by simp⟩, Nat.zero_le _⟩,
      fun ps => pure ([], snapConstZero w 1 (RAMSnapshot.empty 2) (BitCodec.encode ps)),
      fun _ _ => pure [], ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    exact targetRAMWithin2_constZero primSpec _ ([] : Bytes) ([] : Bytes)
      hw.1 hMinFit (by decide) (by decide) (by decide) (by decide) hDec1B hDec1B (by omega) hT
  · refine ⟨⟨fun _ _ => pure false, 1, 0⟩,
      ⟨fun _ _ => by simp, Nat.zero_le _⟩,
      fun _ => pure false, ?_, fun _ _ _ => rfl⟩
    exact targetRAMWithin_constZero primSpec _ false hw.1 (by omega) (by decide) (by decide)
      hDec1Bool (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨⟨pure false, 0, 0⟩,
      ⟨⟨by simp, by simp⟩, Nat.zero_le _, Nat.zero_le _⟩,
      fun () => pure false, ?_, by simp⟩
    exact targetRAMWithin_constZero (primSpec + prfMsgKeysSpec) _ false hw.1 (by omega)
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨⟨RAMSnapshot 2,
      pure ([], [], [], snapConstZero w 3 (RAMSnapshot.empty 2) (BitCodec.encode ())),
      fun _ _ => pure false, 0⟩,
      ⟨⟨by simp, fun _ _ => by simp⟩, Nat.zero_le _⟩,
      ⟨by simp,
       fun () => pure (([], [], []), snapConstZero w 3 (RAMSnapshot.empty 2) (BitCodec.encode ())),
       fun _ _ => pure false, ?_, by simp, fun _ _ _ => rfl⟩⟩
    exact targetRAMWithin2_constZero primSpec (n_in₁ := 0) (n_in₂ := n + 2 ^ 16)
      primAnsBudget (([] : Bytes), ([] : Bytes), ([] : Bytes)) false
      hw.1 (by simpa using hnFit) (by decide) (by decide) (by decide) (by decide)
      hDec3BBB hDec1Bool
      (by have h1 : (BitCodec.encode false).length = 1 := rfl; rw [hEnc3BBB, h1]; omega) hT
  · refine ⟨⟨pure false, 0, 0⟩,
      ⟨⟨by simp, by simp⟩, Nat.zero_le _, Nat.zero_le _⟩,
      fun () => pure false, ?_, by simp⟩
    exact targetRAMWithin_constZero (primSpec + prfHmacSpec) _ false hw.1 (by omega)
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨⟨⟨pure false⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩⟩, ?_⟩
    exact gameAdvRAMWithinAt_constFalse (keyIndSpec S) (fun _ => n) hw.1
      (by omega) (by omega) (by omega)

/-- Inhabitedness of all Session (`L2`) and `MPrimGA` (`L3`/`Main`) adversary classes (with no
`n` parameter or `n ≤ 2 ^ 20` cap). -/
theorem session_and_mprim_classes_inhabited (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (sP : SessPrimBundle ℓ Pt) (MP : ModelPrimBundle ℓ Pt)
    (b : QueryBudget) {w T D : ℕ}
    (hw : RAMWordWindow w) (hT : 16 ≤ T) (hD : 256 ≤ D)
    (q_chal q_prim q_sig q_ddh : ℕ) :
    (∀ {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
        [BitCodec (Σ q : W.Domain, W.Range q)] (chalBudget : W.Domain → ℕ),
      ∃ B : OracleComp (unifSpec + W) Bool,
        IsQueryBoundP B (fun q => q matches .inr _) q_chal ∧
        SessOracleAdvRAMWithin ℓ Pt W chalBudget sP w T D q_chal q_prim B) ∧
    (∃ B : PRGAdversary (BitVec 256 × BitVec 256),
      SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B) ∧
    (∃ B : BoundedAdv (KeyIndAdversary S) b,
      KeyIndMPrimRAMWithin ℓ Pt S MP w ramWireMin T D b.q_total q_prim B.1.run) ∧
    (∃ A : GapSigEufCmaAdv,
      (A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T D q_chal A) ∧
    (∃ A : GapDhWithSignAdv,
      (A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T D q_chal A) ∧
    (∃ A : KemShCrAdv,
      (A.Bounded ∧ A.q_prim ≤ q_prim) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w T D q_chal A) ∧
    (∀ {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
        [BitCodec (Σ q : W.Domain, W.Range q)] (chalBudget : W.Domain → ℕ),
      ∃ B : OracleComp (unifSpec + W) Bool,
        IsQueryBoundP B (fun q => q matches .inr _) q_chal ∧
        SessMPrimOracleAdvRAMWithin ℓ Pt W chalBudget MP w T D q_chal q_prim B) ∧
    (∃ B : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_prim B) := by
  have hDec1B : BitCodec.decode (α := Bytes) (List.replicate 1 false) = some ([], []) := rfl
  have hDec2BB : BitCodec.decode (α := Bytes × Bytes) (List.replicate 2 false) =
      some (([], []), []) := rfl
  have hEnc1B : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
  have hEnc2BB : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := rfl
  have hDec1Bool : BitCodec.decode (α := Bool) (List.replicate 1 false) = some (false, []) := rfl
  have hMinFit : 2 * ramWireMin + 8 < 2 ^ (w - 4) := by
    unfold ramWireMin
    exact (bank0_fits_of_le hw.1 (by decide : 2 * 2 ^ 16 + 8 ≤ 2 ^ 22)).1
  have hSessMinFit : sessionWireMin + 4 < 2 ^ (w - 4) := by
    unfold sessionWireMin
    exact (bank0_fits_of_le hw.1 (by decide : 2 ^ 16 + 4 ≤ 2 ^ 22)).1
  have h0Fit : 0 + 4 < 2 ^ (w - 4) :=
    (bank0_fits_of_le hw.1 (by decide : 4 ≤ 2 ^ 22)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ιW W _ _ chalBudget
    refine ⟨pure false, by simp, fun () => pure false, by simp, by simp, ?_, by simp⟩
    exact targetRAMWithin_constZero (sessPrimSpec ℓ Pt + W) _ false hw.1 h0Fit
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨fun _ => pure false, fun _ => pure false, fun _ => by simp, ?_, fun _ _ => by simp⟩
    exact targetRAMWithin_constZero (sessPrimSpec ℓ Pt) _ false hw.1 hSessMinFit
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨⟨⟨pure false⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩⟩, ?_⟩
    exact ⟨⟨fun () => pure false, by simp, by simp,
      ramComputesWithinCanonWhere_constFalse (MPrimGA ℓ Pt + keyIndSpec S) _ _ hw.1
        (by omega) (by omega) (by omega),
      by simp⟩, by simp [AllQueriesFit]⟩
  · refine ⟨⟨fun _ => pure ([], []), 0, 0, 0⟩,
      ⟨⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => pure ([], []), fun _ => by simp, ?_, fun _ _ => by simp⟩
    exact targetRAMWithin_constZero (MPrimGA ℓ Pt + sigAndDdhSpec) _ ([], [])
      hw.1 (by omega) (by decide) (by decide) hDec2BB (by omega) (by omega)
  · refine ⟨⟨fun _ _ => pure [], 0, 0, 0⟩,
      ⟨⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => pure [], fun _ => by simp, ?_, fun _ _ _ => by simp⟩
    exact targetRAMWithin_constZero (MPrimGA ℓ Pt + sigAndDdhSpec) _ ([] : Bytes)
      hw.1 (by omega) (by decide) (by decide) hDec1B (by omega) (by omega)
  · refine ⟨⟨RAMSnapshot 2,
      fun pk sk => pure ([], snapConstZero w 1 (RAMSnapshot.empty 2) (BitCodec.encode (pk, sk))),
      fun _ _ _ => pure [], 0⟩,
      ⟨⟨fun _ _ => by simp, fun _ _ _ => by simp⟩, Nat.zero_le _⟩,
      fun ps => pure ([], snapConstZero w 1 (RAMSnapshot.empty 2) (BitCodec.encode ps)),
      fun _ _ => pure [], fun _ => by simp, fun _ _ => by simp, ?_,
      fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩
    exact targetRAMWithin2_constZero (MPrimGA ℓ Pt) _ ([] : Bytes) ([] : Bytes)
      hw.1 hMinFit (by decide) (by decide) (by decide) (by decide) hDec1B hDec1B (by omega) hT
  · intro ιW W _ _ chalBudget
    refine ⟨pure false, by simp, fun () => pure false, by simp, by simp, ?_, by simp⟩
    exact targetRAMWithin_constZero (MPrimGA ℓ Pt + W) _ false hw.1 h0Fit
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)
  · refine ⟨fun _ => pure false, fun _ => pure false, fun _ => by simp, ?_, fun _ _ => by simp⟩
    exact targetRAMWithin_constZero (MPrimGA ℓ Pt) _ false hw.1 hSessMinFit
      (by decide) (by decide) hDec1Bool
      (by have : (BitCodec.encode false).length = 1 := rfl; omega) (by omega)

/-! ## 5. Non-Vacuity of Clause 2 (`KeyIndRoSoundMPrimAt`) -/

/-- **Unconditional non-vacuity of shared-RO `KeyIndRoSoundMPrimAt` at `ε_ro = 1`:** holds for
every `(S, MP)` in the standard model. -/
theorem keyIndRoSoundMPrimAt_one (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) :
    KeyIndRoSoundMPrimAt ℓ Pt S MP w n_ki T D b q_mprim 1 := by
  intro g _
  calc KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP (g ())
      ≤ 1 := evalDist_boolBias_le_one _
    _ ≤ KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (g ()) + 1 := le_add_self

/-- When `evalHkdfOrRo false MP.P = evalHkdfOrRo true MP.P`, the real and shared-RO implementations
of `MPrimGA ℓ Pt + keyIndSpec S` coincide. -/
theorem mprimKeyIndSharedImpl_eq_of_evalHkdfOrRo_eq (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (h : evalHkdfOrRo false MP.P = evalHkdfOrRo true MP.P)
    (hKi : pqxdhKeyIndImpl1KeyReal S MP.P = pqxdhKeyIndImpl1KeyRo S MP.P) :
    mprimKeyIndSharedImpl ℓ Pt false S MP = mprimKeyIndSharedImpl ℓ Pt true S MP := by
  apply QueryImpl.ext; intro q
  rcases q with (p | p) | kq
  · simp only [mprimKeyIndSharedImpl]
    split_ifs
    · cases p with
      | hkdfDerive96 ikm =>
        simp only [primImplSharedHkdf, h]
      | _ => rfl
    · rfl
  · rfl
  · simp only [mprimKeyIndSharedImpl, Bool.false_eq_true, ↓reduceIte, hKi]

/-- **ROM instantiation (`ε_ro = 0`) of shared-RO `KeyIndRoSoundMPrimAt`:** when
`evalHkdfOrRo false MP.P = evalHkdfOrRo true MP.P` and
`pqxdhKeyIndImpl1KeyReal S MP.P = pqxdhKeyIndImpl1KeyRo S MP.P`, `KeyIndRoSoundMPrimAt` holds at
`ε_ro = 0`. -/
theorem keyIndRoSoundMPrimAt_zero_of_ro (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (h : evalHkdfOrRo false MP.P = evalHkdfOrRo true MP.P)
    (hKi : pqxdhKeyIndImpl1KeyReal S MP.P = pqxdhKeyIndImpl1KeyRo S MP.P)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) :
    KeyIndRoSoundMPrimAt ℓ Pt S MP w n_ki T D b q_mprim 0 := by
  intro g _
  have hImpl := mprimKeyIndSharedImpl_eq_of_evalHkdfOrRo_eq ℓ Pt h hKi
  simp only [KeyInd1KeyRealMPrimAdvantage, KeyInd1KeyRoMPrimSharedAdvantage,
    pqxdhKeyInd1KeyRealMPrimExp, pqxdhKeyInd1KeyRoMPrimSharedExp, hImpl, add_zero, le_rfl]

/-! ### 5a. Exact Real & Shared-RO Forwarding Identities -/

private theorem simulateQ_liftM_stateT {σ ιE : Type} {E : OracleSpec ιE}
    (ki : QueryImpl E (StateT σ ProbComp)) {α : Type} (c : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
        (liftM c : OracleComp (unifSpec + E) α) =
      (liftM c : StateT σ ProbComp α) := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    funext st
    change (pure a : StateT σ ProbComp α) st = (liftM (pure a : ProbComp α) : StateT σ ProbComp α) st
    simp
  | query_bind q f ih =>
    funext st
    have hQ :
        simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
            (liftM (query q : ProbComp (unifSpec.Range q)) : OracleComp (unifSpec + E) (unifSpec.Range q)) =
          (liftM (query q : ProbComp (unifSpec.Range q)) : StateT σ ProbComp (unifSpec.Range q)) := by
      change simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
          (query (spec := unifSpec + E) (.inl q)) = _
      simp [QueryImpl.add_apply_inl, QueryImpl.liftTarget]
    have hLhs :
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
          (liftM (query q >>= f) : OracleComp (unifSpec + E) α)).run st =
        (do let x ← (query q : ProbComp (unifSpec.Range q))
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
              (liftM (f x) : OracleComp (unifSpec + E) α)).run st) := by
      simp only [liftM_bind, simulateQ_bind, hQ, StateT.run_bind]
      change (StateT.lift (query q : ProbComp (unifSpec.Range q))).run st >>= _ = _
      simp
    have hRhs :
        (liftM (query q >>= f) : StateT σ ProbComp α).run st =
        (do let x ← (query q : ProbComp (unifSpec.Range q))
            (liftM (f x) : StateT σ ProbComp α).run st) := by
      change (StateT.lift ((query q : ProbComp (unifSpec.Range q)) >>= f)).run st = _
      simp
    change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
        (liftM (query q >>= f) : OracleComp (unifSpec + E) α)).run st =
      (liftM (query q >>= f) : StateT σ ProbComp α).run st
    rw [hLhs, hRhs]
    exact bind_congr fun x => congrFun (ih x) st

/-- Every `MPrimGA ℓ Pt` query along every branch of `oa` satisfies `isSharedRoSafeMPrimQuery`. -/
def AllSharedRoSafeMPrim {ℓ : ℕ} {Pt : Type} {S : Setup} {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inr (.inl mp) => isSharedRoSafeMPrimQuery mp = true ∧ ∀ u, r u
      | _ => ∀ u, r u)
    oa

/-- **Exact real-world equivalence on domain-separated computations:** running any `oa` whose
`MPrimGA` queries satisfy `isSharedRoSafeMPrimQuery` under `mprimKeyIndSharedImpl false` produces
the exact same `ProbComp Bool` (hence identical distinguishing advantage) as simulating away
`MPrimGA` via `simMPrimAdv` and running `pqxdhKeyIndImpl1KeyReal`. -/
theorem pqxdhKeyInd1KeyRealMPrimExp_eq_realExp (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hSafe : AllSharedRoSafeMPrim oa) :
    pqxdhKeyInd1KeyRealMPrimExp ℓ Pt S MP oa =
      pqxdhKeyInd1KeyRealExp S MP.P ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa⟩ := by
  unfold pqxdhKeyInd1KeyRealMPrimExp pqxdhKeyInd1KeyRealExp pqxdhKeyInd1KeyExpForShared
    pqxdhKeyInd1KeyExpForHandshake
  have hSim :
      ∀ {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α),
        AllSharedRoSafeMPrim c →
        simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              mprimKeyIndSharedImpl ℓ Pt false S MP)
            c =
          simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              pqxdhKeyIndImpl1KeyReal S MP.P)
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) c) := by
    intro α c hc
    induction c using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q f ih =>
      simp only [AllSharedRoSafeMPrim, OracleComp.construct_query_bind] at hc
      rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_bind]
      rcases q with u | ((p | p) | kq)
      · congr 1; funext x; exact ih x (hc x)
      · obtain ⟨hs, hrest⟩ := hc
        have hsP : isSharedRoSafePrimQuery p = true := hs
        have hHead :
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              mprimKeyIndSharedImpl ℓ Pt false S MP) (.inr (.inl (.inl p))) =
            simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                pqxdhKeyIndImpl1KeyReal S MP.P)
              (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl (.inl p)))) := by
          rw [QueryImpl.add_apply_inr]
          dsimp only [mprimKeyIndSharedImpl, simMPrimAdv]
          rw [hsP]; simp only [↓reduceIte, simulateQ_liftM_stateT]
          cases p with
          | hkdfDerive96 ikm =>
            funext st
            change (primImplSharedHkdf false S MP.P (.hkdfDerive96 ikm)).run st =
              (StateT.lift (primImpl MP.P (.hkdfDerive96 ikm))).run st
            simp [primImplSharedHkdf, primImpl, evalHkdfOrRo]
          | _ => rfl
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        rw [hHead]
        congr 1; funext x; exact ih x (hrest x)
      · obtain ⟨hs, hrest⟩ := hc
        have hsS : isSharedRoSafeSessOp p.1 = true := hs
        have hHead :
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              mprimKeyIndSharedImpl ℓ Pt false S MP) (.inr (.inl (.inr p))) =
            simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                pqxdhKeyIndImpl1KeyReal S MP.P)
              (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl (.inr p)))) := by
          rw [QueryImpl.add_apply_inr]
          dsimp only [mprimKeyIndSharedImpl, simMPrimAdv]
          rw [hsS]; simp only [↓reduceIte, simulateQ_liftM_stateT]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        rw [hHead]
        congr 1; funext x; exact ih x (hrest x)
      · have hHead :
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              mprimKeyIndSharedImpl ℓ Pt false S MP) (.inr (.inr kq)) =
            simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                pqxdhKeyIndImpl1KeyReal S MP.P)
              (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inr kq))) := by
          simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, simMPrimAdv]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        rw [hHead]
        congr 1; funext x; exact ih x (hc x)
  simp only [hSim oa hSafe]

theorem keyInd1KeyRealMPrimAdvantage_eq_realAdvantage (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hSafe : AllSharedRoSafeMPrim oa) :
    KeyInd1KeyRealMPrimAdvantage ℓ Pt S MP oa =
      KeyInd1KeyRealAdvantage S MP.P ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa⟩ := by
  unfold KeyInd1KeyRealMPrimAdvantage KeyInd1KeyRealAdvantage
  rw [pqxdhKeyInd1KeyRealMPrimExp_eq_realExp ℓ Pt S MP oa hSafe]

/-- **Exact shared-RO forwarding identity:** running `oa` under `mprimKeyIndSharedImpl true`
produces the exact same `ProbComp Bool` (hence identical distinguishing advantage) as forwarding
`primSpec.hkdfDerive96` to `.roQuery` via `routeMPrimHkdfToRo` and running `pqxdhKeyIndImpl1KeyRo`. -/
theorem pqxdhKeyInd1KeyRoMPrimSharedExp_eq_routeRoExp (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) :
    pqxdhKeyInd1KeyRoMPrimSharedExp ℓ Pt S MP oa =
      pqxdhKeyInd1KeyExpForHandshake S MP.P (pqxdhKeyIndImpl1KeyRo S MP.P)
        ⟨simulateQ (routeMPrimHkdfToRo ℓ Pt S MP) oa⟩ := by
  unfold pqxdhKeyInd1KeyRoMPrimSharedExp pqxdhKeyInd1KeyExpForShared pqxdhKeyInd1KeyExpForHandshake
  have hSim :
      simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            mprimKeyIndSharedImpl ℓ Pt true S MP)
          oa =
        simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            pqxdhKeyIndImpl1KeyRo S MP.P)
          (simulateQ (routeMPrimHkdfToRo ℓ Pt S MP) oa) := by
    rw [← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext; intro q
    rcases q with u | ((p | p) | kq)
    · simp [QueryImpl.compose, routeMPrimHkdfToRo]
    · cases p with
      | hkdfDerive96 ikm =>
        funext st
        rw [QueryImpl.apply_compose, QueryImpl.add_apply_inr]
        dsimp only [routeMPrimHkdfToRo]
        rw [simulateQ_bind]
        have hQRo :
            simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                pqxdhKeyIndImpl1KeyRo S MP.P)
              (query (spec := unifSpec + keyIndSpec S) (.inr (.roQuery ikm))) =
            pqxdhKeyIndImpl1KeyRo S MP.P (.roQuery ikm) := by
          simp [QueryImpl.add_apply_inr]
        rw [hQRo]
        change (mprimKeyIndSharedImpl ℓ Pt true S MP (.inl (.inl (.hkdfDerive96 ikm)))).run st =
          (pqxdhKeyIndImpl1KeyRo S MP.P (.roQuery ikm) >>= fun resp =>
            simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                pqxdhKeyIndImpl1KeyRo S MP.P)
              (match resp with
              | .drKeyResp dk => return dk
              | _ => return MP.P.hkdfDerive96 ikm)).run st
        simp [mprimKeyIndSharedImpl, isSharedRoSafePrimQuery, primImplSharedHkdf,
          pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, bind_assoc]
      | _ =>
        rw [QueryImpl.apply_compose, QueryImpl.add_apply_inr]
        dsimp only [mprimKeyIndSharedImpl, routeMPrimHkdfToRo]
        split_ifs
        · exact (simulateQ_liftM_stateT (pqxdhKeyIndImpl1KeyRo S MP.P) _).symm
        · simp
    · rw [QueryImpl.apply_compose, QueryImpl.add_apply_inr]
      dsimp only [mprimKeyIndSharedImpl, routeMPrimHkdfToRo]
      split_ifs
      · exact (simulateQ_liftM_stateT (pqxdhKeyIndImpl1KeyRo S MP.P) _).symm
      · simp
    · simp [QueryImpl.compose, routeMPrimHkdfToRo, mprimKeyIndSharedImpl]
  simp only [hSim]

theorem keyInd1KeyRoMPrimSharedAdvantage_eq_routeRo (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) :
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP oa =
      KeyInd1KeyRoAdvantage S MP.P ⟨simulateQ (routeMPrimHkdfToRo ℓ Pt S MP) oa⟩ := by
  unfold KeyInd1KeyRoMPrimSharedAdvantage KeyInd1KeyRoAdvantage
  rw [pqxdhKeyInd1KeyRoMPrimSharedExp_eq_routeRoExp]

/-! ### 5b. 1-Query Shared-RO Consistency Regression Theorems -/

/-- 1-query consistency detector (order 1): queries `.roQuery x` then `primSpec.hkdfDerive96 x`
and returns `true` iff both channels return the exact same `DRKey`. -/
def consistencyDetectorRoThenMPrim (ℓ : ℕ) (Pt : Type) (S : Setup) (x : Bytes) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool := do
  let resp : KeyIndResponse ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr (.roQuery x))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) KeyIndResponse)
  let dk : DRKey ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inl (.hkdfDerive96 x)))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) DRKey)
  return (resp == .drKeyResp dk)

/-- 1-query consistency detector (order 2): queries `primSpec.hkdfDerive96 x` then `.roQuery x`
and returns `true` iff both channels return the exact same `DRKey`. -/
def consistencyDetectorMPrimThenRo (ℓ : ℕ) (Pt : Type) (S : Setup) (x : Bytes) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool := do
  let dk : DRKey ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inl (.hkdfDerive96 x)))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) DRKey)
  let resp : KeyIndResponse ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr (.roQuery x))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) KeyIndResponse)
  return (resp == .drKeyResp dk)

private theorem evalHkdfOrRo_true_idempotent (P : Primitives)
    (cache : List (Bytes × DRKey)) (x : Bytes) :
    (do
      let (dk1, cache1) ← evalHkdfOrRo true P cache x
      let (dk2, cache2) ← evalHkdfOrRo true P cache1 x
      return (dk1, dk2, cache2)) =
    (do
      let (dk1, cache1) ← evalHkdfOrRo true P cache x
      return (dk1, dk1, cache1)) := by
  unfold evalHkdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hFind : cache.find? (fun (s, _) => s == x) with
  | some entry =>
    simp [hFind]
  | none =>
    simp [List.find?]

/-- **Regression theorem (order 1):** under the shared lazy RO oracle `mprimKeyIndSharedImpl true`,
querying `.roQuery x` followed by `primSpec.hkdfDerive96 x` on the same `x` ALWAYS returns
identical `DRKey` outputs (so `consistencyDetectorRoThenMPrim` returns `true` with probability `1`
and never distinguishes the two channels). -/
theorem consistencyDetectorRoThenMPrim_always_true (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (x : Bytes) (st : KeyIndState S) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt true S MP)
      (consistencyDetectorRoThenMPrim ℓ Pt S x)).run st =
    (do
      let (_, roCache') ← evalHkdfOrRo true MP.P st.roCache x
      return (true, { st with roCache := roCache' })) := by
  unfold consistencyDetectorRoThenMPrim
  rw [simulateQ_bind]
  have hQ1 :
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr (.roQuery x)))) =
      pqxdhKeyIndImpl1KeyRo S MP.P (.roQuery x) := by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl]
  have hQ2 :
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inl (.inl (.hkdfDerive96 x))))) =
      primImplSharedHkdf true S MP.P (.hkdfDerive96 x) := by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, isSharedRoSafePrimQuery]
  rw [hQ1]
  simp only [simulateQ_bind, hQ2, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, primImplSharedHkdf, StateT.run_get, StateT.run_set,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  have hIdem := evalHkdfOrRo_true_idempotent MP.P st.roCache x
  have hMap := congrArg (fun m => m >>= fun (dk1, dk2, c2) =>
    pure ((KeyIndResponse.drKeyResp dk1 == KeyIndResponse.drKeyResp dk2),
      { st with roCache := c2 })) hIdem
  simp only [bind_assoc, pure_bind, beq_self_eq_true] at hMap
  simpa [StateT.lift, bind_assoc, pure_bind] using hMap

/-- **Regression theorem (order 2):** under `mprimKeyIndSharedImpl true`, querying
`primSpec.hkdfDerive96 x` followed by `.roQuery x` on the same `x` ALWAYS returns identical
`DRKey` outputs (`consistencyDetectorMPrimThenRo` returns `true` with probability `1`). -/
theorem consistencyDetectorMPrimThenRo_always_true (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (x : Bytes) (st : KeyIndState S) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt true S MP)
      (consistencyDetectorMPrimThenRo ℓ Pt S x)).run st =
    (do
      let (_, roCache') ← evalHkdfOrRo true MP.P st.roCache x
      return (true, { st with roCache := roCache' })) := by
  unfold consistencyDetectorMPrimThenRo
  rw [simulateQ_bind]
  have hQ1 :
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inl (.inl (.hkdfDerive96 x))))) =
      primImplSharedHkdf true S MP.P (.hkdfDerive96 x) := by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, isSharedRoSafePrimQuery]
  have hQ2 :
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr (.roQuery x)))) =
      pqxdhKeyIndImpl1KeyRo S MP.P (.roQuery x) := by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl]
  rw [hQ1]
  simp only [simulateQ_bind, hQ2, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, primImplSharedHkdf, StateT.run_get, StateT.run_set,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  have hIdem := evalHkdfOrRo_true_idempotent MP.P st.roCache x
  have hMap := congrArg (fun m => m >>= fun (dk1, dk2, c2) =>
    pure ((KeyIndResponse.drKeyResp dk2 == KeyIndResponse.drKeyResp dk1),
      { st with roCache := c2 })) hIdem
  simp only [bind_assoc, pure_bind, beq_self_eq_true] at hMap
  simpa [StateT.lift, bind_assoc, pure_bind] using hMap

private theorem evalDist_uniformBool_boolBias_zero :
    𝒟[($ᵗ Bool : ProbComp Bool)].boolBias = 0 := by
  unfold MeasureTheory.Measure.boolBias
  simp

private theorem evalDist_discard_probComp {α : Type} (c : ProbComp α) (b : Bool) :
    𝒟[(do let _ ← c; pure b)] = MeasureTheory.Measure.dirac b := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q f ih =>
    simp only [bind_assoc]
    rw [evalDist_bind (hf := measurable_of_countable _)]
    have hEq : (fun x : unifSpec.Range q => 𝒟[f x >>= fun _ => pure b]) =
        fun _ => MeasureTheory.Measure.dirac b := funext ih
    rw [hEq, MeasureTheory.Measure.bind_const]
    simp

private theorem sharedRo_constTrue_noSessions_advantage_zero (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (x : Bytes)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hRun : ∀ st : KeyIndState S,
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP)
        oa).run st =
      (do
        let (_, roCache') ← evalHkdfOrRo true MP.P st.roCache x
        return (true, { st with roCache := roCache' }))) :
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP oa = 0 := by
  unfold KeyInd1KeyRoMPrimSharedAdvantage pqxdhKeyInd1KeyRoMPrimSharedExp pqxdhKeyInd1KeyExpForShared
  have hExp :
      (do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let initSt := KeyIndState.empty S secb
        let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt true S MP
        let (b', finalSt) ← (simulateQ fullImpl oa).run initSt
        let allTestedClean :=
          finalSt.sessions.all (fun s =>
            !s.tested ||
              SignalPqxdh.isKeyIndInitStillFresh MP.P true finalSt.principals finalSt.spkBundles
                finalSt.respSessions s) &&
          finalSt.respSessions.all (fun r =>
            !r.tested ||
              SignalPqxdh.isKeyIndRespStillFresh MP.P true finalSt.principals finalSt.spkBundles
                finalSt.sessions r)
        if !allTestedClean then
          let coin ← $ᵗ Bool
          return coin
        else
          return (b' == secb)) =
      (do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let _ ← evalHkdfOrRo true MP.P [] x
        return secb) := by
    congr 1; funext secb
    dsimp only
    rw [hRun (KeyIndState.empty S secb)]
    simp [KeyIndState.empty]
  rw [hExp]
  have hDist :
      𝒟[(do let secb ← ($ᵗ Bool : ProbComp Bool); let _ ← evalHkdfOrRo true MP.P [] x;
            return secb)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] := by
    rw [evalDist_bind (hf := measurable_of_countable _)]
    have hInner : (fun secb : Bool => 𝒟[evalHkdfOrRo true MP.P [] x >>= fun _ => pure secb]) =
        fun secb => MeasureTheory.Measure.dirac secb :=
      funext fun secb => evalDist_discard_probComp (evalHkdfOrRo true MP.P [] x) secb
    rw [hInner, MeasureTheory.Measure.bind_dirac]
  rw [hDist]
  exact evalDist_uniformBool_boolBias_zero

/-- **1-query consistency detector has advantage `0` (order 1):** in the shared lazy RO game,
querying `.roQuery x` and `primSpec.hkdfDerive96 x` has `KeyInd1KeyRoMPrimSharedAdvantage = 0`. -/
theorem consistencyDetectorRoThenMPrim_sharedRo_advantage_zero (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (x : Bytes) :
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (consistencyDetectorRoThenMPrim ℓ Pt S x) = 0 :=
  sharedRo_constTrue_noSessions_advantage_zero ℓ Pt S MP x _
    (consistencyDetectorRoThenMPrim_always_true ℓ Pt S MP x)

/-- **1-query consistency detector has advantage `0` (order 2):** in the shared lazy RO game,
querying `primSpec.hkdfDerive96 x` and `.roQuery x` has `KeyInd1KeyRoMPrimSharedAdvantage = 0`. -/
theorem consistencyDetectorMPrimThenRo_sharedRo_advantage_zero (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (x : Bytes) :
    KeyInd1KeyRoMPrimSharedAdvantage ℓ Pt S MP (consistencyDetectorMPrimThenRo ℓ Pt S x) = 0 :=
  sharedRo_constTrue_noSessions_advantage_zero ℓ Pt S MP x _
    (consistencyDetectorMPrimThenRo_always_true ℓ Pt S MP x)

/-! ## 6. Concrete `w = 64` Non-Vacuity of `RAMWidthOK` & `Fits` Across All 4 Headlines -/

/-- Concrete multi-session `Setup` at `w = 64`. -/
def setupW64 : Setup where
  N_id := 2
  N_recv := 2
  N_opk := 2
  N_no_opk := 2
  N_send_opk := 2
  N_send_no_opk := 2

/-- Concrete `QueryBudget` at `w = 64`. -/
def budgetW64 : QueryBudget where
  q_ro := 4
  q_roRoot := 2
  q_total := 4
  q_on := 2

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- **Concrete `w = 64` Satisfiability Witness (all 4 abstract headlines simultaneously):**
at `w = 64`, `n = 2 ^ 16`, `ℓ = 64`, `qep = 1`, `q = 1`, `qStart = 1`, `qs = fun _ => 1`,
`T_A = 1024`, `D_A = 1024`, every side condition (`RAMWordWindow 64`, `SetupFits32`, wire floors,
`Fits 64 D_B` at `modelAdviceBudget = 2 ^ 28` and `cliAdviceBudget = 2 ^ 29`, and `RAMWidthOK 64`
on `16 * cliAddrBudget`, `16 * modelAddrBudget`, `16 * sessionTimeH`, and `16 * pqxdhAddrBudget`)
holds simultaneously by kernel arithmetic. -/
theorem w64_all_headlines_window_nonempty :
    let n := 2 ^ 16
    let nIO_pq := n + 2 ^ 18
    let nIO_sess := sessionIOBound 64 1 n
    RAMWordWindow 64 ∧
    SetupFits32 setupW64 ∧
    ramWireMin ≤ n ∧ sessionWireMin ≤ n ∧ modelWireMin ≤ n ∧ cliWireMin ≤ n ∧
    Fits 64 1024 ∧
    Fits 64 (ramLinkFactor * 1024 + modelAdviceBudget) ∧
    Fits 64 (ramLinkFactor * 1024 + cliAdviceBudget) ∧
    RAMWidthOK 64 (16 * pqxdhAddrBudget setupW64 budgetW64 1024 nIO_pq) nIO_pq ∧
    RAMWidthOK 64 (16 * sessionTimeH 64 1 1 1024 n) nIO_sess ∧
    RAMWidthOK 64 (16 * modelAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) 1024 n) nIO_sess ∧
    RAMWidthOK 64 (16 * cliAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) 1024 n) nIO_sess := by
  dsimp only [RAMWordWindow, SetupFits32, setupW64]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    ramWidthOK_of_lt_pq, ramWidthOK_of_lt_sess, ramWidthOK_of_lt_mod, ramWidthOK_of_lt_cli⟩
where
  ramWidthOK_of_lt_pq :
      RAMWidthOK 64 (16 * pqxdhAddrBudget setupW64 budgetW64 1024 (2 ^ 16 + 2 ^ 18))
        (2 ^ 16 + 2 ^ 18) :=
    ramWidthOK_of_mul_lt_pow (by decide)
  ramWidthOK_of_lt_sess :
      RAMWidthOK 64 (16 * sessionTimeH 64 1 1 1024 (2 ^ 16))
        (sessionIOBound 64 1 (2 ^ 16)) :=
    ramWidthOK_of_mul_lt_pow (by decide)
  ramWidthOK_of_lt_mod :
      RAMWidthOK 64 (16 * modelAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) 1024 (2 ^ 16))
        (sessionIOBound 64 1 (2 ^ 16)) :=
    ramWidthOK_of_mul_lt_pow (by decide)
  ramWidthOK_of_lt_cli :
      RAMWidthOK 64 (16 * cliAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) 1024 (2 ^ 16))
        (sessionIOBound 64 1 (2 ^ 16)) :=
    ramWidthOK_of_mul_lt_pow (by decide)

/-! ## 7. Generic Multi-Query `GameAdvRAMWithinAt` Builder & Concrete `w = 64` 4-Query Witnesses

Demonstrates directly that per-query `ansBudget` (`sessGameAnsBudget`, `modelGameAnsBudget`,
`cliGameAnsBudget`, and `GameAdvRAMWithin` on L1) eliminates the uniform-`2 ^ 28` 0-query trap
at small `T_A` (`1024` / `10 ^ 4`) and `w = 64`, admitting genuine **4-query** native Word-RAM
adversaries (`¬ IsQueryBoundP oa (fun q => q matches .inr _) 3`). -/

/-- 4-instruction native Word-RAM block issuing one single-word (`≤ 64`-bit) query `qbs` using
`r0 = 1` (query buffer) and `r2 = 2` (answer buffer). -/
def multiQueryBlock (qbs : List Bool) : List (RAMInstr 5) :=
  [.const 4 (bitsToNat qbs), .store 0 4, .const 1 qbs.length, .query 0 1 2 3]

/-- Sequential multi-query native Word-RAM program issuing each encoded query in `qbsList`,
then halting with `[false]` (`BitCodec.encode false`). -/
def pMultiQuery (qbsList : List (List Bool)) : RAMProgram 5 :=
  [.const 0 1, .const 2 2] ++ qbsList.flatMap multiQueryBlock ++
    [.const 4 0, .store 0 4, .const 1 1, .halt 0 1]

/-- Sequential multi-query `OracleComp` issuing every query in `qs` in order, then returning
`false`. -/
def seqQueriesComp {ι : Type} (G : OracleSpec ι) : List G.Domain → OracleComp (unifSpec + G) Bool
  | [] => pure false
  | q :: qs => do
      let _ ← (query (spec := unifSpec + G) (.inr q) : OracleComp (unifSpec + G) (G.Range q))
      seqQueriesComp G qs

/-- **Genuine multi-query lower bound:** whenever every query in `qs` has an inhabited response type,
`seqQueriesComp G qs` is NOT `k`-query-bounded for any `k < qs.length`. -/
theorem not_isQueryBoundP_seqQueriesComp_lt {ι : Type} (G : OracleSpec ι) :
    ∀ (qs : List G.Domain), (∀ q ∈ qs, Nonempty (G.Range q)) →
      ∀ k, k < qs.length →
      ¬ IsQueryBoundP (seqQueriesComp G qs) (fun q => q matches .inr _) k
  | [], _, _, hk => by simp at hk
  | q :: qs, hInh, k, hk => by
      obtain ⟨r⟩ := hInh q (by simp)
      intro hB
      simp [seqQueriesComp] at hB
      exact not_isQueryBoundP_seqQueriesComp_lt G qs
        (fun q' hq' => hInh q' (by simp [hq'])) (k - 1) (by simp at hk; omega) (hB.2 r)

/-- `AllQueriesFit n` on `seqQueriesComp G qs` whenever every `q ∈ qs` encodes in `≤ n` bits. -/
theorem allQueriesFit_seqQueriesComp {ι : Type} (G : OracleSpec ι) [BitCodec G.Domain] (n : ℕ) :
    ∀ (qs : List G.Domain), (∀ q ∈ qs, (BitCodec.encode q).length ≤ n) →
      AllQueriesFit n (seqQueriesComp G qs)
  | [], _ => trivial
  | q :: qs, hFit => by
      unfold seqQueriesComp
      rw [allQueriesFit_query_bind]
      exact ⟨hFit q (by simp), fun _ =>
        allQueriesFit_seqQueriesComp G n qs (fun q' hq' => hFit q' (by simp [hq']))⟩

private theorem unpackWords_bitsToNat_eq {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ)
    (a : ℕ) (bs : List Bool) (h1 : 1 ≤ bs.length) (h64 : bs.length ≤ 64)
    (hm : mem a = bitsToNat bs) :
    unpackWords w mem a bs.length = bs := by
  have hwf : wordsFor w bs.length = 1 := wordsFor_eq_one hw h1 h64
  unfold unpackWords
  rw [hwf, show List.range 1 = [0] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, hm]
  apply List.ext_getElem
  · simp [wordBits]; omega
  · intro i _ hi2
    rw [List.getElem_take]
    simp only [wordBits, List.getElem_ofFn, bitsToNat_testBit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem wordsFor_mono {w a b : ℕ} (h : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

private theorem flatMap_multiQueryBlock_len (qbsList : List (List Bool)) :
    (qbsList.flatMap multiQueryBlock).length = 4 * qbsList.length := by
  induction qbsList with
  | nil => rfl
  | cons qbs rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, multiQueryBlock,
        List.length_nil] at ih ⊢
      omega

private theorem natToBits_len_le : ∀ k n, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      exact Nat.succ_le_succ (natToBits_len_le k _ hdiv)

private theorem natFieldBits_le_of_lt_pow {k n : ℕ} (h : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits
  have := natToBits_len_le k n h
  omega

/-- Fast closed-form program-size bound for `pMultiQuery`: any `≤ 4` queries of `≤ 48` bits each
yield a program with `ramProgramBits (pMultiQuery qss) + 1 ≤ 1024`. -/
theorem ramProgramBits_pMultiQuery_le (qss : List (List Bool))
    (hlen : qss.length ≤ 4) (hbs : ∀ bs ∈ qss, bs.length ≤ 48) :
    ramProgramBits (pMultiQuery qss) + 1 ≤ 1024 := by
  have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) (by decide)
  have h1 : natFieldBits 1 ≤ 4 := natFieldBits_le_of_lt_pow (k := 1) (by decide)
  have h2 : natFieldBits 2 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  have h3 : natFieldBits 3 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  have h4 : natFieldBits 4 ≤ 8 := natFieldBits_le_of_lt_pow (k := 3) (by decide)
  have h5 : natFieldBits 5 ≤ 8 := natFieldBits_le_of_lt_pow (k := 3) (by decide)
  have hFlat : ∀ l : List (List Bool), (∀ bs ∈ l, bs.length ≤ 48) →
      ((l.flatMap multiQueryBlock).map ramInstrBits).sum ≤ 168 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons bs rest ih =>
        intro hl
        have hbs48 : bs.length ≤ 48 := hl bs (by simp)
        have hVal : natFieldBits (bitsToNat bs) ≤ 98 :=
          natFieldBits_le_of_lt_pow (k := 48)
            (lt_of_lt_of_le (bitsToNat_lt_pow bs) (Nat.pow_le_pow_right (by decide) hbs48))
        have hLen : natFieldBits bs.length ≤ 14 :=
          natFieldBits_le_of_lt_pow (k := 6) (by omega)
        have hRest := ih (fun b hb => hl b (by simp [hb]))
        simp only [List.flatMap_cons, List.map_append, List.sum_append, multiQueryBlock,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits,
          List.length_cons] at hRest ⊢
        change (4 + natFieldBits 4 + natFieldBits (bitsToNat bs) +
          (4 + natFieldBits 0 + natFieldBits 4 +
          (4 + natFieldBits 1 + natFieldBits bs.length +
          (4 + natFieldBits 0 + natFieldBits 1 + natFieldBits 2 + natFieldBits 3 + 0)))) +
          ((rest.flatMap multiQueryBlock).map ramInstrBits).sum ≤ _
        omega
  have hBody := hFlat qss hbs
  have hPLen : natFieldBits (pMultiQuery qss).length ≤ 12 := by
    apply natFieldBits_le_of_lt_pow (k := 5)
    simp only [pMultiQuery, List.length_append, List.length_cons, List.length_nil,
      flatMap_multiQueryBlock_len]
    omega
  simp only [ramProgramBits, pMultiQuery, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
  change natFieldBits 5 + natFieldBits (pMultiQuery qss).length +
    (((4 + natFieldBits 0 + natFieldBits 1 + (4 + natFieldBits 2 + natFieldBits 2 + 0)) +
      ((qss.flatMap multiQueryBlock).map ramInstrBits).sum) +
      (4 + natFieldBits 4 + natFieldBits 0 +
        (4 + natFieldBits 0 + natFieldBits 4 +
          (4 + natFieldBits 1 + natFieldBits 1 + (4 + natFieldBits 0 + natFieldBits 1 + 0))))) +
    1 ≤ 1024
  omega

private theorem getElem?_pMultiQuery_block (pref rest : List (List Bool)) (qbs : List Bool)
    (k : ℕ) (hk : k < 4) :
    (pMultiQuery (pref ++ qbs :: rest))[2 + 4 * pref.length + k]? =
      (multiQueryBlock qbs)[k]? := by
  unfold pMultiQuery
  have hL : (([.const 0 1, .const 2 2] : List (RAMInstr 5)) ++
      pref.flatMap multiQueryBlock).length = 2 + 4 * pref.length := by
    rw [List.length_append, flatMap_multiQueryBlock_len]; rfl
  have hSplit :
      ([.const 0 1, .const 2 2] : List (RAMInstr 5)) ++
        (pref ++ qbs :: rest).flatMap multiQueryBlock ++
        [.const 4 0, .store 0 4, .const 1 1, .halt 0 1] =
      (([.const 0 1, .const 2 2] : List (RAMInstr 5)) ++ pref.flatMap multiQueryBlock) ++
        (multiQueryBlock qbs ++
          (rest.flatMap multiQueryBlock ++ [.const 4 0, .store 0 4, .const 1 1, .halt 0 1])) := by
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [hSplit, List.getElem?_append_right (by rw [hL]; omega), hL,
    show 2 + 4 * pref.length + k - (2 + 4 * pref.length) = k by omega,
    List.getElem?_append_left (by simp [multiQueryBlock]; omega)]

private theorem getElem?_pMultiQuery_tail (qbsList : List (List Bool)) (k : ℕ) (hk : k < 4) :
    (pMultiQuery qbsList)[2 + 4 * qbsList.length + k]? =
      ([.const 4 0, .store 0 4, .const 1 1, .halt 0 1] : List (RAMInstr 5))[k]? := by
  unfold pMultiQuery
  have hL : (([.const 0 1, .const 2 2] : List (RAMInstr 5)) ++
      qbsList.flatMap multiQueryBlock).length = 2 + 4 * qbsList.length := by
    rw [List.length_append, flatMap_multiQueryBlock_len]; rfl
  rw [List.getElem?_append_right (by rw [hL]; omega), hL,
    show 2 + 4 * qbsList.length + k - (2 + 4 * qbsList.length) = k by omega]

private theorem simulateQ_restrictAnsAt_query_bind {ι α : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) (q : G.Domain)
    (k : G.Range q → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsAt (spec := G) ansBudget)
      ((query (spec := unifSpec + G) (.inr q) : OracleComp (unifSpec + G) (G.Range q)) >>= k) =
    (query (spec := unifSpec + specAnsAt G ansBudget) (.inr q) :
      OracleComp (unifSpec + specAnsAt G ansBudget)
        { a : G.Range q // ShortAnsAt G ansBudget q a }) >>=
      fun a => simulateQ (restrictAnsAt (spec := G) ansBudget) (k a.1) := by
  simp [restrictAnsAt]

private theorem mem_supportAnsAt_query_bind_gen {ι α : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) (q : G.Domain)
    (k : G.Range q → OracleComp (unifSpec + G) α) (x : α) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((query (spec := unifSpec + G) (.inr q) : OracleComp (unifSpec + G) (G.Range q)) >>= k) ↔
    ∃ ans : G.Range q, ShortAnsAt G ansBudget q ans ∧
      x ∈ supportAnsAt (spec := G) ansBudget (k ans) := by
  simp [supportAnsAt, restrictAnsAt]

private theorem pMultiQuery_loop_ind {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w n T Q Sp : ℕ} (ansBudget : G.Domain → ℕ)
    (hw : 64 ≤ w)
    (qs : List G.Domain) :
    ∀ (pref rest : List G.Domain),
      pref ++ rest = qs →
      (∀ q ∈ rest, 1 ≤ (BitCodec.encode q).length ∧ (BitCodec.encode q).length ≤ 64 ∧
        (BitCodec.encode q).length ≤ n ∧
        BitCodec.decode (α := G.Domain) (BitCodec.encode q) = some (q, []) ∧
        (BitCodec.encode q).length + ansBudget q + 4 < 2 ^ (w - 4)) →
      ∀ (fuel : ℕ) (c : RAMCfg 5),
        c.pc = 2 + 4 * pref.length →
        c.data.regs 0 = 1 →
        c.data.regs 2 = 2 →
        c.time + 5 + (rest.map fun q => 5 + wordsFor w ((BitCodec.encode q).length + ansBudget q)).sum ≤ T →
        T ≤ c.time + fuel →
        c.queries + rest.length ≤ Q →
        c.touched.card + 2 +
          (rest.map fun q => 1 + wordsFor w ((BitCodec.encode q).length + ansBudget q)).sum ≤ Sp →
        (∀ a ∈ c.touched, a < 2 ^ (w - 4)) →
        let p := pMultiQuery (qs.map BitCodec.encode)
        let kOut : Option (List Bool × RAMCfg 5) → OracleComp (unifSpec + G) Bool :=
          fun | some (out, _) => match BitCodec.decode (α := Bool) out with
                | some (y, _) => pure y | none => pure false
              | none => pure false
        ramRunHaltsAt G w p T Q Sp ansBudget
          (fun s => ∀ a ∈ s, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c ∧
        ramCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p T ansBudget fuel c ∧
        simulateQ (restrictAnsAt (spec := G) ansBudget)
          (ramRunWithin (spec := G) w RAMMacros.none p T fuel c >>= kOut) =
          simulateQ (restrictAnsAt (spec := G) ansBudget) (seqQueriesComp G rest) := by
  intro pref rest hSplit hRest
  induction rest generalizing pref with
  | nil =>
      intro fuel c hpc hr0 hr2 htime hfuel hq hsp hmem
      dsimp only
      set p := pMultiQuery (qs.map BitCodec.encode)
      have hqs : pref = qs := by simpa using hSplit
      subst hqs
      have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
      have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
      have hb2 := bank0_fits_of_le hw (show 2 ≤ 2 ^ 22 by decide)
      have hmapLen : pref.length = (pref.map BitCodec.encode).length := (List.length_map _).symm
      have hp0 : p[c.pc]? = some (.const 4 0) := by
        rw [hpc, hmapLen]
        simpa [p] using getElem?_pMultiQuery_tail (pref.map BitCodec.encode) 0 (by decide)
      have hp1 : p[c.pc + 1]? = some (.store 0 4) := by
        rw [hpc, hmapLen]
        simpa [p] using getElem?_pMultiQuery_tail (pref.map BitCodec.encode) 1 (by decide)
      have hp2 : p[c.pc + 2]? = some (.const 1 1) := by
        rw [hpc, hmapLen]
        simpa [p] using getElem?_pMultiQuery_tail (pref.map BitCodec.encode) 2 (by decide)
      have hp3 : p[c.pc + 3]? = some (.halt 0 1) := by
        rw [hpc, hmapLen]
        simpa [p] using getElem?_pMultiQuery_tail (pref.map BitCodec.encode) 3 (by decide)
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero] at htime hq hsp
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      let c₁ : RAMCfg 5 := { c with pc := c.pc + 1, data := c.data.set 4 0, time := c.time + 1 }
      let c₂ : RAMCfg 5 :=
        { c₁ with pc := c.pc + 2, data := ⟨c₁.data.regs, Function.update c₁.data.mem 1 0⟩,
                  time := c.time + 2, touched := insert 1 c.touched }
      let c₃ : RAMCfg 5 := { c₂ with pc := c.pc + 3, data := c₂.data.set 1 1, time := c.time + 3 }
      let c₄ : RAMCfg 5 :=
        { c₃ with time := c.time + 5, touched := c₃.touched ∪ Finset.Ico 1 2 }
      have hs0 : ramStepWithin (spec := G) w RAMMacros.none T p c = pure (.next c₁) := by
        unfold ramStepWithin ramStep
        simp only [hp0, ramInstrPreCost, show c.time + 1 ≤ T by omega, ↓reduceIte, hb0.2,
          pure_bind, c₁]
      have hs1 : ramStepWithin (spec := G) w RAMMacros.none T p c₁ = pure (.next c₂) := by
        have h1r0 : c₁.data.regs 0 = 1 := by simp [c₁, RAMData.set, hr0]
        have h1r4 : c₁.data.regs 4 = 0 := by simp [c₁, RAMData.set]
        unfold ramStepWithin ramStep
        simp only [show c₁.pc = c.pc + 1 from rfl, hp1, ramInstrPreCost,
          show c₁.time = c.time + 1 from rfl, show c.time + 1 + 1 ≤ T by omega, ↓reduceIte,
          h1r0, h1r4, pure_bind, c₂, show c₁.touched = c.touched from rfl,
          show c.pc + 1 + 1 = c.pc + 2 by omega, show c.time + 1 + 1 = c.time + 2 by omega]
      have hs2 : ramStepWithin (spec := G) w RAMMacros.none T p c₂ = pure (.next c₃) := by
        unfold ramStepWithin ramStep
        simp only [show c₂.pc = c.pc + 2 from rfl, hp2, ramInstrPreCost,
          show c₂.time = c.time + 2 from rfl, show c.time + 2 + 1 ≤ T by omega, ↓reduceIte,
          hb1.2, pure_bind, c₃,
          show c.pc + 2 + 1 = c.pc + 3 by omega, show c.time + 2 + 1 = c.time + 3 by omega]
      have hs3 : ramStepWithin (spec := G) w RAMMacros.none T p c₃ = pure (.halt [false] c₄) := by
        have h3r0 : c₃.data.regs 0 = 1 := by simp [c₃, c₂, c₁, RAMData.set, hr0]
        have h3r1 : c₃.data.regs 1 = 1 := by simp [c₃, RAMData.set]
        have h3m1 : c₃.data.mem 1 = 0 := by simp [c₃, c₂, RAMData.set]
        have hwf1 : wordsFor w 1 = 1 := wordsFor_eq_one hw (by decide) (by decide)
        have hunp : unpackWords w c₃.data.mem 1 1 = [false] := by
          simpa [bitsToNat] using unpackWords_bitsToNat_eq hw c₃.data.mem 1 [false]
            (by decide) (by decide) h3m1
        unfold ramStepWithin ramStep
        simp only [show c₃.pc = c.pc + 3 from rfl, hp3, ramInstrPreCost,
          show c₃.time = c.time + 3 from rfl, h3r0, h3r1, hwf1,
          show c.time + 3 + (1 + 1) ≤ T by omega, ↓reduceIte,
          show Fits w (1 + 1) from hb2.2, hunp, pure_bind, c₄,
          show c.time + 3 + 1 + 1 = c.time + 5 by omega]
      have hcard2 : c₂.touched.card ≤ c.touched.card + 1 := by
        have := card_insert_le 1 c.touched; dsimp only [c₂]; omega
      have hcard4 : c₄.touched.card ≤ c.touched.card + 2 := by
        have u := Finset.card_union_le c₃.touched (Finset.Ico 1 2)
        have ci : (Finset.Ico 1 2).card = 1 := by simp
        dsimp only [c₄, c₃] at *; omega
      have hm2 : ∀ a ∈ c₂.touched, a < 2 ^ (w - 4) := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hb1.1
        · exact hmem a ha'
      have hm4 : ∀ a ∈ c₄.touched, a < 2 ^ (w - 4) := by
        intro a ha; rcases Finset.mem_union.mp ha with ha1 | ha2
        · exact hm2 a ha1
        · simp only [Finset.mem_Ico] at ha2
          have ha1 : a = 1 := by omega
          rw [ha1]; exact hb1.1
      refine ⟨?_, ?_, ?_⟩
      · have hh3 := det_halt_halts (fuel := f) (ansBudget := ansBudget)
          (memOK := fun s => ∀ a ∈ s, a < 2 ^ (w - 4))
          (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          hs3 (by dsimp only [c₃]; omega) (by dsimp only [c₃, c₂, c₁]; omega)
          (by dsimp only [c₃]; omega) hm2 (by simp [ramQueryPreOK, show c₃.pc = c.pc + 3 from rfl, hp3])
          (by dsimp only [c₄]; omega) (by dsimp only [c₄, c₃, c₂, c₁]; omega)
          (hcard4.trans hsp) hm4 ⟨false, [], rfl⟩
        have hh2 := det_step_halts hs2 (by dsimp only [c₂]; omega) (by dsimp only [c₂, c₁]; omega)
          (by omega) hm2 (by simp [ramQueryPreOK, show c₂.pc = c.pc + 2 from rfl, hp2]) hh3
        have hh1 := det_step_halts hs1 (by dsimp only [c₁]; omega) (by dsimp only [c₁]; omega)
          (by dsimp only [c₁]; omega) hmem (by simp [ramQueryPreOK, show c₁.pc = c.pc + 1 from rfl, hp1]) hh2
        exact det_step_halts hs0 (by omega) (by omega) (by omega) hmem
          (by simp [ramQueryPreOK, hp0]) hh1
      · have hc3 := det_halt_canon (fuel := f)
          (qBufOK := fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          (ansBudget := ansBudget) hs3 (by simp [show c₃.pc = c.pc + 3 from rfl, hp3])
        have hc2 := det_step_canon hs2 (by simp [show c₂.pc = c.pc + 2 from rfl, hp2]) hc3
        have hc1 := det_step_canon hs1 (by simp [show c₁.pc = c.pc + 1 from rfl, hp1]) hc2
        exact det_step_canon hs0 (by simp [hp0]) hc1
      · have hRun : ramRunWithin (spec := G) w RAMMacros.none p T (f + 4) c =
            pure (some ([false], c₄)) := by
          simp only [ramRunWithin, hs0, hs1, hs2, hs3, pure_bind]
        rw [hRun]; simp [seqQueriesComp, BitCodec.decode]
  | cons q rest ih =>
      intro fuel c hpc hr0 hr2 htime hfuel hq hsp hmem
      dsimp only
      set p := pMultiQuery (qs.map BitCodec.encode)
      obtain ⟨hq1, hq64, hqn, hqDec, hqAns⟩ := hRest q (by simp)
      set qbs := BitCodec.encode q
      set qw := wordsFor w (qbs.length + ansBudget q)
      have hSplitMap : qs.map BitCodec.encode =
          pref.map BitCodec.encode ++ qbs :: rest.map BitCodec.encode := by
        rw [← hSplit, List.map_append, List.map_cons]
      have hp0 : p[c.pc]? = some (.const 4 (bitsToNat qbs)) := by
        rw [hpc, show p = pMultiQuery (pref.map BitCodec.encode ++ qbs :: rest.map BitCodec.encode)
          by simp [p, hSplitMap],
          show pref.length = (pref.map BitCodec.encode).length from (List.length_map _).symm]
        simpa [multiQueryBlock] using getElem?_pMultiQuery_block
          (pref.map BitCodec.encode) (rest.map BitCodec.encode) qbs 0 (by decide)
      have hp1 : p[c.pc + 1]? = some (.store 0 4) := by
        rw [hpc, show p = pMultiQuery (pref.map BitCodec.encode ++ qbs :: rest.map BitCodec.encode)
          by simp [p, hSplitMap],
          show pref.length = (pref.map BitCodec.encode).length from (List.length_map _).symm]
        simpa [multiQueryBlock] using getElem?_pMultiQuery_block
          (pref.map BitCodec.encode) (rest.map BitCodec.encode) qbs 1 (by decide)
      have hp2 : p[c.pc + 2]? = some (.const 1 qbs.length) := by
        rw [hpc, show p = pMultiQuery (pref.map BitCodec.encode ++ qbs :: rest.map BitCodec.encode)
          by simp [p, hSplitMap],
          show pref.length = (pref.map BitCodec.encode).length from (List.length_map _).symm]
        simpa [multiQueryBlock] using getElem?_pMultiQuery_block
          (pref.map BitCodec.encode) (rest.map BitCodec.encode) qbs 2 (by decide)
      have hp3 : p[c.pc + 3]? = some (.query 0 1 2 3) := by
        rw [hpc, show p = pMultiQuery (pref.map BitCodec.encode ++ qbs :: rest.map BitCodec.encode)
          by simp [p, hSplitMap],
          show pref.length = (pref.map BitCodec.encode).length from (List.length_map _).symm]
        simpa [multiQueryBlock] using getElem?_pMultiQuery_block
          (pref.map BitCodec.encode) (rest.map BitCodec.encode) qbs 3 (by decide)
      simp only [List.map_cons, List.sum_cons, List.length_cons] at htime hq hsp
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
      have hb2 := bank0_fits_of_le hw (show 2 ≤ 2 ^ 22 by decide)
      have hfQVal : Fits w (bitsToNat qbs) :=
        lt_of_lt_of_le (bitsToNat_lt_pow qbs) (Nat.pow_le_pow_right (by decide) (by omega))
      have hfQLen : Fits w qbs.length := (bank0_fits_of_le hw (show qbs.length ≤ 2 ^ 22 by omega)).2
      let c₁ : RAMCfg 5 :=
        { c with pc := c.pc + 1, data := c.data.set 4 (bitsToNat qbs), time := c.time + 1 }
      let c₂ : RAMCfg 5 :=
        { c₁ with pc := c.pc + 2,
                  data := ⟨c₁.data.regs, Function.update c₁.data.mem 1 (bitsToNat qbs)⟩,
                  time := c.time + 2, touched := insert 1 c.touched }
      let c₃ : RAMCfg 5 :=
        { c₂ with pc := c.pc + 3, data := c₂.data.set 1 qbs.length, time := c.time + 3 }
      have hs0 : ramStepWithin (spec := G) w RAMMacros.none T p c = pure (.next c₁) := by
        unfold ramStepWithin ramStep
        simp only [hp0, ramInstrPreCost, show c.time + 1 ≤ T by omega, ↓reduceIte, hfQVal,
          pure_bind, c₁]
      have hs1 : ramStepWithin (spec := G) w RAMMacros.none T p c₁ = pure (.next c₂) := by
        have h1r0 : c₁.data.regs 0 = 1 := by simp [c₁, RAMData.set, hr0]
        have h1r4 : c₁.data.regs 4 = bitsToNat qbs := by simp [c₁, RAMData.set]
        unfold ramStepWithin ramStep
        simp only [show c₁.pc = c.pc + 1 from rfl, hp1, ramInstrPreCost,
          show c₁.time = c.time + 1 from rfl, show c.time + 1 + 1 ≤ T by omega, ↓reduceIte,
          h1r0, h1r4, pure_bind, c₂, show c₁.touched = c.touched from rfl,
          show c.pc + 1 + 1 = c.pc + 2 by omega, show c.time + 1 + 1 = c.time + 2 by omega]
      have hs2 : ramStepWithin (spec := G) w RAMMacros.none T p c₂ = pure (.next c₃) := by
        unfold ramStepWithin ramStep
        simp only [show c₂.pc = c.pc + 2 from rfl, hp2, ramInstrPreCost,
          show c₂.time = c.time + 2 from rfl, show c.time + 2 + 1 ≤ T by omega, ↓reduceIte,
          hfQLen, pure_bind, c₃,
          show c.pc + 2 + 1 = c.pc + 3 by omega, show c.time + 2 + 1 = c.time + 3 by omega]
      have h3r0 : c₃.data.regs 0 = 1 := by simp [c₃, c₂, c₁, RAMData.set, hr0]
      have h3r1 : c₃.data.regs 1 = qbs.length := by simp [c₃, RAMData.set]
      have h3r2 : c₃.data.regs 2 = 2 := by simp [c₃, c₂, c₁, RAMData.set, hr2]
      have h3m1 : c₃.data.mem 1 = bitsToNat qbs := by simp [c₃, c₂, RAMData.set]
      have hwfQ : wordsFor w qbs.length = 1 := wordsFor_eq_one hw hq1 hq64
      have hunpQ : unpackWords w c₃.data.mem 1 qbs.length = qbs :=
        unpackWords_bitsToNat_eq hw c₃.data.mem 1 qbs hq1 hq64 h3m1
      have hStep3 : ramStepWithin (spec := G) w RAMMacros.none T p c₃ =
          (query (spec := unifSpec + G) (.inr q) : OracleComp (unifSpec + G) (G.Range q)) >>=
            fun ans =>
              let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')
              let ws := packBits w bits
              if Fits w bits.length ∧ Fits w (2 + ws.length) ∧
                  c.time + 5 + ws.length ≤ T then
                pure (.next
                  { pc := c.pc + 4
                    data := ⟨Function.update c₃.data.regs 3 bits.length,
                      writeWords c₃.data.mem 2 ws⟩
                    time := c.time + 5 + ws.length
                    queries := c.queries + 1
                    touched := c₃.touched ∪ Finset.Ico 1 2 ∪ Finset.Ico 2 (2 + ws.length) })
              else pure .fault := by
        unfold ramStepWithin ramStep
        simp only [show c₃.pc = c.pc + 3 from rfl, hp3, ramInstrPreCost,
          show c₃.time = c.time + 3 from rfl, h3r0, h3r1, h3r2, hwfQ,
          show c.time + 3 + (1 + 1) ≤ T by omega, ↓reduceIte,
          show Fits w (1 + 1) from hb2.2, hunpQ, hqDec, bind_assoc]
        refine bind_congr fun ans => ?_
        by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ∧
            Fits w (2 + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))).length)
        · simp only [hF, true_and, and_true, ↓reduceIte, pure_bind,
            show c.time + 3 + 1 + 1 = c.time + 5 by omega,
            show c.pc + 3 + 1 = c.pc + 4 by omega, show c₃.queries = c.queries from rfl,
            show 1 + 1 = 2 from rfl]
        · have hNot : ¬ (Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')).length ∧
              Fits w (2 + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))).length) ∧
              c.time + 5 + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q'))).length ≤ T) :=
            fun h => hF ⟨h.1, h.2.1⟩
          simp only [hF, hNot, ↓reduceIte, pure_bind]
      have hcard2 : c₂.touched.card ≤ c.touched.card + 1 := by
        have := card_insert_le 1 c.touched; dsimp only [c₂]; omega
      have hm2 : ∀ a ∈ c₂.touched, a < 2 ^ (w - 4) := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hb1.1
        · exact hmem a ha'
      have hpre3 : ramQueryPreOK w p Q Sp (fun s => ∀ a ∈ s, a < 2 ^ (w - 4)) c₃ := by
        simp only [ramQueryPreOK, show c₃.pc = c.pc + 3 from rfl, hp3, h3r0, h3r1, hwfQ,
          show c₃.queries = c.queries from rfl, show 1 + 1 = 2 from rfl]
        refine ⟨by omega, ?_, ?_⟩
        · have u := Finset.card_union_le c₃.touched (Finset.Ico 1 2)
          have ci : (Finset.Ico 1 2).card = 1 := by simp
          dsimp only [c₃] at *; omega
        · intro a ha; rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact hm2 a ha1
          · simp only [Finset.mem_Ico] at ha2
            have ha1 : a = 1 := by omega
            rw [ha1]; exact hb1.1
      have hAnsOK : ∀ ans : G.Range q, ShortAnsAt G ansBudget q ans →
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')
          let ws := packBits w bits
          ws.length ≤ qw ∧
          Fits w bits.length ∧
          Fits w (2 + ws.length) ∧
          c.time + 5 + ws.length ≤ T := by
        intro ans hShort
        dsimp only
        set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')
        have hbitsLe : bits.length ≤ qbs.length + ansBudget q := hShort
        have hwsLe : (packBits w bits).length ≤ qw :=
          (packBits_length_le w bits).trans (wordsFor_mono hbitsLe)
        have hqwLe : qw ≤ qbs.length + ansBudget q + 1 := wordsFor_le_succ (by omega)
        have hqwEq : qw = wordsFor w ((BitCodec.encode q).length + ansBudget q) := rfl
        exact ⟨hwsLe, fits_of_bank0 (by omega), fits_of_bank0 (by omega), by omega⟩
      have hNext : ∀ ans : G.Range q, ShortAnsAt G ansBudget q ans →
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')
          let ws := packBits w bits
          let c' : RAMCfg 5 :=
            { pc := c.pc + 4
              data := ⟨Function.update c₃.data.regs 3 bits.length, writeWords c₃.data.mem 2 ws⟩
              time := c.time + 5 + ws.length
              queries := c.queries + 1
              touched := c₃.touched ∪ Finset.Ico 1 2 ∪ Finset.Ico 2 (2 + ws.length) }
          ramRunHaltsAt G w p T Q Sp ansBudget
            (fun s => ∀ a ∈ s, a < 2 ^ (w - 4))
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c' ∧
          ramCanonQueriesWhere G w
            (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
            p T ansBudget f c' ∧
          simulateQ (restrictAnsAt (spec := G) ansBudget)
            (ramRunWithin (spec := G) w RAMMacros.none p T f c' >>=
              fun | some (out, _) => match BitCodec.decode (α := Bool) out with
                    | some (y, _) => pure y | none => pure false
                  | none => pure false) =
            simulateQ (restrictAnsAt (spec := G) ansBudget) (seqQueriesComp G rest) := by
        intro ans hShort
        obtain ⟨hwsLe, _, _, _⟩ := hAnsOK ans hShort
        set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : G.Domain, G.Range q')
        set ws := packBits w bits
        have hNextSplit : (pref ++ [q]) ++ rest = qs := by simp [hSplit]
        have hCard' : (c₃.touched ∪ Finset.Ico 1 2 ∪ Finset.Ico 2 (2 + ws.length)).card ≤
            c.touched.card + 1 + qw := by
          have h1In : (1 : ℕ) ∈ c₃.touched := by simp [c₃, c₂]
          have hU1 : c₃.touched ∪ Finset.Ico 1 2 = c₃.touched := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ico]
            exact ⟨fun h => h.elim id (fun hx => by rw [show x = 1 by omega]; exact h1In),
              Or.inl⟩
          rw [hU1]
          have u := Finset.card_union_le c₃.touched (Finset.Ico 2 (2 + ws.length))
          have ci : (Finset.Ico 2 (2 + ws.length)).card = ws.length := by simp
          dsimp only [c₃] at *; omega
        have hMem' : ∀ a ∈ c₃.touched ∪ Finset.Ico 1 2 ∪ Finset.Ico 2 (2 + ws.length),
            a < 2 ^ (w - 4) := by
          have hqwLe : qw ≤ qbs.length + ansBudget q + 1 := wordsFor_le_succ (by omega)
          intro a ha
          rcases Finset.mem_union.mp ha with ha12 | ha3
          · rcases Finset.mem_union.mp ha12 with ha1 | ha2
            · exact hm2 a ha1
            · simp only [Finset.mem_Ico] at ha2
              have ha1 : a = 1 := by omega
              rw [ha1]; exact hb1.1
          · simp only [Finset.mem_Ico] at ha3; omega
        have hqwEq : qw = wordsFor w ((BitCodec.encode q).length + ansBudget q) := rfl
        exact ih (pref ++ [q]) hNextSplit
          (fun q' hq' => hRest q' (by simp [hq'])) f _
          (by simp [hpc]; omega)
          (by simp [h3r0])
          (by simp [h3r2])
          (by dsimp only [ws] at hwsLe ⊢; omega)
          (by dsimp only; omega)
          (by dsimp only; omega)
          (by dsimp only [ws] at hCard' ⊢; omega)
          hMem'
      refine ⟨?_, ?_, ?_⟩
      · have hh3 : ramRunHaltsAt G w p T Q Sp ansBudget
            (fun s => ∀ a ∈ s, a < 2 ^ (w - 4))
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (f + 1) c₃ := by
          refine ⟨by dsimp only [c₃]; omega, by dsimp only [c₃, c₂, c₁]; omega,
            by dsimp only [c₃]; omega, hm2, hpre3, fun st hst => ?_⟩
          rw [hStep3, mem_supportAnsAt_query_bind_gen] at hst
          obtain ⟨ans, hShort, hst'⟩ := hst
          obtain ⟨_, hf1, hf2, htLim⟩ := hAnsOK ans hShort
          dsimp only at hst'
          simp only [hf1, hf2, htLim, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hst'
          subst hst'
          exact (hNext ans hShort).1
        have hh2 := det_step_halts hs2 (by dsimp only [c₂]; omega) (by dsimp only [c₂, c₁]; omega)
          (by omega) hm2 (by simp [ramQueryPreOK, show c₂.pc = c.pc + 2 from rfl, hp2]) hh3
        have hh1 := det_step_halts hs1 (by dsimp only [c₁]; omega) (by dsimp only [c₁]; omega)
          (by dsimp only [c₁]; omega) hmem (by simp [ramQueryPreOK, show c₁.pc = c.pc + 1 from rfl, hp1]) hh2
        exact det_step_halts hs0 (by omega) (by omega) (by omega) hmem
          (by simp [ramQueryPreOK, hp0]) hh1
      · have hc3 : ramCanonQueriesWhere G w
            (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
            p T ansBudget (f + 1) c₃ := by
          refine ⟨?_, fun st hst => ?_⟩
          · simp only [show c₃.pc = c.pc + 3 from rfl, hp3, h3r0, h3r1, hunpQ]
            intro _; exact ⟨hqn, q, rfl⟩
          · rw [hStep3, mem_supportAnsAt_query_bind_gen] at hst
            obtain ⟨ans, hShort, hst'⟩ := hst
            obtain ⟨_, hf1, hf2, htLim⟩ := hAnsOK ans hShort
            dsimp only at hst'
            simp only [hf1, hf2, htLim, and_self, ↓reduceIte, supportAnsAt, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hst'
            subst hst'
            exact (hNext ans hShort).2.1
        have hc2 := det_step_canon hs2 (by simp [show c₂.pc = c.pc + 2 from rfl, hp2]) hc3
        have hc1 := det_step_canon hs1 (by simp [show c₁.pc = c.pc + 1 from rfl, hp1]) hc2
        exact det_step_canon hs0 (by simp [hp0]) hc1
      · have hRun3 : ramRunWithin (spec := G) w RAMMacros.none p T (f + 4) c =
            (do match ← ramStepWithin (spec := G) w RAMMacros.none T p c₃ with
                | .next c' => ramRunWithin (spec := G) w RAMMacros.none p T f c'
                | .halt out c' => pure (some (out, c'))
                | .fault => pure none) := by
          simp only [ramRunWithin, hs0, hs1, hs2, pure_bind]
          refine bind_congr fun st => ?_
          cases st <;> rfl
        rw [hRun3, hStep3, bind_assoc, bind_assoc, seqQueriesComp,
          simulateQ_restrictAnsAt_query_bind, simulateQ_restrictAnsAt_query_bind]
        refine bind_congr fun ⟨ans, hShort⟩ => ?_
        obtain ⟨_, hf1, hf2, htLim⟩ := hAnsOK ans hShort
        dsimp only
        simp only [hf1, hf2, htLim, and_self, ↓reduceIte, pure_bind]
        exact (hNext ans hShort).2.2

/-- **Generic multi-query `GameAdvRAMWithinAt` witness:** for any oracle `G`, per-query
`ansBudget`, and list `qs` of single-word (`1 ≤ |encode q| ≤ 64`) canonical queries,
`seqQueriesComp G qs` is realized by `pMultiQuery (qs.map BitCodec.encode)` in time
`7 + ∑_{q ∈ qs} (5 + wordsFor w (|encode q| + ansBudget q))`, `qs.length` queries, and
`ramProgramBits (pMultiQuery (qs.map BitCodec.encode)) + 1` description bits on addresses
`< 2 ^ (w - 4) ≤ addrBound`. -/
theorem gameAdvRAMWithinAt_seqQueries {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w n T Q D : ℕ} (ansBudget : G.Domain → ℕ) (qs : List G.Domain)
    (hw : 64 ≤ w) (hBank : 2 ^ (w - 4) ≤ addrBound)
    (hQs : ∀ q ∈ qs, 1 ≤ (BitCodec.encode q).length ∧ (BitCodec.encode q).length ≤ 64 ∧
      (BitCodec.encode q).length ≤ n ∧
      BitCodec.decode (α := G.Domain) (BitCodec.encode q) = some (q, []) ∧
      (BitCodec.encode q).length + ansBudget q + 4 < 2 ^ (w - 4))
    (hT : 7 + (qs.map fun q => 5 + wordsFor w ((BitCodec.encode q).length + ansBudget q)).sum ≤ T)
    (hQ : qs.length ≤ Q)
    (hD : ramProgramBits (pMultiQuery (qs.map BitCodec.encode)) + 1 ≤ D) :
    GameAdvRAMWithinAt G addrBound w n ansBudget T Q D (seqQueriesComp G qs) := by
  set p := pMultiQuery (qs.map BitCodec.encode)
  set Sp := 3 + (qs.map fun q => 1 + wordsFor w ((BitCodec.encode q).length + ansBudget q)).sum
  refine ⟨⟨Sp, 5, p, false, ?_, fun () _ => ?_⟩,
    allQueriesFit_seqQueriesComp G n qs (fun q hq => (hQs q hq).2.2.1)⟩
  · have hf : (BitCodec.encode false).length = 1 := rfl
    omega
  · obtain ⟨f, rfl⟩ : ∃ f, T = f + 2 := ⟨T - 2, by omega⟩
    have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
    have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
    have hb2 := bank0_fits_of_le hw (show 2 ≤ 2 ^ 22 by decide)
    let c₀ : RAMCfg 5 :=
      { pc := 0
        data := ⟨(RAMSnapshot.empty 5).data.regs, writeWords (RAMSnapshot.empty 5).data.mem 0 [0]⟩
        time := 0
        queries := 0
        touched := Finset.range 1 }
    have hwf0 : wordsFor w 0 = 0 := by
      unfold wordsFor
      split_ifs with h
      · rfl
      · exact Nat.div_eq_of_lt (by omega)
    have hpkNil : packBits w [] = [] := by simp [packBits, hwf0, packBitsAux]
    have hLoad : ramLoad w (RAMSnapshot.empty 5) (BitCodec.encode ()) = some c₀ := by
      simp [ramLoad, BitCodec.encode, hpkNil, hb0.2, hb1.2, RAMSnapshot.empty, c₀]
    let c₁ : RAMCfg 5 := { c₀ with pc := 1, data := c₀.data.set 0 1, time := 1 }
    let c₂ : RAMCfg 5 := { c₁ with pc := 2, data := c₁.data.set 2 2, time := 2 }
    have hp0 : p[0]? = some (.const 0 1) := by simp [p, pMultiQuery]
    have hp1 : p[1]? = some (.const 2 2) := by simp [p, pMultiQuery]
    have hs0 : ramStepWithin (spec := G) w RAMMacros.none (f + 2) p c₀ = pure (.next c₁) := by
      unfold ramStepWithin ramStep
      simp only [show c₀.pc = 0 from rfl, hp0, ramInstrPreCost,
        show c₀.time = 0 from rfl, show 0 + 1 ≤ f + 2 by omega, ↓reduceIte, hb1.2, pure_bind, c₁]
    have hs1 : ramStepWithin (spec := G) w RAMMacros.none (f + 2) p c₁ = pure (.next c₂) := by
      unfold ramStepWithin ramStep
      simp only [show c₁.pc = 1 from rfl, hp1, ramInstrPreCost,
        show c₁.time = 1 from rfl, show 1 + 1 ≤ f + 2 by omega, ↓reduceIte, hb2.2, pure_bind, c₂]
    have hm0 : ∀ a ∈ c₀.touched, a < 2 ^ (w - 4) := by
      intro a ha; simp only [c₀, Finset.mem_range] at ha
      have ha0 : a = 0 := by omega
      rw [ha0]; exact hb0.1
    have hcard0 : c₀.touched.card = 1 := by simp [c₀]
    obtain ⟨hH2, hC2, hE2⟩ := pMultiQuery_loop_ind G (w := w) (n := n) (T := f + 2) (Q := Q) (Sp := Sp)
      ansBudget hw qs [] qs rfl hQs f c₂
      rfl (by simp [c₂, c₁, RAMData.set]) (by simp [c₂, RAMData.set])
      (by dsimp only [c₂]; omega) (by dsimp only [c₂]; omega)
      (by dsimp only [c₂, c₁, c₀]; omega) (by dsimp only [c₂, c₁, Sp]; omega) hm0
    refine ⟨ramPhaseHaltsStepAt_mono_memOK (memOK₁ := fun s => ∀ a ∈ s, a < 2 ^ (w - 4))
      (fun _ hm a ha => lt_of_lt_of_le (hm a ha) hBank) ?_,
      ?_, ?_⟩
    · refine ⟨c₀, hLoad, ?_⟩
      have hH1 := det_step_halts (ansBudget := ansBudget) hs1
        (by dsimp only [c₁]; omega) (by dsimp only [c₁, c₀]; omega)
        (by dsimp only [c₁, Sp]; omega) hm0 (by simp [ramQueryPreOK, show c₁.pc = 1 from rfl, hp1])
        hH2
      exact det_step_halts (ansBudget := ansBudget) hs0
        (by dsimp only [c₀]; omega) (by dsimp only [c₀]; omega)
        (by dsimp only [Sp]; omega) hm0 (by simp [ramQueryPreOK, show c₀.pc = 0 from rfl, hp0])
        hH1
    · intro c₀' hc₀'
      have hEq : c₀' = c₀ := Option.some.inj (hc₀'.symm.trans hLoad)
      subst hEq
      have hC1 := det_step_canon (ansBudget := ansBudget) hs1
        (by simp [show c₁.pc = 1 from rfl, hp1]) hC2
      exact det_step_canon (ansBudget := ansBudget) hs0
        (by simp [show c₀.pc = 0 from rfl, hp0]) hC1
    · unfold eqOnAnsAt evalOracleRAM
      have hPhaseEq : ramRunPhase (spec := G) w RAMMacros.none p (f + 2) (RAMSnapshot.empty 5)
          (BitCodec.encode ()) = ramRunWithin (spec := G) w RAMMacros.none p (f + 2) f c₂ := by
        simp only [ramRunPhase, hLoad, ramRunWithin, hs0, hs1, pure_bind]
      rw [hPhaseEq, ← hE2]
      refine congrArg (simulateQ _) (bind_congr fun x => ?_)
      rcases x with _ | ⟨out, _⟩
      · rfl
      · dsimp only
        cases BitCodec.decode (α := Bool) out <;> rfl

/-! ### Explicit single-word `BitCodec` round-trips for the concrete `w = 64` 4-query witnesses -/

private theorem enc_keyInd_init0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.encode (KeyIndQuery.initPrin ⟨0, h0⟩ : KeyIndQuery S) = [false, false, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_keyInd_init0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [false, false, false, false] =
      some (.initPrin ⟨0, h0⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h0]

private theorem enc_keyInd_init1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.encode (KeyIndQuery.initPrin ⟨1, h1⟩ : KeyIndQuery S) =
      [false, false, true, true, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_keyInd_init1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [false, false, true, true, false, false] =
      some (.initPrin ⟨1, h1⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h1]

private theorem enc_keyInd_corr0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.encode (KeyIndQuery.corruptIK ⟨0, h0⟩ : KeyIndQuery S) =
      [true, true, false, false, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_keyInd_corr0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [true, true, false, false, false, false] =
      some (.corruptIK ⟨0, h0⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h0]

private theorem enc_keyInd_roNil (S : Setup) :
    BitCodec.encode (KeyIndQuery.roQuery [] : KeyIndQuery S) =
      [true, true, true, false, true, false, true, true, false, false, false] := by
  simp [BitCodec.encode, enc, natToBits, instBitCodecList.encodeList]

private theorem dec_keyInd_roNil (S : Setup) :
    BitCodec.decode (α := KeyIndQuery S)
      [true, true, true, false, true, false, true, true, false, false, false] =
      some (.roQuery [], []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat,
    instBitCodecList.decodeList]

private theorem enc_start0 (S : Setup) (h0 : 0 < S.N_id) (hi0 : 0 < S.N_send_opk) :
    BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, h0⟩ ⟨0, hi0⟩) : BHDRCtlQuery S) =
      [false, false, false, false, false, false] := by
  simp [BitCodec.encode, CryptoVerification.E2E.bhCtlUnStart, enc, natToBits]

private theorem dec_start0 (S : Setup) (h0 : 0 < S.N_id) (hi0 : 0 < S.N_send_opk) :
    BitCodec.decode (α := BHDRCtlQuery S) [false, false, false, false, false, false] =
      some (.startDR (.sendOPK ⟨0, h0⟩ ⟨0, hi0⟩), []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h0, hi0]

private theorem enc_start1 (S : Setup) (h1 : 1 < S.N_id) (hi0 : 0 < S.N_send_opk) :
    BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨1, h1⟩ ⟨0, hi0⟩) : BHDRCtlQuery S) =
      [false, false, true, true, false, false, false, false] := by
  simp [BitCodec.encode, CryptoVerification.E2E.bhCtlUnStart, enc, natToBits]

private theorem dec_start1 (S : Setup) (h1 : 1 < S.N_id) (hi0 : 0 < S.N_send_opk) :
    BitCodec.decode (α := BHDRCtlQuery S)
      [false, false, true, true, false, false, false, false] =
      some (.startDR (.sendOPK ⟨1, h1⟩ ⟨0, hi0⟩), []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h1, hi0]

private theorem enc_sess_delivB :
    BitCodec.encode ((.inl (.inl (.inr (Party.B, [])))) : (SessGA 64).Domain) =
      [false, false, true, true, false] := by
  simp [BitCodec.encode, instBitCodecList.encodeList]

private theorem dec_sess_delivB :
    BitCodec.decode (α := (SessGA 64).Domain) [false, false, true, true, false] =
      some (.inl (.inl (.inr (Party.B, []))), []) := by
  simp [BitCodec.decode, instBitCodecList.decodeList]

private theorem enc_sess_delivA :
    BitCodec.encode ((.inl (.inl (.inr (Party.A, [])))) : (SessGA 64).Domain) =
      [false, false, true, false, false] := by
  simp [BitCodec.encode, instBitCodecList.encodeList]

private theorem dec_sess_delivA :
    BitCodec.decode (α := (SessGA 64).Domain) [false, false, true, false, false] =
      some (.inl (.inl (.inr (Party.A, []))), []) := by
  simp [BitCodec.decode, instBitCodecList.decodeList]

private theorem enc_sess_injB :
    BitCodec.encode ((.inl (.inr (Party.B, []))) : (SessGA 64).Domain) =
      [false, true, true, false] := by
  simp [BitCodec.encode, instBitCodecList.encodeList]

private theorem dec_sess_injB :
    BitCodec.decode (α := (SessGA 64).Domain) [false, true, true, false] =
      some (.inl (.inr (Party.B, [])), []) := by
  simp [BitCodec.decode, instBitCodecList.decodeList]

private theorem enc_sess_injA :
    BitCodec.encode ((.inl (.inr (Party.A, []))) : (SessGA 64).Domain) =
      [false, true, false, false] := by
  simp [BitCodec.encode, instBitCodecList.encodeList]

private theorem dec_sess_injA :
    BitCodec.decode (α := (SessGA 64).Domain) [false, true, false, false] =
      some (.inl (.inr (Party.A, [])), []) := by
  simp [BitCodec.decode, instBitCodecList.decodeList]

/-- Concrete 4-query Session query list (`deliver B`, `inject B`, `deliver A`, `inject A`) at `ℓ = 64`. -/
def w64SessionFourQueries : List (SessGA 64).Domain :=
  [.inl (.inl (.inr (Party.B, []))),
   .inl (.inr (Party.B, [])),
   .inl (.inl (.inr (Party.A, []))),
   .inl (.inr (Party.A, []))]

/-- Concrete 4-query lightweight CLI query list (`startDR`, `deliver B`, `inject B`, `deliver A`) at
`setupW64, ℓ = 64`. -/
def w64CliFourQueriesSmallT : List (BhCliGA setupW64 64).Domain :=
  [.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))),
   .inr (0, .inl (.inl (.inr (Party.B, [])))),
   .inr (0, .inl (.inr (Party.B, []))),
   .inr (0, .inl (.inl (.inr (Party.A, []))))]

/-- Concrete 4-query mixed CLI query list (`initPrin`, `startDR`, `deliver B`, `inject B`) at
`setupW64, ℓ = 64`. -/
def w64CliFourQueriesMixed : List (BhCliGA setupW64 64).Domain :=
  [.inl (.inl (.initPrin ⟨0, by decide⟩)),
   .inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))),
   .inr (0, .inl (.inl (.inr (Party.B, [])))),
   .inr (0, .inl (.inr (Party.B, [])))]

/-- Concrete 4-query CLI query list (`startDR`, `deliver B`, `inject B`, `transmit A`) at
`setupW64, ℓ = 4` (verifying that tightened `cliGameAnsBudget` on `transmit`/`chall` admits
`transmit` queries at `T_A = 1024`). -/
def w64CliFourQueriesTransmit : List (BhCliGA setupW64 4).Domain :=
  [.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))),
   .inr (0, .inl (.inl (.inr (Party.B, [])))),
   .inr (0, .inl (.inr (Party.B, []))),
   .inr (0, .inl (.inl (.inl (.inl (Party.A, List.Vector.replicate 4 (0 : BitVec 8), none)))))]

/-- Concrete 4-query Model query list (`initPrin 0`, `initPrin 1`, `startDR 0`, `startDR 1`) at
`setupW64, ℓ = 64`. -/
def w64ModelFourQueries : List (BhGA setupW64 64).Domain :=
  [.inl (.inl (.initPrin ⟨0, by decide⟩)),
   .inl (.inl (.initPrin ⟨1, by decide⟩)),
   .inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))),
   .inl (.inr (.startDR (.sendOPK ⟨1, by decide⟩ ⟨0, by decide⟩)))]

/-- Concrete 4-query Model SM (`deliver`/`inject`) query list at `setupW64, ℓ = 64`. -/
def w64ModelFourQueriesDeliverInject : List (BhGA setupW64 64).Domain :=
  [.inr (0, .inl (.inl (.inr (Party.B, [])))),
   .inr (0, .inl (.inr (Party.B, []))),
   .inr (0, .inl (.inl (.inr (Party.A, [])))),
   .inr (0, .inl (.inr (Party.A, [])))]

/-- Concrete 4-query mixed Model query list (`initPrin`, `startDR`, `deliver B`, `inject B`) at
`setupW64, ℓ = 64`. -/
def w64ModelFourQueriesMixed : List (BhGA setupW64 64).Domain :=
  [.inl (.inl (.initPrin ⟨0, by decide⟩)),
   .inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))),
   .inr (0, .inl (.inl (.inr (Party.B, [])))),
   .inr (0, .inl (.inr (Party.B, [])))]

/-- Concrete 4-query L1 PQXDH `KeyInd` query list at `setupW64`. -/
def w64PqxdhFourQueries : List (keyIndSpec setupW64).Domain :=
  [.initPrin ⟨0, by decide⟩,
   .corruptIK ⟨0, by decide⟩,
   .initPrin ⟨1, by decide⟩,
   .roQuery []]

/-- **4-query Session non-vacuity witness at `w = 64, T_A = 1024, D_A = 1024`:** under per-query
`sessGameAnsBudget 64 1`, a genuine 4-query Session adversary (`¬ IsQueryBoundP _ _ 3`, actual step
count `127 ≤ 1024`) is admitted directly by `GameAdvRAMWithinAt` (avoiding the uniform `2 ^ 28`
`4.19M`-step/query 0-query trap). -/
theorem w64_session_fourQuery_smallT :
    ∃ oa : OracleComp (unifSpec + SessGA 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (SessGA 64) (4 * 2 ^ (64 - 4)) 64 (2 ^ 16)
        (sessGameAnsBudget 64 1) 1024 4 1024 oa := by
  have hMap : w64SessionFourQueries.map BitCodec.encode =
      [[false, false, true, true, false], [false, true, true, false],
       [false, false, true, false, false], [false, true, false, false]] := by
    simp [w64SessionFourQueries, enc_sess_delivB, enc_sess_injB, enc_sess_delivA, enc_sess_injA]
  refine ⟨seqQueriesComp (SessGA 64) w64SessionFourQueries,
    not_isQueryBoundP_seqQueriesComp_lt (SessGA 64) w64SessionFourQueries
      (by intro q hq; simp only [w64SessionFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (SessGA 64) (sessGameAnsBudget 64 1) w64SessionFourQueries
      (by decide) (by decide) ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64SessionFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [enc_sess_delivB, dec_sess_delivB]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_sess_injB, dec_sess_injB]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_sess_delivA, dec_sess_delivA]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_sess_injA, dec_sess_injA]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64SessionFourQueries, List.map_cons, List.map_nil,
      enc_sess_delivB, enc_sess_injB, enc_sess_delivA, enc_sess_injA]
    decide

/-- **4-query CLI non-vacuity witness at `w = 64, T_A = 1024, D_A = 1024`:** under per-query
`cliGameAnsBudget setupW64 64 1`, a genuine 4-query CLI adversary (`startDR`, `deliver`, `inject`,
`deliver`, `¬ IsQueryBoundP _ _ 3`, actual step count `111 ≤ 1024`) is admitted directly by
`GameAdvRAMWithinBudget`. -/
theorem w64_cli_fourQuery_smallT :
    ∃ oa : OracleComp (unifSpec + BhCliGA setupW64 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinBudget (BhCliGA setupW64 64) 64 (2 ^ 16)
        (cliGameAnsBudget setupW64 64 1) 1024 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))) :
      (BhCliGA setupW64 64).Domain) = [false, true, false, false, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start0]
  have hd0 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [false, true, false, false, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start0]; rfl
  have he1 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.B, [])))) :
      (BhCliGA setupW64 64).Domain) = [true, false, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd1 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [true, false, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inl (.inr (Party.B, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he2 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.B, []))) :
      (BhCliGA setupW64 64).Domain) = [true, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd2 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [true, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inr (Party.B, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he3 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.A, [])))) :
      (BhCliGA setupW64 64).Domain) = [true, false, false, false, false, true, false, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd3 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [true, false, false, false, false, true, false, false] =
      some (.inr (0, .inl (.inl (.inr (Party.A, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have hMap : w64CliFourQueriesSmallT.map BitCodec.encode =
      [[false, true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true, false],
       [true, false, false, false, true, true, false],
       [true, false, false, false, false, true, false, false]] := by
    simp [w64CliFourQueriesSmallT, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhCliGA setupW64 64) w64CliFourQueriesSmallT,
    not_isQueryBoundP_seqQueriesComp_lt (BhCliGA setupW64 64) w64CliFourQueriesSmallT
      (by intro q hq; simp only [w64CliFourQueriesSmallT, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhCliGA setupW64 64) (cliGameAnsBudget setupW64 64 1)
      w64CliFourQueriesSmallT (by decide) le_rfl ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64CliFourQueriesSmallT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64CliFourQueriesSmallT, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query mixed (`KeyInd` + `startDR` + `deliver` + `inject`) CLI witness at `w = 64, T_A = 10 ^ 4`:**
admitted directly by `GameAdvRAMWithinBudget` (`2,135 ≤ 10 ^ 4` steps vs `16.78M` under uniform `2 ^ 28`). -/
theorem w64_cli_fourQuery_mixed_10k :
    ∃ oa : OracleComp (unifSpec + BhCliGA setupW64 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinBudget (BhCliGA setupW64 64) 64 (2 ^ 16)
        (cliGameAnsBudget setupW64 64 1) (10 ^ 4) 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.initPrin ⟨0, by decide⟩)) :
      (BhCliGA setupW64 64).Domain) = [false, false, false, false, false, false] := by
    change false :: false :: BitCodec.encode (KeyIndQuery.initPrin ⟨0, by decide⟩ :
      KeyIndQuery setupW64) = _
    rw [enc_keyInd_init0]
  have hd0 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [false, false, false, false, false, false] =
      some (.inl (.inl (.initPrin ⟨0, by decide⟩)), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := KeyIndQuery setupW64) _)) = _
    rw [dec_keyInd_init0]; rfl
  have he1 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))) :
      (BhCliGA setupW64 64).Domain) = [false, true, false, false, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start0]
  have hd1 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [false, true, false, false, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start0]; rfl
  have he2 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.B, [])))) :
      (BhCliGA setupW64 64).Domain) = [true, false, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd2 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [true, false, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inl (.inr (Party.B, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he3 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.B, []))) :
      (BhCliGA setupW64 64).Domain) = [true, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd3 : BitCodec.decode (α := (BhCliGA setupW64 64).Domain)
      [true, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inr (Party.B, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have hMap : w64CliFourQueriesMixed.map BitCodec.encode =
      [[false, false, false, false, false, false],
       [false, true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true, false],
       [true, false, false, false, true, true, false]] := by
    simp [w64CliFourQueriesMixed, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhCliGA setupW64 64) w64CliFourQueriesMixed,
    not_isQueryBoundP_seqQueriesComp_lt (BhCliGA setupW64 64) w64CliFourQueriesMixed
      (by intro q hq; simp only [w64CliFourQueriesMixed, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨.noneResp⟩
          · exact ⟨none⟩
          · exact ⟨none⟩
          · exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhCliGA setupW64 64) (cliGameAnsBudget setupW64 64 1)
      w64CliFourQueriesMixed (by decide) le_rfl ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64CliFourQueriesMixed, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64CliFourQueriesMixed, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query CLI `transmit` witness at `w = 64, ℓ = 4, T_A = 1024, D_A = 1024`:** under tightened
`cliGameAnsBudget setupW64 4 1` (`18 * 4 + 2 ^ 15 = 32,840` bits = `514` words on `transmit`),
a genuine 4-query CLI adversary (`startDR`, `deliver B`, `inject B`, `transmit A`,
`¬ IsQueryBoundP _ _ 3`, `600 ≤ 1024` steps vs `1,049,088` words previously) is admitted directly
by `GameAdvRAMWithinBudget`. -/
theorem w64_cli_fourQuery_transmit_smallT :
    ∃ oa : OracleComp (unifSpec + BhCliGA setupW64 4) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinBudget (BhCliGA setupW64 4) 64 (2 ^ 16)
        (cliGameAnsBudget setupW64 4 1) 1024 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))) :
      (BhCliGA setupW64 4).Domain) = [false, true, false, false, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start0]
  have hd0 : BitCodec.decode (α := (BhCliGA setupW64 4).Domain)
      [false, true, false, false, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start0]; rfl
  have he1 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.B, [])))) :
      (BhCliGA setupW64 4).Domain) = [true, false, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd1 : BitCodec.decode (α := (BhCliGA setupW64 4).Domain)
      [true, false, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inl (.inr (Party.B, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he2 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.B, []))) :
      (BhCliGA setupW64 4).Domain) = [true, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd2 : BitCodec.decode (α := (BhCliGA setupW64 4).Domain)
      [true, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inr (Party.B, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he3 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inl (.inl (Party.A, List.Vector.replicate 4 (0 : BitVec 8), none))))) :
      (BhCliGA setupW64 4).Domain) = true :: List.replicate 40 false := by
    simp [BitCodec.encode, natToBits, List.Vector.replicate, List.Vector.toList, List.replicate]
  have hd3 : BitCodec.decode (α := (BhCliGA setupW64 4).Domain)
      (true :: List.replicate 40 false) =
      some (.inr (0, .inl (.inl (.inl (.inl (Party.A, List.Vector.replicate 4 (0 : BitVec 8), none))))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat,
      _root_.MainSecurity.instBitCodecVector.decodeVector, List.Vector.replicate, List.replicate]
    rfl
  have hMap : w64CliFourQueriesTransmit.map BitCodec.encode =
      [[false, true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true, false],
       [true, false, false, false, true, true, false],
       true :: List.replicate 40 false] := by
    simp only [w64CliFourQueriesTransmit, List.map_cons, List.map_nil, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhCliGA setupW64 4) w64CliFourQueriesTransmit,
    not_isQueryBoundP_seqQueriesComp_lt (BhCliGA setupW64 4) w64CliFourQueriesTransmit
      (by intro q hq; simp only [w64CliFourQueriesTransmit, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhCliGA setupW64 4) (cliGameAnsBudget setupW64 4 1)
      w64CliFourQueriesTransmit (by decide) le_rfl ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64CliFourQueriesTransmit, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64CliFourQueriesTransmit, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query Model (`KeyInd` + `startDR`) non-vacuity witness at `w = 64, T_A = 10 ^ 4, D_A = 1024`:**
under per-query `modelGameAnsBudget setupW64 64 1`, a genuine 4-query Model adversary
(`¬ IsQueryBoundP _ _ 3`, `8,223 ≤ 10 ^ 4` steps) is admitted directly by `GameAdvRAMWithinAt`. -/
theorem w64_model_fourQuery_10k :
    ∃ oa : OracleComp (unifSpec + BhGA setupW64 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (BhGA setupW64 64) (2 * 2 ^ (64 - 4)) 64 (2 ^ 16)
        (modelGameAnsBudget setupW64 64 1) (10 ^ 4) 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.initPrin ⟨0, by decide⟩)) :
      (BhGA setupW64 64).Domain) = [false, false, false, false, false, false] := by
    change false :: false :: BitCodec.encode (KeyIndQuery.initPrin ⟨0, by decide⟩ :
      KeyIndQuery setupW64) = _
    rw [enc_keyInd_init0]
  have hd0 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, false, false, false, false, false] =
      some (.inl (.inl (.initPrin ⟨0, by decide⟩)), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := KeyIndQuery setupW64) _)) = _
    rw [dec_keyInd_init0]; rfl
  have he1 : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.initPrin ⟨1, by decide⟩)) :
      (BhGA setupW64 64).Domain) = [false, false, false, false, true, true, false, false] := by
    change false :: false :: BitCodec.encode (KeyIndQuery.initPrin ⟨1, by decide⟩ :
      KeyIndQuery setupW64) = _
    rw [enc_keyInd_init1]
  have hd1 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, false, false, false, true, true, false, false] =
      some (.inl (.inl (.initPrin ⟨1, by decide⟩)), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := KeyIndQuery setupW64) _)) = _
    rw [dec_keyInd_init1]; rfl
  have he2 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))) :
      (BhGA setupW64 64).Domain) = [false, true, false, false, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start0]
  have hd2 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, true, false, false, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start0]; rfl
  have he3 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨1, by decide⟩ ⟨0, by decide⟩))) :
      (BhGA setupW64 64).Domain) = [false, true, false, false, true, true, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨1, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start1]
  have hd3 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, true, false, false, true, true, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨1, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start1]; rfl
  have hMap : w64ModelFourQueries.map BitCodec.encode =
      [[false, false, false, false, false, false],
       [false, false, false, false, true, true, false, false],
       [false, true, false, false, false, false, false, false],
       [false, true, false, false, true, true, false, false, false, false]] := by
    simp [w64ModelFourQueries, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhGA setupW64 64) w64ModelFourQueries,
    not_isQueryBoundP_seqQueriesComp_lt (BhGA setupW64 64) w64ModelFourQueries
      (by intro q hq; simp only [w64ModelFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨.noneResp⟩
          · exact ⟨.noneResp⟩
          · exact ⟨none⟩
          · exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhGA setupW64 64) (modelGameAnsBudget setupW64 64 1)
      w64ModelFourQueries (by decide) (by decide) ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64ModelFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64ModelFourQueries, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query Model SM (`deliver`/`inject`) non-vacuity witness at `w = 64, T_A = 1024, D_A = 1024`:**
under split per-query `modelGameAnsBudget setupW64 64 1` (`8 * 64 + 1024 + 4 = 1540` bits = `25`
words on `deliver`/`inject`), a genuine 4-query Model SM adversary (`deliver B`, `inject B`,
`deliver A`, `inject A`, `¬ IsQueryBoundP _ _ 3`, `131 ≤ 1024` steps vs `4.19M` previously) is
admitted directly by `GameAdvRAMWithinAt`. -/
theorem w64_model_fourQuery_deliverInject_smallT :
    ∃ oa : OracleComp (unifSpec + BhGA setupW64 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (BhGA setupW64 64) (2 * 2 ^ (64 - 4)) 64 (2 ^ 16)
        (modelGameAnsBudget setupW64 64 1) 1024 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.B, [])))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd0 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inl (.inr (Party.B, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he1 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.B, []))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd1 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inr (Party.B, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he2 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.A, [])))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, false, true, false, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd2 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, false, true, false, false] =
      some (.inr (0, .inl (.inl (.inr (Party.A, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he3 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.A, []))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, true, false, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd3 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, true, false, false] =
      some (.inr (0, .inl (.inr (Party.A, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have hMap : w64ModelFourQueriesDeliverInject.map BitCodec.encode =
      [[true, false, false, false, false, true, true, false],
       [true, false, false, false, true, true, false],
       [true, false, false, false, false, true, false, false],
       [true, false, false, false, true, false, false]] := by
    simp [w64ModelFourQueriesDeliverInject, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhGA setupW64 64) w64ModelFourQueriesDeliverInject,
    not_isQueryBoundP_seqQueriesComp_lt (BhGA setupW64 64) w64ModelFourQueriesDeliverInject
      (by intro q hq; simp only [w64ModelFourQueriesDeliverInject, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhGA setupW64 64) (modelGameAnsBudget setupW64 64 1)
      w64ModelFourQueriesDeliverInject (by decide) (by decide) ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64ModelFourQueriesDeliverInject, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64ModelFourQueriesDeliverInject, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query mixed (`KeyInd` + `startDR` + `deliver` + `inject`) Model witness at `w = 64, T_A = 10 ^ 4`:**
under split per-query `modelGameAnsBudget setupW64 64 1`, a genuine 4-query Model adversary
combining handshake, DR control, `deliver`, and `inject` (`¬ IsQueryBoundP _ _ 3`, `4,177 ≤ 10 ^ 4`
steps) is admitted directly by `GameAdvRAMWithinAt`. -/
theorem w64_model_fourQuery_mixed_10k :
    ∃ oa : OracleComp (unifSpec + BhGA setupW64 64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (BhGA setupW64 64) (2 * 2 ^ (64 - 4)) 64 (2 ^ 16)
        (modelGameAnsBudget setupW64 64 1) (10 ^ 4) 4 1024 oa := by
  have he0 : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.initPrin ⟨0, by decide⟩)) :
      (BhGA setupW64 64).Domain) = [false, false, false, false, false, false] := by
    change false :: false :: BitCodec.encode (KeyIndQuery.initPrin ⟨0, by decide⟩ :
      KeyIndQuery setupW64) = _
    rw [enc_keyInd_init0]
  have hd0 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, false, false, false, false, false] =
      some (.inl (.inl (.initPrin ⟨0, by decide⟩)), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := KeyIndQuery setupW64) _)) = _
    rw [dec_keyInd_init0]; rfl
  have he1 : BitCodec.encode (Sum.inl (Sum.inr (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))) :
      (BhGA setupW64 64).Domain) = [false, true, false, false, false, false, false, false] := by
    change false :: true :: BitCodec.encode (BHDRCtlQuery.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩) :
      BHDRCtlQuery setupW64) = _
    rw [enc_start0]
  have hd1 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [false, true, false, false, false, false, false, false] =
      some (.inl (.inr (.startDR (.sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩))), []) := by
    show Option.map _ (Option.map _ (BitCodec.decode (α := BHDRCtlQuery setupW64) _)) = _
    rw [dec_start0]; rfl
  have he2 : BitCodec.encode (Sum.inr (0, .inl (.inl (.inr (Party.B, [])))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd2 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inl (.inr (Party.B, [])))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have he3 : BitCodec.encode (Sum.inr (0, .inl (.inr (Party.B, []))) :
      (BhGA setupW64 64).Domain) = [true, false, false, false, true, true, false] := by
    simp [BitCodec.encode, natToBits, instBitCodecList.encodeList]
  have hd3 : BitCodec.decode (α := (BhGA setupW64 64).Domain)
      [true, false, false, false, true, true, false] =
      some (.inr (0, .inl (.inr (Party.B, []))), []) := by
    simp [BitCodec.decode, instBitCodecNat.decodeFramedBits, bitsToNat, instBitCodecList.decodeList]
  have hMap : w64ModelFourQueriesMixed.map BitCodec.encode =
      [[false, false, false, false, false, false],
       [false, true, false, false, false, false, false, false],
       [true, false, false, false, false, true, true, false],
       [true, false, false, false, true, true, false]] := by
    simp [w64ModelFourQueriesMixed, he0, he1, he2, he3]
  refine ⟨seqQueriesComp (BhGA setupW64 64) w64ModelFourQueriesMixed,
    not_isQueryBoundP_seqQueriesComp_lt (BhGA setupW64 64) w64ModelFourQueriesMixed
      (by intro q hq; simp only [w64ModelFourQueriesMixed, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨.noneResp⟩
          · exact ⟨none⟩
          · exact ⟨none⟩
          · exact ⟨none⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (BhGA setupW64 64) (modelGameAnsBudget setupW64 64 1)
      w64ModelFourQueriesMixed (by decide) (by decide) ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64ModelFourQueriesMixed, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64ModelFourQueriesMixed, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

/-- **4-query L1 PQXDH `KeyInd` non-vacuity witness at `w = 64, T_A = 10 ^ 4, D_A = 1024`:**
genuine 4-query `KeyInd` adversary (`¬ IsQueryBoundP _ _ 3`, `4,127 ≤ 10 ^ 4` steps) admitted
directly by `GameAdvRAMWithin`. -/
theorem w64_pqxdh_fourQuery_10k :
    ∃ oa : OracleComp (unifSpec + keyIndSpec setupW64) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithin (keyIndSpec setupW64) 64 (2 ^ 16) (10 ^ 4) 4 1024 oa := by
  have hMap : w64PqxdhFourQueries.map BitCodec.encode =
      [[false, false, false, false],
       [true, true, false, false, false, false],
       [false, false, true, true, false, false],
       [true, true, true, false, true, false, true, true, false, false, false]] := by
    simp [w64PqxdhFourQueries, enc_keyInd_init0, enc_keyInd_corr0, enc_keyInd_init1, enc_keyInd_roNil]
  refine ⟨seqQueriesComp (keyIndSpec setupW64) w64PqxdhFourQueries,
    not_isQueryBoundP_seqQueriesComp_lt (keyIndSpec setupW64) w64PqxdhFourQueries
      (by intro q hq; simp only [w64PqxdhFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨.noneResp⟩)
      3 (by decide),
    gameAdvRAMWithinAt_seqQueries (keyIndSpec setupW64) (fun _ => 2 ^ 16) w64PqxdhFourQueries
      (by decide) le_rfl ?_ ?_ (by decide)
      (by rw [hMap]; exact ramProgramBits_pMultiQuery_le _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64PqxdhFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [enc_keyInd_init0 setupW64 (by decide), dec_keyInd_init0 setupW64 (by decide)]
      refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_keyInd_corr0 setupW64 (by decide), dec_keyInd_corr0 setupW64 (by decide)]
      refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_keyInd_init1 setupW64 (by decide), dec_keyInd_init1 setupW64 (by decide)]
      refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [enc_keyInd_roNil, dec_keyInd_roNil]
      refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64PqxdhFourQueries, List.map_cons, List.map_nil,
      enc_keyInd_init0, enc_keyInd_corr0, enc_keyInd_init1, enc_keyInd_roNil]
    decide

/-- **Combined `w = 64` Multi-Query Satisfiability Witness (all 4 abstract headlines simultaneously):**
at `w = 64, n = 2 ^ 16, ℓ = 64, qep = 1, D_A = 1024`, every headline side condition (`RAMWordWindow`,
`SetupFits32`, wire floors, `Fits 64 D_B`, and `RAMWidthOK 64` at `T_A = 10 ^ 4` — plus `q = 4,
T_A = 1024` on Session) holds simultaneously alongside genuine **4-query** (`¬ IsQueryBoundP _ _ 3`)
native Word-RAM adversaries for L1 PQXDH, L2 Session (`T_A = 1024`), L3 Model (`T_A = 10 ^ 4`), and
Main CLI (`T_A = 1024` and mixed `T_A = 10 ^ 4`). -/
theorem w64_all_headlines_multiquery_nonempty :
    let n := 2 ^ 16
    let nIO_pq := n + 2 ^ 18
    let nIO_sess := sessionIOBound 64 1 n
    RAMWordWindow 64 ∧
    SetupFits32 setupW64 ∧
    RAMWidthOK 64 (16 * pqxdhAddrBudget setupW64 budgetW64 (10 ^ 4) nIO_pq) nIO_pq ∧
    RAMWidthOK 64 (16 * sessionTimeH 64 1 4 1024 n) nIO_sess ∧
    RAMWidthOK 64 (16 * modelAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) (10 ^ 4) n) nIO_sess ∧
    RAMWidthOK 64 (16 * cliAddrBudget setupW64 64 1 budgetW64 1 (fun _ => 1) (10 ^ 4) n) nIO_sess ∧
    (∃ oa, ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithin (keyIndSpec setupW64) 64 n (10 ^ 4) 4 1024 oa) ∧
    (∃ oa, ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (SessGA 64) (4 * 2 ^ (64 - 4)) 64 n (sessGameAnsBudget 64 1) 1024 4 1024 oa) ∧
    (∃ oa, ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinAt (BhGA setupW64 64) (2 * 2 ^ (64 - 4)) 64 n
        (modelGameAnsBudget setupW64 64 1) (10 ^ 4) 4 1024 oa) ∧
    (∃ oa, ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinBudget (BhCliGA setupW64 64) 64 n
        (cliGameAnsBudget setupW64 64 1) 1024 4 1024 oa) := by
  dsimp only [RAMWordWindow, SetupFits32, setupW64]
  exact ⟨by decide, by decide,
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide),
    w64_pqxdh_fourQuery_10k,
    w64_session_fourQuery_smallT,
    w64_model_fourQuery_mixed_10k,
    w64_cli_fourQuery_smallT⟩

/-! ## 7b. Concrete M3 Wire-AEAD / 8-Byte HMAC-SHA256 Non-Vacuity Across Deployment Profiles -/

/-- Exact `InSecMultiWireOtcca` coefficient in `sessionAbstractBound` for `1 ≤ qep`:
`4 * (qep ^ 2 + 5 * qep + 6) * (q + 1) + 24 * (qep + 2) + (8 * qep ^ 2 + 48 * qep + 20) * q`. -/
@[expose] def m3MultiWireCoeff (qep q : ℕ) : ℕ :=
  4 * (qep ^ 2 + 5 * qep + 6) * (q + 1) + 24 * (qep + 2) + (8 * qep ^ 2 + 48 * qep + 20) * q

/-- Exact explicit `macForgeryProb` coefficient in `sessionAbstractBound` for `1 ≤ qep`:
`(80 * qep + 84) * q`. -/
@[expose] def m3MacCoeff (qep q : ℕ) : ℕ :=
  (80 * qep + 84) * q

/-- Non-`InSecMultiWireOtcca`, non-`macForgeryProb` information-theoretic residual terms of
`sessionAbstractBound` (DH collision and ideal epoch-0 / SPK-swap forgery terms). -/
@[expose] noncomputable def sessionResidualFloor {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  2 * refineConst C Dh encPt q qep δ +
    2 * (q * eps0IdealUnit C.F) +
    2 * (spuriousStepTerm C.F encPt Dh q qep + (qep + 1) * (qep + 2) * δ) +
    2 * (epoch0ChainForgeryTerm C.F q +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

private theorem two_mul_sum_range_sub (N : ℕ) :
    ∀ m ≤ N, 2 * ∑ j ∈ Finset.range m, (N - j) = m * (2 * N + 1 - m)
  | 0, _ => by simp
  | m + 1, hm => by
      have ih := two_mul_sum_range_sub N m (by omega)
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      obtain ⟨k, rfl⟩ : ∃ k, N = k + m := ⟨N - m, by omega⟩
      have h1 : 2 * (k + m) + 1 - m = 2 * k + m + 1 := by omega
      have h2 : k + m - m = k := by omega
      have h3 : 2 * (k + m) + 1 - (m + 1) = 2 * k + m := by omega
      rw [h1, h2, h3]
      ring

private theorem card_admissibleLastLeakGuesses (Δ tStar : ℕ) :
    (admissibleLastLeakGuesses Δ tStar).card = 1 + (tStar + 1 - Δ) := by
  unfold admissibleLastLeakGuesses
  rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective ℕ),
      Finset.card_range, Nat.add_comm]

private theorem two_mul_sum_admissibleLastLeakGuesses_sub3 (qep : ℕ) :
    2 * ∑ tL ∈ admissibleLastLeakGuesses 3 (qep + 2), ((qep + 3) - healEpoch tL) =
      qep ^ 2 + 5 * qep + 6 := by
  unfold admissibleLastLeakGuesses
  rw [Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have h0 : (qep + 3) - healEpoch none = qep + 3 := rfl
  have h1 : ∀ j, (qep + 3) - healEpoch (some j) = (qep + 1) - j := fun j => by
    simp only [healEpoch]; omega
  simp only [h0, h1, show qep + 2 + 1 - 3 = qep by omega, Nat.mul_add]
  rw [two_mul_sum_range_sub (qep + 1) qep (by omega)]
  have h2 : 2 * (qep + 1) + 1 - qep = qep + 3 := by omega
  rw [h2]
  ring

private theorem two_mul_sum_admissibleLastLeakGuesses_sub4 {qep : ℕ} (hqep : 1 ≤ qep) :
    2 * ∑ tL ∈ admissibleLastLeakGuesses 4 (qep + 2), ((qep + 3) - healEpoch tL) =
      qep ^ 2 + 5 * qep + 2 := by
  unfold admissibleLastLeakGuesses
  rw [Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have h0 : (qep + 3) - healEpoch none = qep + 3 := rfl
  have h1 : ∀ j, (qep + 3) - healEpoch (some j) = (qep + 1) - j := fun j => by
    simp only [healEpoch]; omega
  simp only [h0, h1, show qep + 2 + 1 - 4 = qep - 1 by omega, Nat.mul_add]
  rw [two_mul_sum_range_sub (qep + 1) (qep - 1) (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, qep = k + 1 := ⟨qep - 1, by omega⟩
  have h2 : 2 * (k + 1 + 1) + 1 - k = k + 5 := by omega
  have h3 : k + 1 - 1 = k := by omega
  rw [h3, h2]
  ring

private theorem ennreal_nat_div_pow64_lt_inv {num denom : ℕ} (hd : 0 < denom)
    (h : num * denom < 2 ^ 64) :
    (num : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 < 1 / (denom : ℝ≥0∞) := by
  have h264_ne0 : ((2 : ℝ≥0∞) ^ 64) ≠ 0 := by positivity
  have h264_neTop : ((2 : ℝ≥0∞) ^ 64) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hd_ne0 : (denom : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hd_neTop : (denom : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top denom
  have hCast : ((num * denom : ℕ) : ℝ≥0∞) < ((2 ^ 64 : ℕ) : ℝ≥0∞) := Nat.cast_lt.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hCast
  rw [ENNReal.div_lt_iff (Or.inl h264_ne0) (Or.inl h264_neTop),
      div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
      ENNReal.lt_div_iff_mul_lt (Or.inl hd_ne0) (Or.inl hd_neTop)]
  exact hCast

/-- **Exact Closed-Form Wire-AEAD + MAC Decomposition of `sessionAbstractBound`:**
when all non-MAC primitive insecurities vanish (`cka = prng = chainPrg = saltPrf = rootPrg =
extractPrf = expandPrg = 0`), `sessionAbstractBound` reduces identically to
`m3MultiWireCoeff qep q * E.multiWireOtcca + m3MacCoeff qep q * macForgeryProb C.F +
sessionResidualFloor C Dh encPt qep q δ` — completely free of `fsSlotCount (fsQA q)`! -/
theorem sessionAbstractBound_eq_m3_floor {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    {qep : ℕ} (hqep : 1 ≤ qep) (q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues)
    (hCka : E.cka = 0) (hPrng : E.prng = 0) (hChain : E.chainPrg = 0)
    (hSalt : E.saltPrf = 0) (hRoot : E.rootPrg = 0) (hExt : E.extractPrf = 0)
    (hExp : E.expandPrg = 0) :
    sessionAbstractBound C Dh encPt qep q δ E =
      (m3MultiWireCoeff qep q : ℝ≥0∞) * E.multiWireOtcca +
        (m3MacCoeff qep q : ℝ≥0∞) * macForgeryProb C.F +
        sessionResidualFloor C Dh encPt qep q δ := by
  have hFsAuth : ∀ qR, fsAuthSlotScalarBound qR E = 2 * E.multiWireOtcca := fun qR => by
    simp [fsAuthSlotScalarBound, hChain, hSalt]
  have hFsPriv : ∀ qR, fsPrivScalarBound C qR q E =
      4 * E.multiWireOtcca + 4 * ((q : ℝ≥0∞) * macForgeryProb C.F) := fun qR => by
    simp only [fsPrivScalarBound, hFsAuth]
    ring
  have hSum3 :
      2 * ∑ tL ∈ admissibleLastLeakGuesses 3 (qep + 2), (((qep + 3 - healEpoch tL : ℕ) : ℝ≥0∞)) =
        ((qep ^ 2 + 5 * qep + 6 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
        two_mul_sum_admissibleLastLeakGuesses_sub3]
  have hSum4 :
      2 * ∑ tL ∈ admissibleLastLeakGuesses 4 (qep + 2), (((qep + 3 - healEpoch tL : ℕ) : ℝ≥0∞)) =
        ((qep ^ 2 + 5 * qep + 2 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
        two_mul_sum_admissibleLastLeakGuesses_sub4 hqep]
  have hFig8A :
      2 * fig8AuthScalarBound C qep q E =
        ((4 * (qep ^ 2 + 5 * qep + 6) * (q + 1) : ℕ) : ℝ≥0∞) * E.multiWireOtcca +
          ((32 * (qep + 1) * q : ℕ) : ℝ≥0∞) * macForgeryProb C.F := by
    unfold fig8AuthScalarBound
    simp only [hCka, hPrng, hFsAuth, macForgeryTerm, mul_zero, zero_add, Finset.sum_const,
      Finset.card_range, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      show (2 : ℕ) + 1 = 3 from rfl, show qep + 1 + 1 = qep + 2 by omega,
      show qep + 1 + 2 = qep + 3 by omega]
    rw [card_admissibleLastLeakGuesses 3 (qep + 2), show 1 + (qep + 2 + 1 - 3) = qep + 1 by omega]
    have h1 :
        2 * (2 * ((∑ x ∈ admissibleLastLeakGuesses 3 (qep + 2),
            ((qep + 3 - healEpoch x : ℕ) : ℝ≥0∞)) * ((q + 1 : ℕ) * (2 * E.multiWireOtcca)) +
          ((qep + 1 : ℕ) : ℝ≥0∞) * (8 * (q * macForgeryProb C.F)))) =
        (4 * (2 * ∑ x ∈ admissibleLastLeakGuesses 3 (qep + 2),
            ((qep + 3 - healEpoch x : ℕ) : ℝ≥0∞)) * ((q + 1 : ℕ) : ℝ≥0∞)) * E.multiWireOtcca +
          (32 * ((qep + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)) * macForgeryProb C.F := by
      ring
    rw [h1, hSum3]
    push_cast
    ring
  have hFig8P :
      fig8PrivScalarBound C qep q E =
        ((24 * (qep + 2) : ℕ) : ℝ≥0∞) * E.multiWireOtcca +
          ((24 * (qep + 2) * q : ℕ) : ℝ≥0∞) * macForgeryProb C.F := by
    unfold fig8PrivScalarBound
    simp only [hCka, hPrng, hFsPriv, mul_zero, add_zero, zero_add, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hHS :
      2 * hiddenSaltScalarBound C Dh encPt qep q δ E =
        (((8 * qep ^ 2 + 48 * qep + 20) * q : ℕ) : ℝ≥0∞) * E.multiWireOtcca +
          (((24 * qep + 4) * q : ℕ) : ℝ≥0∞) * macForgeryProb C.F +
          2 * (spuriousStepTerm C.F encPt Dh q qep + (qep + 1) * (qep + 2) * δ) := by
    unfold hiddenSaltScalarBound
    simp only [hCka, hPrng, hFsAuth, macForgeryTerm, zero_add, Finset.sum_const,
      Finset.card_range, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_pair (by decide : false ≠ true),
      show qep + 1 + 1 = qep + 2 by omega, show qep + 1 + 2 = qep + 3 by omega]
    rw [card_admissibleLastLeakGuesses 4 (qep + 2), show 1 + (qep + 2 + 1 - 4) = qep by omega,
        show qep + 3 - 2 = qep + 1 by omega, show qep + 3 - 3 = qep by omega]
    have h2 :
        2 * (((qep + 1 : ℕ) : ℝ≥0∞) *
              ((q : ℝ≥0∞) * (2 * E.multiWireOtcca) + 2 * ((q : ℝ≥0∞) * macForgeryProb C.F)) +
            ((qep : ℕ) : ℝ≥0∞) *
              ((q : ℝ≥0∞) * (2 * E.multiWireOtcca) + 2 * ((q : ℝ≥0∞) * macForgeryProb C.F)) +
            (((∑ x ∈ admissibleLastLeakGuesses 4 (qep + 2),
                  ((qep + 3 - healEpoch x : ℕ) : ℝ≥0∞)) * ((q : ℝ≥0∞) * (2 * (2 * E.multiWireOtcca))) +
                ((qep : ℕ) : ℝ≥0∞) * (4 * ((q : ℝ≥0∞) * macForgeryProb C.F))) +
              ((∑ x ∈ admissibleLastLeakGuesses 4 (qep + 2),
                  ((qep + 3 - healEpoch x : ℕ) : ℝ≥0∞)) * ((q : ℝ≥0∞) * (2 * (2 * E.multiWireOtcca))) +
                ((qep : ℕ) : ℝ≥0∞) * (4 * ((q : ℝ≥0∞) * macForgeryProb C.F)))) +
            spuriousStepTerm C.F encPt Dh q qep +
            ((qep : ℝ≥0∞) + 1) * ((qep : ℝ≥0∞) + 2) * δ) =
        ((8 * (2 * ∑ x ∈ admissibleLastLeakGuesses 4 (qep + 2),
              ((qep + 3 - healEpoch x : ℕ) : ℝ≥0∞)) + 8 * (qep : ℝ≥0∞) + 4) * (q : ℝ≥0∞)) *
            E.multiWireOtcca +
          ((24 * (qep : ℝ≥0∞) + 4) * (q : ℝ≥0∞)) * macForgeryProb C.F +
          2 * (spuriousStepTerm C.F encPt Dh q qep +
            ((qep : ℝ≥0∞) + 1) * ((qep : ℝ≥0∞) + 2) * δ) := by
      push_cast
      ring
    rw [h2, hSum4]
    push_cast
    ring
  unfold sessionAbstractBound sessionResidualFloor m3MultiWireCoeff m3MacCoeff
  rw [hFig8A, hFig8P, hHS]
  simp only [hRoot, hExt, hExp, zero_add, add_zero, mul_zero, Finset.sum_const_zero]
  push_cast
  ring

/-- Upper bound on `sessionAbstractBound` at ideal non-MAC insecurities (`= 0`) and the 8-byte
truncated HMAC-SHA256 forgery floor (`E.multiWireOtcca ≤ fsQA q / 2 ^ 64`,
`macForgeryProb C.F ≤ 1 / 2 ^ 64`). -/
theorem sessionAbstractBound_le_m3_floor_div64 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    {qep : ℕ} (hqep : 1 ≤ qep) (q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues)
    (hCka : E.cka = 0) (hPrng : E.prng = 0) (hChain : E.chainPrg = 0)
    (hSalt : E.saltPrf = 0) (hRoot : E.rootPrg = 0) (hExt : E.extractPrf = 0)
    (hExp : E.expandPrg = 0)
    (hMW : E.multiWireOtcca ≤ (fsQA q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64) :
    sessionAbstractBound C Dh encPt qep q δ E ≤
      ((m3MultiWireCoeff qep q * fsQA q + m3MacCoeff qep q : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 +
        sessionResidualFloor C Dh encPt qep q δ := by
  rw [sessionAbstractBound_eq_m3_floor C Dh encPt hqep q δ E hCka hPrng hChain hSalt hRoot hExt hExp]
  have h1 : (m3MultiWireCoeff qep q : ℝ≥0∞) * E.multiWireOtcca ≤
      (m3MultiWireCoeff qep q : ℝ≥0∞) * ((fsQA q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64) :=
    mul_le_mul_of_nonneg_left hMW zero_le
  have h2 : (m3MacCoeff qep q : ℝ≥0∞) * macForgeryProb C.F ≤
      (m3MacCoeff qep q : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) :=
    mul_le_mul_of_nonneg_left hMac zero_le
  have hSum :
      (m3MultiWireCoeff qep q : ℝ≥0∞) * ((fsQA q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64) +
        (m3MacCoeff qep q : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) =
      ((m3MultiWireCoeff qep q * fsQA q + m3MacCoeff qep q : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 := by
    rw [mul_div_assoc', mul_div_assoc', mul_one, ← ENNReal.add_div]
    push_cast
    rfl
  exact add_le_add ((add_le_add h1 h2).trans hSum.le) le_rfl

/-- **M3 Non-Vacuity Witness 1 — Main CLI Skewed (`qStart = 1`, `q = 2 ^ 20`, `qep = 100`):**
before M3 hoisting, the scalarized wire-AEAD floor was `1.07 × 10 ^ 4` (unconditionally vacuous);
with `InSecMultiWireOtcca`, the exact wire-AEAD + MAC floor is `≈ 7.56 × 10 ^ (-3) < 1 / 100`. -/
theorem m3_nonvacuity_main_skewed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (δ : ℝ≥0∞) (E : SessInSecValues)
    (hCka : E.cka = 0) (hPrng : E.prng = 0) (hChain : E.chainPrg = 0)
    (hSalt : E.saltPrf = 0) (hRoot : E.rootPrg = 0) (hExt : E.extractPrf = 0)
    (hExp : E.expandPrg = 0)
    (hMW : E.multiWireOtcca ≤ (fsQA (2 ^ 20) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64)
    (hRes : sessionResidualFloor C Dh encPt 100 (2 ^ 20) δ = 0) :
    (∑ _k ∈ Finset.range 1, sessionAbstractBound C Dh encPt 100 (2 ^ 20) δ E) <
      1 / (100 : ℝ≥0∞) := by
  simp only [Finset.sum_range_one]
  have hLe := sessionAbstractBound_le_m3_floor_div64 C Dh encPt (by decide : 1 ≤ 100) (2 ^ 20)
    δ E hCka hPrng hChain hSalt hRoot hExt hExp hMW hMac
  rw [hRes, add_zero] at hLe
  exact lt_of_le_of_lt hLe (ennreal_nat_div_pow64_lt_inv (by decide) (by decide))

/-- **M3 Non-Vacuity Witness 2 — Main CLI Balanced (`qStart = 1000`, `q = 2 ^ 10`, `qep = 100`):**
multi-session wire-AEAD + MAC floor drops from `0.129` to `≈ 7.23 × 10 ^ (-6) < 1 / 100000`. -/
theorem m3_nonvacuity_main_balanced {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (δ : ℝ≥0∞) (E : ℕ → SessInSecValues)
    (hCka : ∀ k < 1000, (E k).cka = 0) (hPrng : ∀ k < 1000, (E k).prng = 0)
    (hChain : ∀ k < 1000, (E k).chainPrg = 0) (hSalt : ∀ k < 1000, (E k).saltPrf = 0)
    (hRoot : ∀ k < 1000, (E k).rootPrg = 0) (hExt : ∀ k < 1000, (E k).extractPrf = 0)
    (hExp : ∀ k < 1000, (E k).expandPrg = 0)
    (hMW : ∀ k < 1000, (E k).multiWireOtcca ≤ (fsQA (2 ^ 10) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64)
    (hRes : sessionResidualFloor C Dh encPt 100 (2 ^ 10) δ = 0) :
    (∑ k ∈ Finset.range 1000, sessionAbstractBound C Dh encPt 100 (2 ^ 10) δ (E k)) <
      1 / (100000 : ℝ≥0∞) := by
  have hLe :
      (∑ k ∈ Finset.range 1000, sessionAbstractBound C Dh encPt 100 (2 ^ 10) δ (E k)) ≤
        ((1000 * (m3MultiWireCoeff 100 (2 ^ 10) * fsQA (2 ^ 10) + m3MacCoeff 100 (2 ^ 10)) : ℕ) :
          ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 := by
    calc (∑ k ∈ Finset.range 1000, sessionAbstractBound C Dh encPt 100 (2 ^ 10) δ (E k))
        ≤ ∑ _k ∈ Finset.range 1000,
            ((m3MultiWireCoeff 100 (2 ^ 10) * fsQA (2 ^ 10) + m3MacCoeff 100 (2 ^ 10) : ℕ) :
              ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_range.mp hk
            have h := sessionAbstractBound_le_m3_floor_div64 C Dh encPt (by decide : 1 ≤ 100)
              (2 ^ 10) δ (E k) (hCka k hk') (hPrng k hk') (hChain k hk') (hSalt k hk')
              (hRoot k hk') (hExt k hk') (hExp k hk') (hMW k hk') hMac
            rwa [hRes, add_zero] at h
      _ = ((1000 * (m3MultiWireCoeff 100 (2 ^ 10) * fsQA (2 ^ 10) + m3MacCoeff 100 (2 ^ 10)) : ℕ) :
            ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', Nat.cast_mul]
  exact lt_of_le_of_lt hLe (ennreal_nat_div_pow64_lt_inv (by decide) (by decide))

/-- **M3 Non-Vacuity Witness 3 — Main CLI `qStart = 2 ^ 20` (`q = 95`, `qep = 95`):**
before M3 hoisting, the multi-session wire-AEAD floor reached `0.998` (vacuous at `q = 96`);
with `InSecMultiWireOtcca`, it drops to `≈ 6.10 × 10 ^ (-5) < 1 / 10000`. -/
theorem m3_nonvacuity_main_qStart_2pow20 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (δ : ℝ≥0∞) (E : ℕ → SessInSecValues)
    (hCka : ∀ k < 2 ^ 20, (E k).cka = 0) (hPrng : ∀ k < 2 ^ 20, (E k).prng = 0)
    (hChain : ∀ k < 2 ^ 20, (E k).chainPrg = 0) (hSalt : ∀ k < 2 ^ 20, (E k).saltPrf = 0)
    (hRoot : ∀ k < 2 ^ 20, (E k).rootPrg = 0) (hExt : ∀ k < 2 ^ 20, (E k).extractPrf = 0)
    (hExp : ∀ k < 2 ^ 20, (E k).expandPrg = 0)
    (hMW : ∀ k < 2 ^ 20, (E k).multiWireOtcca ≤ (fsQA 95 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64)
    (hRes : sessionResidualFloor C Dh encPt 95 95 δ = 0) :
    (∑ k ∈ Finset.range (2 ^ 20), sessionAbstractBound C Dh encPt 95 95 δ (E k)) <
      1 / (10000 : ℝ≥0∞) := by
  have hLe :
      (∑ k ∈ Finset.range (2 ^ 20), sessionAbstractBound C Dh encPt 95 95 δ (E k)) ≤
        ((2 ^ 20 * (m3MultiWireCoeff 95 95 * fsQA 95 + m3MacCoeff 95 95) : ℕ) : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ 64 := by
    calc (∑ k ∈ Finset.range (2 ^ 20), sessionAbstractBound C Dh encPt 95 95 δ (E k))
        ≤ ∑ _k ∈ Finset.range (2 ^ 20),
            ((m3MultiWireCoeff 95 95 * fsQA 95 + m3MacCoeff 95 95 : ℕ) : ℝ≥0∞) /
              (2 : ℝ≥0∞) ^ 64 :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_range.mp hk
            have h := sessionAbstractBound_le_m3_floor_div64 C Dh encPt (by decide : 1 ≤ 95)
              95 δ (E k) (hCka k hk') (hPrng k hk') (hChain k hk') (hSalt k hk')
              (hRoot k hk') (hExt k hk') (hExp k hk') (hMW k hk') hMac
            rwa [hRes, add_zero] at h
      _ = ((2 ^ 20 * (m3MultiWireCoeff 95 95 * fsQA 95 + m3MacCoeff 95 95) : ℕ) : ℝ≥0∞) /
            (2 : ℝ≥0∞) ^ 64 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', Nat.cast_mul]
  exact lt_of_le_of_lt hLe (ennreal_nat_div_pow64_lt_inv (by decide) (by decide))

/-- **M3 Non-Vacuity Witness 4 — Main CLI `qStart = 2 ^ 30` (`q = 1`, `qep = 1024`):**
before M3 hoisting, the multi-session wire-AEAD floor was `18.4` (vacuous);
with `InSecMultiWireOtcca`, it drops to `≈ 2.95 × 10 ^ (-3) < 1 / 100`. -/
theorem m3_nonvacuity_main_qStart_2pow30 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (δ : ℝ≥0∞) (E : ℕ → SessInSecValues)
    (hCka : ∀ k < 2 ^ 30, (E k).cka = 0) (hPrng : ∀ k < 2 ^ 30, (E k).prng = 0)
    (hChain : ∀ k < 2 ^ 30, (E k).chainPrg = 0) (hSalt : ∀ k < 2 ^ 30, (E k).saltPrf = 0)
    (hRoot : ∀ k < 2 ^ 30, (E k).rootPrg = 0) (hExt : ∀ k < 2 ^ 30, (E k).extractPrf = 0)
    (hExp : ∀ k < 2 ^ 30, (E k).expandPrg = 0)
    (hMW : ∀ k < 2 ^ 30, (E k).multiWireOtcca ≤ (fsQA 1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64)
    (hRes : sessionResidualFloor C Dh encPt 1024 1 δ = 0) :
    (∑ k ∈ Finset.range (2 ^ 30), sessionAbstractBound C Dh encPt 1024 1 δ (E k)) <
      1 / (100 : ℝ≥0∞) := by
  have hLe :
      (∑ k ∈ Finset.range (2 ^ 30), sessionAbstractBound C Dh encPt 1024 1 δ (E k)) ≤
        ((2 ^ 30 * (m3MultiWireCoeff 1024 1 * fsQA 1 + m3MacCoeff 1024 1) : ℕ) : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ 64 := by
    calc (∑ k ∈ Finset.range (2 ^ 30), sessionAbstractBound C Dh encPt 1024 1 δ (E k))
        ≤ ∑ _k ∈ Finset.range (2 ^ 30),
            ((m3MultiWireCoeff 1024 1 * fsQA 1 + m3MacCoeff 1024 1 : ℕ) : ℝ≥0∞) /
              (2 : ℝ≥0∞) ^ 64 :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_range.mp hk
            have h := sessionAbstractBound_le_m3_floor_div64 C Dh encPt (by decide : 1 ≤ 1024)
              1 δ (E k) (hCka k hk') (hPrng k hk') (hChain k hk') (hSalt k hk')
              (hRoot k hk') (hExt k hk') (hExp k hk') (hMW k hk') hMac
            rwa [hRes, add_zero] at h
      _ = ((2 ^ 30 * (m3MultiWireCoeff 1024 1 * fsQA 1 + m3MacCoeff 1024 1) : ℕ) : ℝ≥0∞) /
            (2 : ℝ≥0∞) ^ 64 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', Nat.cast_mul]
  exact lt_of_le_of_lt hLe (ennreal_nat_div_pow64_lt_inv (by decide) (by decide))

/-- **M3 Non-Vacuity Witness 5 — Lemma 2 Single-Session (`q = 2 ^ 20`, `qep = 2 ^ 10`):**
before M3 hoisting, the scalarized wire-AEAD floor was `1.07 × 10 ^ 6` (unconditionally vacuous);
with `InSecMultiWireOtcca`, the exact wire-AEAD + MAC floor drops by `~1.4 × 10 ^ 6×` to
`≈ 0.754 < 1` (no longer vacuous; sits at `0.754` pending Wave C bucket-level `E1 → E2 → E4`
hoisting). -/
theorem m3_nonvacuity_l2_2pow20_2pow10 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (δ : ℝ≥0∞) (E : SessInSecValues)
    (hCka : E.cka = 0) (hPrng : E.prng = 0) (hChain : E.chainPrg = 0)
    (hSalt : E.saltPrf = 0) (hRoot : E.rootPrg = 0) (hExt : E.extractPrf = 0)
    (hExp : E.expandPrg = 0)
    (hMW : E.multiWireOtcca ≤ (fsQA (2 ^ 20) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64)
    (hMac : macForgeryProb C.F ≤ 1 / (2 : ℝ≥0∞) ^ 64)
    (hRes : sessionResidualFloor C Dh encPt (2 ^ 10) (2 ^ 20) δ = 0) :
    sessionAbstractBound C Dh encPt (2 ^ 10) (2 ^ 20) δ E < 1 := by
  have hLe := sessionAbstractBound_le_m3_floor_div64 C Dh encPt (by decide : 1 ≤ 2 ^ 10) (2 ^ 20)
    δ E hCka hPrng hChain hSalt hRoot hExt hExp hMW hMac
  rw [hRes, add_zero] at hLe
  have hLt := ennreal_nat_div_pow64_lt_inv (num := m3MultiWireCoeff (2 ^ 10) (2 ^ 20) * fsQA (2 ^ 20) +
    m3MacCoeff (2 ^ 10) (2 ^ 20)) (denom := 1) (by decide) (by decide)
  rw [Nat.cast_one, div_one] at hLt
  exact lt_of_le_of_lt hLe hLt

/-! ## 8. Split-Aware High-Offline-Query (`q_ro = 2 ^ 80`) Witnesses Inside `RAMWordWindow` -/

private theorem log2_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ (k + 1)) : Nat.log 2 x ≤ k := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hx h)

private theorem ramWidthOK_of_le_window {w T n T_hi : ℕ}
    (hwLo : 160 ≤ w) (hwHi : w ≤ 192) (hT : T ≤ T_hi) (hFit : (T_hi + n + 1) * 193 < 2 ^ 160) :
    RAMWidthOK w T n := by
  refine ramWidthOK_of_mul_lt_pow ?_
  have h1 : (T + n + 1) * (w + 1) ≤ (T_hi + n + 1) * 193 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 : ℕ) ^ 160 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwLo
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hFit h2)

private theorem pqxdhAddrBudget_le_of_split {S : Setup} {b : QueryBudget} {T_A nIO C : ℕ}
    (hC : SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) ≤ C) :
    pqxdhAddrBudget S b T_A nIO ≤
      T_A + 4 * MainSecurity.ramTime C b.q_total nIO +
        MainSecurity.linkOverhead b.q_total nIO + C * (nIO + 64) := by
  unfold pqxdhAddrBudget SignalPqxdh.Security.Abstract.pqxdhTimeH
  dsimp only
  have hc : min (SignalPqxdh.Security.stepCostBudgetRAM S b)
      (SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ≤ C :=
    le_trans (Nat.min_le_right _ _) hC
  have hRT : MainSecurity.ramTime
        (min (SignalPqxdh.Security.stepCostBudgetRAM S b)
          (SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)))
        b.q_total nIO ≤
      MainSecurity.ramTime C b.q_total nIO := by
    unfold MainSecurity.ramTime
    have := Nat.mul_le_mul_left MainSecurity.ramTimeK hc
    omega
  have hMul := Nat.mul_le_mul_right (nIO + 64) hc
  omega

/-- Minimal-online, high-offline budget (`q_ro = 2 ^ 80`, `q_roRoot = 2 ^ 80`, `q_on = 1`,
`q_total = 2 ^ 81 + 1`): previously vacuous under unsplit quadratic address budgets (`w = 211 > 192`). -/
def budgetQro80_qon1 : QueryBudget where
  q_ro := 2 ^ 80
  q_roRoot := 2 ^ 80
  q_total := 2 ^ 81 + 1
  q_on := 1

/-- Realistic multi-session deployment `Setup` (`64` principals, `1024` SPKs, `2048` initiator
sessions, `32768` responder slots). -/
def setupDeploy80 : Setup where
  N_id := 64
  N_recv := 16
  N_opk := 16
  N_no_opk := 16
  N_send_opk := 16
  N_send_no_opk := 16

/-- Realistic multi-session high-offline budget (`q_ro = 2 ^ 80`, `q_roRoot = 2 ^ 80`,
`q_on = 2 ^ 14`, `q_total = 2 ^ 81 + 2 ^ 14`). -/
def budgetQro80_qon14 : QueryBudget where
  q_ro := 2 ^ 80
  q_roRoot := 2 ^ 80
  q_total := 2 ^ 81 + 2 ^ 14
  q_on := 2 ^ 14

private theorem sessionIOBound_le_29 {ℓ qep n : ℕ} (hℓ : ℓ ≤ 1024) (hqep : qep ≤ 1024)
    (hn : n ≤ 2 ^ 20) :
    sessionIOBound ℓ qep n ≤ 2 ^ 29 := by
  unfold sessionIOBound sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack
  have hlog : Nat.log 2 (qep + 1) ≤ 10 := log2_le_of_lt_pow (by omega)
  omega

private theorem sessionTimeH_zero_le_72 {ℓ qep q n : ℕ} (hℓ : ℓ ≤ 1024) (hqep : qep ≤ 1024)
    (hq : q ≤ 1024) (hn : n ≤ 2 ^ 20) :
    sessionTimeH ℓ qep q 0 n ≤ 2 ^ 72 := by
  have hIO : sessionIOBound ℓ qep n ≤ 2 ^ 29 := sessionIOBound_le_29 hℓ hqep hn
  have hlog1 : Nat.log 2 (qep + 1) ≤ 10 := log2_le_of_lt_pow (by omega)
  have hlog0 : Nat.log 2 qep ≤ 10 := log2_le_of_lt_pow (by omega)
  have hlogq : Nat.log 2 (q + 1) ≤ 10 := log2_le_of_lt_pow (by omega)
  have hFJ : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
  have hRat : CryptoVerification.E2E.Abstract.ratchetCostBudgetA (q + 2) (qep + 1) ≤ 2 ^ 48 := by
    unfold CryptoVerification.E2E.Abstract.ratchetCostBudgetA
    rw [hFJ]
    have h1 : (q + 2 + 1) ^ 2 ≤ 1027 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 12) h1) (show 25000 + (Nat.log 2 (qep + 1) + 1) ≤ 25011 by omega)
    exact le_trans h2 (by norm_num)
  have hRFA : CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA (q + 2) (qep + 1) ≤ 2 ^ 40 := by
    unfold CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA
    have h1 : (q + 2 + 1) ^ 2 ≤ 1027 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 2 ^ 12 * (q + 2 + 1) * (Nat.log 2 (qep + 1) + 1) ≤ 2 ^ 12 * 1027 * 11 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    linarith
  have hFS : CryptoVerification.E2E.Abstract.fsRatchetCostBudgetA (q + 2) (qep + 1) ≤ 2 ^ 48 :=
    le_trans (Nat.min_le_left _ _) hRat
  have hSpk : CryptoVerification.E2E.Abstract.spkHopBudgetA q qep ℓ ≤ 2 ^ 40 := by
    refine le_trans (Nat.min_le_right _ _) ?_
    rw [hFJ]
    have h1 := Nat.mul_le_mul (show q + 1 ≤ 1025 by omega)
      (show 64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) + 64 * (Nat.log 2 qep + 1) +
        2 ^ 9 * 25000 ≤ 64 * 1536 + 64 * 11 + 64 * 11 + 2 ^ 9 * 25000 by omega)
    exact le_trans h1 (by norm_num)
  have hSl : CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA q ≤ 2 ^ 20 := by
    unfold CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA; omega
  have hCS : CryptoVerification.E2E.Abstract.sessionCostSum ℓ qep q ≤ 2 ^ 50 := by
    unfold CryptoVerification.E2E.Abstract.sessionCostSum; omega
  have hIOmul : (q + 2 + 1) * (sessionIOBound ℓ qep n + 1) ≤ 1027 * (2 ^ 29 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold sessionTimeH CryptoVerification.E2E.Abstract.sessionStepTimeMax
    CryptoVerification.E2E.Abstract.sessionPrimCap MainSecurity.ramTime MainSecurity.ramTimeK
    MainSecurity.ramQueryIOK MainSecurity.ramTime0 MainSecurity.linkOverhead
  dsimp only
  omega

/-- **Split-Aware `q_ro = 2 ^ 80, q_on = 1` Witness (Audit Finding M6.1 Resolution):**
at `q_ro = q_roRoot = 2 ^ 80`, `q_on = 1`, `T_A = 2 ^ 80`, `D_A = 2 ^ 20`, EVERY word width
`160 ≤ w ≤ 192` inside `RAMWordWindow` simultaneously satisfies all side conditions (`RAMWordWindow`,
`SetupFits32`, wire floors & `ramWireMax`, `Fits w`, and `RAMWidthOK w (16 * ...AddrBudget ...)`)
for L1 KeyInd (`n = 2 ^ 16` and `n = 2 ^ 20`), L1 Auth (`n = 2 ^ 20`), L3 Model (`n = 2 ^ 20`),
and Main CLI (`n = 2 ^ 20`). -/
theorem qro80_qon1_all_headlines_fit_window (w : ℕ) (hwLo : 160 ≤ w) (hwHi : w ≤ 192) :
    let n16 := 2 ^ 16
    let n20 := 2 ^ 20
    let nIO_ki16 := n16 + 2 ^ 18
    let nIO_ki20 := n20 + 2 ^ 18
    let nIO_auth := max (n20 + 2 ^ 18) (2 ^ 20)
    let nIO_sess := sessionIOBound 64 1 n20
    RAMWordWindow w ∧
    SetupFits32 setupW64 ∧
    ramWireMin ≤ n16 ∧ n16 ≤ MainSecurity.ramWireMax ∧
    ramWireMin ≤ n20 ∧ authWireMin ≤ n20 ∧ modelWireMin ≤ n20 ∧ cliWireMin ≤ n20 ∧
    n20 ≤ MainSecurity.ramWireMax ∧
    Fits w (2 ^ 20) ∧
    Fits w (ramLinkFactor * 2 ^ 20 + modelAdviceBudget) ∧
    Fits w (ramLinkFactor * 2 ^ 20 + cliAdviceBudget) ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupW64 budgetQro80_qon1 (2 ^ 80) nIO_ki16) nIO_ki16 ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupW64 budgetQro80_qon1 (2 ^ 80) nIO_ki20) nIO_ki20 ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupW64 budgetQro80_qon1 (2 ^ 80) nIO_auth) nIO_auth ∧
    RAMWidthOK w (16 * modelAddrBudget setupW64 64 1 budgetQro80_qon1 1 (fun _ => 1) (2 ^ 80) n20) nIO_sess ∧
    RAMWidthOK w (16 * cliAddrBudget setupW64 64 1 budgetQro80_qon1 1 (fun _ => 1) (2 ^ 80) n20) nIO_sess := by
  have hPow160 : (2 : ℕ) ^ 160 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwLo
  have hS_dh : setupW64.N_dh = 22 := rfl
  have hS_spk : setupW64.N_spk_tot = 4 := rfl
  have hS_opk : setupW64.N_opk_tot = 8 := rfl
  have hS_send : setupW64.N_send_tot = 8 := rfl
  have hS_recv : setupW64.N_recv_tot = 16 := rfl
  have hS_sess : setupW64.N_sess_tot = 24 := rfl
  have hSplitPq :
      SignalPqxdh.Security.stepCostBudgetSplitRAM setupW64 budgetQro80_qon1
        (budgetQro80_qon1.q_ro + budgetQro80_qon1.q_roRoot) ≤ 2 ^ 104 := by
    unfold SignalPqxdh.Security.stepCostBudgetSplitRAM
    rw [hS_dh, hS_sess]
    dsimp only [setupW64, budgetQro80_qon1]
    have hAuthW : (SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
    rw [hAuthW]
    have hlog1 : Nat.log 2 22 ≤ 8 := log2_le_of_lt_pow (by norm_num)
    have hlog2 : Nat.log 2 24 ≤ 8 := log2_le_of_lt_pow (by norm_num)
    have hm1 : min 1 (2 ^ 81 + 1) = 1 := by norm_num
    have hm2 : min (2 ^ 80 + 2 ^ 80) (2 ^ 81 + 1) = 2 ^ 81 := by norm_num
    rw [hm1, hm2]
    have hlog4 : Nat.log 2 (2 ^ 81 + 2 * 1 + 1) ≤ 82 := log2_le_of_lt_pow (by norm_num)
    have hA := Nat.mul_le_mul_left (2 ^ 10 * (1 + 2 ^ 81 + 1)) (show Nat.log 2 22 + Nat.log 2 24 ≤ 16 by omega)
    have hC := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 81 + 1)) (show Nat.log 2 (2 ^ 81 + 2 * 1 + 1) + 1 + 4 ≤ 87 by linarith)
    norm_num at hA hC ⊢
    linarith
  have hPq16 : pqxdhAddrBudget setupW64 budgetQro80_qon1 (2 ^ 80) (2 ^ 16 + 2 ^ 18) ≤ 2 ^ 126 := by
    refine le_trans (pqxdhAddrBudget_le_of_split hSplitPq) ?_
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead budgetQro80_qon1
    dsimp only
    norm_num
  have hPq20 : pqxdhAddrBudget setupW64 budgetQro80_qon1 (2 ^ 80) (2 ^ 20 + 2 ^ 18) ≤ 2 ^ 127 := by
    refine le_trans (pqxdhAddrBudget_le_of_split hSplitPq) ?_
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead budgetQro80_qon1
    dsimp only
    norm_num
  have hAuthIO : max (2 ^ 20 + 2 ^ 18) (2 ^ 20) = 2 ^ 20 + 2 ^ 18 := by norm_num
  have hIO : sessionIOBound 64 1 (2 ^ 20) ≤ 2 ^ 29 := sessionIOBound_le_29 (by omega) (by omega) le_rfl
  have hModLe : ∀ T_in : ℕ, T_in ≤ 2 ^ 126 →
      modelAddrBudget setupW64 64 1 budgetQro80_qon1 1 (fun _ => 1) T_in (2 ^ 20) ≤ 2 ^ 134 := by
    intro T_in hTin
    unfold modelAddrBudget
    have hqDR : ∑ _ ∈ Finset.range 1, (1 : ℕ) = 1 := by simp
    have hqInst : Finset.sup (Finset.range 1) (fun _ => (1 : ℕ)) = 1 := by simp
    dsimp only
    rw [hqDR, hqInst]
    have hFJ : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
    have hSp1 : CryptoVerification.E2E.bhE2ECostBudgetSplit setupW64 budgetQro80_qon1 1 1 1 1 64 ≤ 2 ^ 108 := by
      unfold CryptoVerification.E2E.bhE2ECostBudgetSplit
      rw [hS_spk, hS_opk, hS_send, hS_recv, hFJ]
      dsimp only [setupW64, budgetQro80_qon1]
      have hlog : Nat.log 2 1 = 0 := by decide
      rw [hlog]; norm_num
    have hMin1 : CryptoVerification.E2E.bhE2ECostBudgetMin setupW64 budgetQro80_qon1 1 1 1 1 64 ≤ 2 ^ 108 :=
      le_trans (CryptoVerification.E2E.bhE2ECostBudgetMin_le_split _ _ _ _ _ _ _) hSp1
    have hSp2 : CryptoVerification.E2E.bhE2ECostBudgetByKindN setupW64 budgetQro80_qon1 1 1 1 1 64 ≤ 2 ^ 108 := by
      unfold CryptoVerification.E2E.bhE2ECostBudgetByKindN
      rw [hS_spk, hS_opk, hS_send, hS_recv, hFJ]
      dsimp only [setupW64, budgetQro80_qon1]
      have hlogq : Nat.log 2 1 = 0 := by decide
      rw [hlogq]
      have hm1 : min 1 (2 ^ 81 + 1) = 1 := by norm_num
      have hm2 : min (2 ^ 80) (2 ^ 81 + 1) = 2 ^ 80 := by norm_num
      rw [hm1, hm2]
      have hlogr : Nat.log 2 (2 ^ 80 + 2 * (1 + 1 + 1) + 1) ≤ 81 := log2_le_of_lt_pow (by norm_num)
      have hB := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 80 + (1 + 1 + 1)))
        (show Nat.log 2 (2 ^ 80 + 2 * (1 + 1 + 1) + 1) + 1 + 4 ≤ 86 by linarith)
      norm_num at hB ⊢
      linarith
    have hPqBki : pqxdhAddrBudget setupW64
        (CryptoVerification.E2E.keyIndReductionBudget setupW64 1 budgetQro80_qon1) 0 (2 ^ 20 + 2 ^ 18) ≤
        2 ^ 127 := by
      have hSpBki : SignalPqxdh.Security.stepCostBudgetSplitRAM setupW64
          (CryptoVerification.E2E.keyIndReductionBudget setupW64 1 budgetQro80_qon1)
          ((CryptoVerification.E2E.keyIndReductionBudget setupW64 1 budgetQro80_qon1).q_ro +
            (CryptoVerification.E2E.keyIndReductionBudget setupW64 1 budgetQro80_qon1).q_roRoot) ≤ 2 ^ 105 := by
        unfold SignalPqxdh.Security.stepCostBudgetSplitRAM CryptoVerification.E2E.keyIndReductionBudget
        rw [hS_dh, hS_send, hS_sess]
        dsimp only [setupW64, budgetQro80_qon1]
        have hAuthW : (SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
        rw [hAuthW]
        have hlog1 : Nat.log 2 22 ≤ 8 := log2_le_of_lt_pow (by norm_num)
        have hlog2 : Nat.log 2 24 ≤ 8 := log2_le_of_lt_pow (by norm_num)
        have hm1 : min (1 + 2 * min 1 8) (2 ^ 81 + 1 + 2 * min 1 8) = 3 := by norm_num
        have hm2 : min (2 ^ 80 + 2 ^ 80) (2 ^ 81 + 1 + 2 * min 1 8) = 2 ^ 81 := by norm_num
        rw [hm1, hm2]
        have hlog4 : Nat.log 2 (2 ^ 81 + 2 * 3 + 1) ≤ 82 := log2_le_of_lt_pow (by norm_num)
        have hA := Nat.mul_le_mul_left (2 ^ 10 * (3 + 2 ^ 81 + 1)) (show Nat.log 2 22 + Nat.log 2 24 ≤ 16 by omega)
        have hC := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 81 + 3)) (show Nat.log 2 (2 ^ 81 + 2 * 3 + 1) + 1 + 4 ≤ 87 by linarith)
        norm_num at hA hC ⊢
        linarith
      refine le_trans (pqxdhAddrBudget_le_of_split hSpBki) ?_
      unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
        MainSecurity.linkOverhead CryptoVerification.E2E.keyIndReductionBudget
      rw [hS_send]
      dsimp only [budgetQro80_qon1]; norm_num
    have hSess := sessionTimeH_zero_le_72 (ℓ := 64) (qep := 1) (q := 1) (n := 2 ^ 20)
      (by omega) (by omega) (by omega) le_rfl
    have hIOmul : (budgetQro80_qon1.q_total + 1 + 1 + 1) * (sessionIOBound 64 1 (2 ^ 20) + 1) ≤
        (2 ^ 81 + 4) * (2 ^ 29 + 1) :=
      Nat.mul_le_mul (by unfold budgetQro80_qon1; dsimp only; norm_num) (by omega)
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead
    linarith
  have hCliAd : CryptoVerification.E2E.Abstract.cliTimeAdapted setupW64 64 1 budgetQro80_qon1 1 (fun _ => 1)
      (2 ^ 80) (2 ^ 20) ≤ 2 ^ 126 := by
    unfold CryptoVerification.E2E.Abstract.cliTimeAdapted
    have hqDR : ∑ _ ∈ Finset.range 1, (1 : ℕ) = 1 := by simp
    dsimp only
    rw [hqDR]
    have hc : CryptoVerification.E2E.Abstract.cliAdapterStepCostMin setupW64 64 budgetQro80_qon1 1 1 ≤ 2 ^ 94 := by
      refine le_trans (Nat.min_le_right _ _) ?_
      unfold CryptoVerification.E2E.bhAdapterCostBudgetByKind
      rw [hS_spk, hS_opk, hS_send]
      dsimp only [setupW64, budgetQro80_qon1]
      have h1 : Nat.log 2 2 ≤ 2 := log2_le_of_lt_pow (by norm_num)
      have h2 : Nat.log 2 4 ≤ 3 := log2_le_of_lt_pow (by norm_num)
      have h3 : Nat.log 2 8 ≤ 4 := log2_le_of_lt_pow (by norm_num)
      have hm1 : min 1 (2 ^ 81 + 1) = 1 := by norm_num
      have hm2 : min (2 ^ 80) (2 ^ 81 + 1) = 2 ^ 80 := by norm_num
      rw [hm1, hm2]
      have hA := Nat.mul_le_mul_left (2 ^ 6 * (1 + 1 + 1 + 1))
        (show 2 * min 1 2 + 56 * min 1 4 + 3 * min 1 8 + 2 * min 1 8 +
          2 * Nat.log 2 2 + 8 * Nat.log 2 4 + 2 * Nat.log 2 8 +
          2 * Nat.log 2 8 + 4 * 1 + 4 * 64 + 2 ^ 12 ≤ 2 ^ 14 by norm_num; linarith)
      linarith
    have hIOmul : (budgetQro80_qon1.q_total + 1 + 1 + 1) * (sessionIOBound 64 1 (2 ^ 20) + 1) ≤
        (2 ^ 81 + 4) * (2 ^ 29 + 1) :=
      Nat.mul_le_mul (by unfold budgetQro80_qon1; dsimp only; norm_num) (by omega)
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead
    linarith
  refine ⟨⟨by omega, hwHi⟩, by dsimp only [SetupFits32, setupW64]; decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    by unfold Fits; exact lt_of_lt_of_le (by norm_num : (2 : ℕ) ^ 20 < 2 ^ 160) hPow160,
    by unfold Fits ramLinkFactor modelAdviceBudget; exact lt_of_lt_of_le (by norm_num) hPow160,
    by unfold Fits ramLinkFactor cliAdviceBudget; exact lt_of_lt_of_le (by norm_num) hPow160,
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq16) (by norm_num),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq20) (by norm_num),
    by rw [hAuthIO]; exact ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq20) (by norm_num),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 (hModLe (2 ^ 80) (by norm_num)))
      (by linarith [hIO]),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 (hModLe _ hCliAd))
      (by linarith [hIO])⟩

/-- **Split-Aware Realistic Deployment `q_ro = 2 ^ 80, q_on = 2 ^ 14` Witness (M6.1):**
at `setupDeploy80`, `q_ro = q_roRoot = 2 ^ 80`, `q_on = 2 ^ 14`, `qStart = 64`, `qs = fun _ => 1024`,
`qep = 1024`, `ℓ = 1024`, `T_A = 2 ^ 80`, `D_A = 2 ^ 20`, EVERY word width `160 ≤ w ≤ 192` inside
`RAMWordWindow` simultaneously satisfies all side conditions (`RAMWordWindow`, `SetupFits32`, wire
bounds, `Fits w`, and `RAMWidthOK w (16 * ...AddrBudget ...)`) for L1 KeyInd (`n = 2 ^ 16` & `2 ^ 20`),
L1 Auth (`n = 2 ^ 20`), L3 Model (`n = 2 ^ 20`), and Main CLI (`n = 2 ^ 20`). -/
theorem qro80_qon14_deploy_all_headlines_fit_window (w : ℕ) (hwLo : 160 ≤ w) (hwHi : w ≤ 192) :
    let n16 := 2 ^ 16
    let n20 := 2 ^ 20
    let nIO_ki16 := n16 + 2 ^ 18
    let nIO_ki20 := n20 + 2 ^ 18
    let nIO_auth := max (n20 + 2 ^ 18) (2 ^ 20)
    let nIO_sess := sessionIOBound 1024 1024 n20
    RAMWordWindow w ∧
    SetupFits32 setupDeploy80 ∧
    ramWireMin ≤ n16 ∧ n16 ≤ MainSecurity.ramWireMax ∧
    ramWireMin ≤ n20 ∧ authWireMin ≤ n20 ∧ modelWireMin ≤ n20 ∧ cliWireMin ≤ n20 ∧
    n20 ≤ MainSecurity.ramWireMax ∧
    Fits w (2 ^ 20) ∧
    Fits w (ramLinkFactor * 2 ^ 20 + modelAdviceBudget) ∧
    Fits w (ramLinkFactor * 2 ^ 20 + cliAdviceBudget) ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupDeploy80 budgetQro80_qon14 (2 ^ 80) nIO_ki16) nIO_ki16 ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupDeploy80 budgetQro80_qon14 (2 ^ 80) nIO_ki20) nIO_ki20 ∧
    RAMWidthOK w (16 * pqxdhAddrBudget setupDeploy80 budgetQro80_qon14 (2 ^ 80) nIO_auth) nIO_auth ∧
    RAMWidthOK w (16 * modelAddrBudget setupDeploy80 1024 1024 budgetQro80_qon14 64 (fun _ => 1024) (2 ^ 80) n20) nIO_sess ∧
    RAMWidthOK w (16 * cliAddrBudget setupDeploy80 1024 1024 budgetQro80_qon14 64 (fun _ => 1024) (2 ^ 80) n20) nIO_sess := by
  have hPow160 : (2 : ℕ) ^ 160 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwLo
  have hS_dh : setupDeploy80.N_dh = 19520 := rfl
  have hS_spk : setupDeploy80.N_spk_tot = 1024 := rfl
  have hS_opk : setupDeploy80.N_opk_tot = 16384 := rfl
  have hS_send : setupDeploy80.N_send_tot = 2048 := rfl
  have hS_recv : setupDeploy80.N_recv_tot = 32768 := rfl
  have hS_sess : setupDeploy80.N_sess_tot = 34816 := rfl
  have hSplitPq :
      SignalPqxdh.Security.stepCostBudgetSplitRAM setupDeploy80 budgetQro80_qon14
        (budgetQro80_qon14.q_ro + budgetQro80_qon14.q_roRoot) ≤ 2 ^ 110 := by
    unfold SignalPqxdh.Security.stepCostBudgetSplitRAM
    rw [hS_dh, hS_sess]
    dsimp only [setupDeploy80, budgetQro80_qon14]
    have hAuthW : (SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
    rw [hAuthW]
    have hlog1 : Nat.log 2 19520 ≤ 20 := log2_le_of_lt_pow (by norm_num)
    have hlog2 : Nat.log 2 34816 ≤ 20 := log2_le_of_lt_pow (by norm_num)
    have hm1 : min (2 ^ 14) (2 ^ 81 + 2 ^ 14) = 2 ^ 14 := by norm_num
    have hm2 : min (2 ^ 80 + 2 ^ 80) (2 ^ 81 + 2 ^ 14) = 2 ^ 81 := by norm_num
    rw [hm1, hm2]
    have hlog4 : Nat.log 2 (2 ^ 81 + 2 * 2 ^ 14 + 1) ≤ 82 := log2_le_of_lt_pow (by norm_num)
    have hA := Nat.mul_le_mul_left (2 ^ 10 * (2 ^ 14 + 2 ^ 81 + 1))
      (show Nat.log 2 19520 + Nat.log 2 34816 ≤ 40 by omega)
    have hC := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 81 + 2 ^ 14))
      (show Nat.log 2 (2 ^ 81 + 2 * 2 ^ 14 + 1) + 1 + 4 ≤ 87 by linarith)
    norm_num at hA hC ⊢
    linarith
  have hPq16 : pqxdhAddrBudget setupDeploy80 budgetQro80_qon14 (2 ^ 80) (2 ^ 16 + 2 ^ 18) ≤ 2 ^ 132 := by
    refine le_trans (pqxdhAddrBudget_le_of_split hSplitPq) ?_
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead budgetQro80_qon14
    dsimp only; norm_num
  have hPq20 : pqxdhAddrBudget setupDeploy80 budgetQro80_qon14 (2 ^ 80) (2 ^ 20 + 2 ^ 18) ≤ 2 ^ 133 := by
    refine le_trans (pqxdhAddrBudget_le_of_split hSplitPq) ?_
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead budgetQro80_qon14
    dsimp only; norm_num
  have hAuthIO : max (2 ^ 20 + 2 ^ 18) (2 ^ 20) = 2 ^ 20 + 2 ^ 18 := by norm_num
  have hIO : sessionIOBound 1024 1024 (2 ^ 20) ≤ 2 ^ 29 := sessionIOBound_le_29 le_rfl le_rfl le_rfl
  have hModLe : ∀ T_in : ℕ, T_in ≤ 2 ^ 130 →
      modelAddrBudget setupDeploy80 1024 1024 budgetQro80_qon14 64 (fun _ => 1024) T_in (2 ^ 20) ≤ 2 ^ 138 := by
    intro T_in hTin
    unfold modelAddrBudget
    have hqDR : ∑ _ ∈ Finset.range 64, (1024 : ℕ) = 65536 := by simp
    have hqInst : Finset.sup (Finset.range 64) (fun _ => (1024 : ℕ)) ≤ 1024 :=
      Finset.sup_le fun _ _ => le_rfl
    have hqInstEq : Finset.sup (Finset.range 64) (fun _ => (1024 : ℕ)) = 1024 := by
      refine le_antisymm hqInst ?_
      exact Finset.le_sup (f := fun _ => (1024 : ℕ)) (Finset.mem_range.2 (by decide : 0 < 64))
    dsimp only
    rw [hqDR, hqInstEq]
    have hFJ : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
    have hSp1 : CryptoVerification.E2E.bhE2ECostBudgetSplit setupDeploy80 budgetQro80_qon14 64 65536 1024 1024 1024 ≤
        2 ^ 112 := by
      unfold CryptoVerification.E2E.bhE2ECostBudgetSplit
      rw [hS_spk, hS_opk, hS_send, hS_recv, hFJ]
      dsimp only [setupDeploy80, budgetQro80_qon14]
      have hlog : Nat.log 2 1024 ≤ 10 := log2_le_of_lt_pow (by norm_num)
      have hm1 : min (2 ^ 14) (2 ^ 81 + 2 ^ 14) = 2 ^ 14 := by norm_num
      rw [hm1]
      have hA := Nat.mul_le_mul_left (2 ^ 11 * (2 ^ 81 + 2 ^ 14 + 64 + 65536 + 1))
        (show 2 ^ 14 + min (2 ^ 14) 16384 + min 64 (min (2 ^ 14) 2048) + 1024 +
          Nat.log 2 1024 + 10 * (min (2 ^ 14) 64 + min (2 ^ 14) 1024 +
            min (2 ^ 14) 2048 + min (2 ^ 14) 32768) +
          25000 + 1024 + 1 ≤ 2 ^ 19 by norm_num; linarith)
      norm_num at hA ⊢
      linarith
    have hMin1 : CryptoVerification.E2E.bhE2ECostBudgetMin setupDeploy80 budgetQro80_qon14 64 65536 1024 1024 1024 ≤
        2 ^ 112 :=
      le_trans (CryptoVerification.E2E.bhE2ECostBudgetMin_le_split _ _ _ _ _ _ _) hSp1
    have hSp2 : CryptoVerification.E2E.bhE2ECostBudgetByKindN setupDeploy80 budgetQro80_qon14 64 65536 1024 1024 1024 ≤
        2 ^ 112 := by
      unfold CryptoVerification.E2E.bhE2ECostBudgetByKindN
      rw [hS_spk, hS_opk, hS_send, hS_recv, hFJ]
      dsimp only [setupDeploy80, budgetQro80_qon14]
      have hlogq : Nat.log 2 1024 ≤ 10 := log2_le_of_lt_pow (by norm_num)
      have hm1 : min (2 ^ 14) (2 ^ 81 + 2 ^ 14) = 2 ^ 14 := by norm_num
      have hm2 : min (2 ^ 80) (2 ^ 81 + 2 ^ 14) = 2 ^ 80 := by norm_num
      rw [hm1, hm2]
      have hlogr : Nat.log 2 (2 ^ 80 + 2 * (2 ^ 14 + 64 + 65536) + 1) ≤ 81 := log2_le_of_lt_pow (by norm_num)
      have hA := Nat.mul_le_mul_left (2 ^ 10 * (2 ^ 14 + 64 + 65536 + 1))
        (show 2 ^ 14 + min (2 ^ 14) 16384 + min 64 (min (2 ^ 14) 2048) + 1024 +
          Nat.log 2 1024 + 10 * (min (2 ^ 14) 64 + min (2 ^ 14) 1024 +
            min (2 ^ 14) 2048 + min (2 ^ 14) 32768) +
          25000 + 1024 + 1 ≤ 2 ^ 19 by norm_num; linarith)
      have hB := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 80 + (2 ^ 14 + 64 + 65536)))
        (show Nat.log 2 (2 ^ 80 + 2 * (2 ^ 14 + 64 + 65536) + 1) + 1 + 4 ≤ 86 by linarith)
      norm_num at hA hB ⊢
      linarith
    have hPqBki : pqxdhAddrBudget setupDeploy80
        (CryptoVerification.E2E.keyIndReductionBudget setupDeploy80 64 budgetQro80_qon14) 0 (2 ^ 20 + 2 ^ 18) ≤
        2 ^ 133 := by
      have hSpBki : SignalPqxdh.Security.stepCostBudgetSplitRAM setupDeploy80
          (CryptoVerification.E2E.keyIndReductionBudget setupDeploy80 64 budgetQro80_qon14)
          ((CryptoVerification.E2E.keyIndReductionBudget setupDeploy80 64 budgetQro80_qon14).q_ro +
            (CryptoVerification.E2E.keyIndReductionBudget setupDeploy80 64 budgetQro80_qon14).q_roRoot) ≤
          2 ^ 110 := by
        unfold SignalPqxdh.Security.stepCostBudgetSplitRAM CryptoVerification.E2E.keyIndReductionBudget
        rw [hS_dh, hS_send, hS_sess]
        dsimp only [setupDeploy80, budgetQro80_qon14]
        have hAuthW : (SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
        rw [hAuthW]
        have hlog1 : Nat.log 2 19520 ≤ 20 := log2_le_of_lt_pow (by norm_num)
        have hlog2 : Nat.log 2 34816 ≤ 20 := log2_le_of_lt_pow (by norm_num)
        have hm1 : min (2 ^ 14 + 2 * min 64 2048) (2 ^ 81 + 2 ^ 14 + 2 * min 64 2048) = 2 ^ 14 + 128 := by norm_num
        have hm2 : min (2 ^ 80 + 2 ^ 80) (2 ^ 81 + 2 ^ 14 + 2 * min 64 2048) = 2 ^ 81 := by norm_num
        rw [hm1, hm2]
        have hlog4 : Nat.log 2 (2 ^ 81 + 2 * (2 ^ 14 + 128) + 1) ≤ 82 := log2_le_of_lt_pow (by norm_num)
        have hA := Nat.mul_le_mul_left (2 ^ 10 * (2 ^ 14 + 128 + 2 ^ 81 + 1))
          (show Nat.log 2 19520 + Nat.log 2 34816 ≤ 40 by omega)
        have hC := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 81 + (2 ^ 14 + 128)))
          (show Nat.log 2 (2 ^ 81 + 2 * (2 ^ 14 + 128) + 1) + 1 + 4 ≤ 87 by linarith)
        norm_num at hA hC ⊢
        linarith
      refine le_trans (pqxdhAddrBudget_le_of_split hSpBki) ?_
      unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
        MainSecurity.linkOverhead CryptoVerification.E2E.keyIndReductionBudget
      rw [hS_send]
      dsimp only [budgetQro80_qon14]; norm_num
    have hSess := sessionTimeH_zero_le_72 (ℓ := 1024) (qep := 1024) (q := 1024) (n := 2 ^ 20)
      le_rfl le_rfl le_rfl le_rfl
    have hIOmul : (budgetQro80_qon14.q_total + 64 + 65536 + 1) * (sessionIOBound 1024 1024 (2 ^ 20) + 1) ≤
        (2 ^ 81 + 2 ^ 17) * (2 ^ 29 + 1) :=
      Nat.mul_le_mul (by unfold budgetQro80_qon14; dsimp only; norm_num) (by omega)
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead
    linarith
  have hCliAd : CryptoVerification.E2E.Abstract.cliTimeAdapted setupDeploy80 1024 1024 budgetQro80_qon14
      64 (fun _ => 1024) (2 ^ 80) (2 ^ 20) ≤ 2 ^ 130 := by
    unfold CryptoVerification.E2E.Abstract.cliTimeAdapted
    have hqDR : ∑ _ ∈ Finset.range 64, (1024 : ℕ) = 65536 := by simp
    dsimp only
    rw [hqDR]
    have hc : CryptoVerification.E2E.Abstract.cliAdapterStepCostMin setupDeploy80 1024 budgetQro80_qon14 64 65536 ≤
        2 ^ 94 := by
      refine le_trans (Nat.min_le_right _ _) ?_
      unfold CryptoVerification.E2E.bhAdapterCostBudgetByKind
      dsimp only [setupDeploy80, budgetQro80_qon14, Setup.N_spk_tot, Setup.N_opk_tot, Setup.N_send_tot,
        Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]
      have h1 : Nat.log 2 64 ≤ 7 := log2_le_of_lt_pow (by norm_num)
      have h2 : Nat.log 2 (64 * 16) ≤ 11 := log2_le_of_lt_pow (by norm_num)
      have h3 : Nat.log 2 (64 * 16 * 16) ≤ 15 := log2_le_of_lt_pow (by norm_num)
      have h4 : Nat.log 2 (64 * 16 + 64 * 16) ≤ 12 := log2_le_of_lt_pow (by norm_num)
      have hm1 : min (2 ^ 14) (2 ^ 81 + 2 ^ 14) = 2 ^ 14 := by norm_num
      have hm2 : min (2 ^ 80) (2 ^ 81 + 2 ^ 14) = 2 ^ 80 := by norm_num
      rw [hm1, hm2]
      have hA := Nat.mul_le_mul_left (2 ^ 6 * (2 ^ 14 + 64 + 65536 + 1))
        (show 2 * min (2 ^ 14) 64 + 56 * min (2 ^ 14) (64 * 16) +
          3 * min (2 ^ 14) (64 * 16 * 16) + 2 * min (2 ^ 14) (64 * 16 + 64 * 16) +
          2 * Nat.log 2 64 + 8 * Nat.log 2 (64 * 16) + 2 * Nat.log 2 (64 * 16 * 16) +
          2 * Nat.log 2 (64 * 16 + 64 * 16) + 4 * 64 + 4 * 1024 + 2 ^ 12 ≤ 2 ^ 18 by
          norm_num; linarith)
      linarith
    have hIOmul : (budgetQro80_qon14.q_total + 64 + 65536 + 1) * (sessionIOBound 1024 1024 (2 ^ 20) + 1) ≤
        (2 ^ 81 + 2 ^ 17) * (2 ^ 29 + 1) :=
      Nat.mul_le_mul (by unfold budgetQro80_qon14; dsimp only; norm_num) (by omega)
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead
    linarith
  refine ⟨⟨by omega, hwHi⟩, by dsimp only [SetupFits32, setupDeploy80]; decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    by unfold Fits; exact lt_of_lt_of_le (by norm_num : (2 : ℕ) ^ 20 < 2 ^ 160) hPow160,
    by unfold Fits ramLinkFactor modelAdviceBudget; exact lt_of_lt_of_le (by norm_num) hPow160,
    by unfold Fits ramLinkFactor cliAdviceBudget; exact lt_of_lt_of_le (by norm_num) hPow160,
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq16) (by norm_num),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq20) (by norm_num),
    by rw [hAuthIO]; exact ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 hPq20) (by norm_num),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 (hModLe (2 ^ 80) (by norm_num)))
      (by linarith [hIO]),
    ramWidthOK_of_le_window hwLo hwHi (Nat.mul_le_mul_left 16 (hModLe _ hCliAd))
      (by linarith [hIO])⟩

/-! ## 8. Strict-Strengthening Lemmas & Online-Only (`b.q_ro = 0`) Boundary Witness -/

/-- When `b.q_total ≤ b.q_on` (in particular whenever `b.q_ro = 0` and `b.q_total = b.q_on`),
`bhE2ECostBudgetMin` equals the unsplit `bhE2ECostBudget` identically (zero regression). -/
theorem bhE2ECostBudgetMin_eq_unsplit_of_le (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) (hOn : b.q_total ≤ b.q_on) :
    CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ =
      CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  unfold CryptoVerification.E2E.bhE2ECostBudgetMin
  apply Nat.min_eq_left
  unfold CryptoVerification.E2E.bhE2ECostBudget CryptoVerification.E2E.bhE2ECostBudgetSplit
  dsimp only
  rw [Nat.min_eq_right hOn]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : (2 : ℕ) ^ 10 ≤ 2 ^ 11))) _

/-- Strict-strengthening bound: split-aware `pqxdhAddrBudget` never exceeds the pre-M6.1 unsplit
quadratic formula for any `(S, b, T_A, nIO)`. -/
theorem pqxdhAddrBudget_le_unsplit (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    let c := SignalPqxdh.Security.stepCostBudgetRAM S b
    pqxdhAddrBudget S b T_A nIO ≤
      T_A + 4 * MainSecurity.ramTime c b.q_total nIO +
        MainSecurity.linkOverhead b.q_total nIO + c * (nIO + 64) := by
  intro c
  unfold pqxdhAddrBudget SignalPqxdh.Security.Abstract.pqxdhTimeH MainSecurity.ramTime
  dsimp only [c]
  have hc : min (SignalPqxdh.Security.stepCostBudgetRAM S b)
      (SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ≤
      SignalPqxdh.Security.stepCostBudgetRAM S b :=
    Nat.min_le_left _ _
  have h1 := Nat.mul_le_mul_left MainSecurity.ramTimeK hc
  have h2 := Nat.mul_le_mul_right (nIO + 64) hc
  omega

/-- Strict-strengthening bound: split-aware `modelAdvKMPrimCap` never exceeds the pre-M6.1 unsplit
`bhE2ECostBudget`. -/
theorem modelAdvKMPrimCap_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    CryptoVerification.E2E.Abstract.modelAdvKMPrimCap S ℓ qep b qStart qs ≤
      CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ :=
  CryptoVerification.E2E.bhE2ECostBudgetMin_le_unsplit S b qStart _ _ qep ℓ

/-- Strict-strengthening bound: split-aware `modelSessMPrimCap` never exceeds the pre-M6.1 unsplit
`2 * bhE2ECostBudget + sessionPrimCap`. -/
theorem modelSessMPrimCap_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    CryptoVerification.E2E.Abstract.modelSessMPrimCap S ℓ qep b qStart qs ≤
      2 * CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ +
        CryptoVerification.E2E.Abstract.sessionPrimCap ℓ qep qInst := by
  dsimp only [CryptoVerification.E2E.Abstract.modelSessMPrimCap]
  have h := modelAdvKMPrimCap_le_unsplit S ℓ qep b qStart qs
  omega

/-- Strict-strengthening bound: split-aware `modelAddrBudget` never exceeds the pre-M6.1 unsplit
address budget for any `(S, ℓ, qep, b, qStart, qs, T_A, n)`. -/
theorem modelAddrBudget_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_ki := CryptoVerification.E2E.keyIndReductionBudget S qStart b
    let cBothU := CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ +
      CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let nIO := sessionIOBound ℓ qep n
    let tCompBothU := 4 * MainSecurity.ramTime cBothU qTot nIO +
      MainSecurity.linkOverhead qTot nIO + 2 ^ 17 * cBothU
    let cPqU := SignalPqxdh.Security.stepCostBudgetRAM S b_ki
    let pqAddrU := 4 * MainSecurity.ramTime cPqU b_ki.q_total (n + 2 ^ 18) +
      MainSecurity.linkOverhead b_ki.q_total (n + 2 ^ 18) + cPqU * ((n + 2 ^ 18) + 64)
    modelAddrBudget S ℓ qep b qStart qs T_A n ≤
      T_A + tCompBothU + pqAddrU + sessionTimeH ℓ qep qInst 0 n := by
  dsimp only [modelAddrBudget]
  have hcMin := CryptoVerification.E2E.bhE2ECostBudgetMin_le_unsplit S b qStart
    (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs) qep ℓ
  have hPq := pqxdhAddrBudget_le_unsplit S (CryptoVerification.E2E.keyIndReductionBudget S qStart b)
    0 (n + 2 ^ 18)
  dsimp only at hPq
  unfold MainSecurity.ramTime at *
  have h1 := Nat.mul_le_mul_left MainSecurity.ramTimeK
    (Nat.add_le_add_right hcMin (CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart
      (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs) qep ℓ))
  omega

/-- Strict-strengthening bound: split-aware `cliAdvKMPrimCap` never exceeds the pre-M6.1 unsplit
`bhAdapterCostBudget + bhE2ECostBudget`. -/
theorem cliAdvKMPrimCap_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    CryptoVerification.E2E.Abstract.cliAdvKMPrimCap S ℓ qep b qStart qs ≤
      CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ +
        CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  dsimp only [CryptoVerification.E2E.Abstract.cliAdvKMPrimCap,
    CryptoVerification.E2E.Abstract.cliAdapterStepCostMin]
  have h1 := Nat.min_le_left
    (CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
    (CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
  have h2 := modelAdvKMPrimCap_le_unsplit S ℓ qep b qStart qs
  omega

/-- Strict-strengthening bound: split-aware `cliSessMPrimCap` never exceeds the pre-M6.1 unsplit
`bhAdapterCostBudget + (2 * bhE2ECostBudget + sessionPrimCap)`. -/
theorem cliSessMPrimCap_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    CryptoVerification.E2E.Abstract.cliSessMPrimCap S ℓ qep b qStart qs ≤
      CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ +
        (2 * CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ +
          CryptoVerification.E2E.Abstract.sessionPrimCap ℓ qep qInst) := by
  dsimp only [CryptoVerification.E2E.Abstract.cliSessMPrimCap,
    CryptoVerification.E2E.Abstract.cliAdapterStepCostMin]
  have h1 := Nat.min_le_left
    (CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
    (CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
  have h2 := modelSessMPrimCap_le_unsplit S ℓ qep b qStart qs
  omega

/-- Strict-strengthening bound: split-aware `cliAddrBudget` never exceeds the pre-M6.1 unsplit
CLI address budget for any `(S, ℓ, qep, b, qStart, qs, T_A, n)`. -/
theorem cliAddrBudget_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_ki := CryptoVerification.E2E.keyIndReductionBudget S qStart b
    let nIO := sessionIOBound ℓ qep n
    let cAdaptBothU := CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ +
      CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart qDR ℓ
    let tAdaptBothU := 4 * MainSecurity.ramTime cAdaptBothU qTot nIO +
      MainSecurity.linkOverhead qTot nIO + 2 ^ 17 * cAdaptBothU
    let cBothU := CryptoVerification.E2E.bhE2ECostBudget S b qStart qDR qInst qep ℓ +
      CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let tCompBothU := 4 * MainSecurity.ramTime cBothU qTot nIO +
      MainSecurity.linkOverhead qTot nIO + 2 ^ 17 * cBothU
    let cPqU := SignalPqxdh.Security.stepCostBudgetRAM S b_ki
    let pqAddrU := 4 * MainSecurity.ramTime cPqU b_ki.q_total (n + 2 ^ 18) +
      MainSecurity.linkOverhead b_ki.q_total (n + 2 ^ 18) + cPqU * ((n + 2 ^ 18) + 64)
    cliAddrBudget S ℓ qep b qStart qs T_A n ≤
      (T_A + tAdaptBothU) + tCompBothU + pqAddrU + sessionTimeH ℓ qep qInst 0 n := by
  dsimp only [cliAddrBudget]
  have hMod := modelAddrBudget_le_unsplit S ℓ qep b qStart qs
    (CryptoVerification.E2E.Abstract.cliTimeAdapted S ℓ qep b qStart qs T_A n) n
  have hAd : CryptoVerification.E2E.Abstract.cliTimeAdapted S ℓ qep b qStart qs T_A n ≤
      T_A + (4 * MainSecurity.ramTime
        (CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ +
          CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
        MainSecurity.linkOverhead (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
          (sessionIOBound ℓ qep n) +
        2 ^ 17 * (CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ +
          CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)) := by
    unfold CryptoVerification.E2E.Abstract.cliTimeAdapted
      CryptoVerification.E2E.Abstract.cliAdapterStepCostMin MainSecurity.ramTime
    dsimp only
    have hc : min (CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
        (CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ) ≤
        CryptoVerification.E2E.bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ +
        CryptoVerification.E2E.bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ :=
      le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    have h1 := Nat.mul_le_mul_left MainSecurity.ramTimeK hc
    omega
  omega

/-- Online-only (`q_ro = 0`, `q_roRoot = 0`, `q_total = q_on = 4`) concrete `QueryBudget` at `w = 64`. -/
def budgetOnlineOnlyW64 : QueryBudget where
  q_ro := 0
  q_roRoot := 0
  q_total := 4
  q_on := 4

/-- **Online-Only (`b.q_ro = 0`) Boundary Witness (Zero-Regression + `w = 64` Non-Vacuity):**
at `budgetOnlineOnlyW64` (`q_ro = 0`, `q_roRoot = 0`, `q_total = q_on = 4`), `bhE2ECostBudgetMin`,
`modelStepCostMin`, `modelAdvKMPrimCap`, and `modelSessMPrimCap` match the pre-M6.1 unsplit bounds
identically (zero `2×` regression), while `pqxdhAddrBudget`, `modelAddrBudget`, `cliAddrBudget`,
`cliAdvKMPrimCap`, and `cliSessMPrimCap` are all `≤` their pre-M6.1 unsplit values and satisfy
`RAMWidthOK 64` inside `RAMWordWindow 64` simultaneously across L1 KeyInd, L1 Auth, L3 Model, and
Main CLI. -/
theorem onlineOnly_qro0_zero_regression_and_fits_w64 :
    let n16 := 2 ^ 16
    let n20 := 2 ^ 20
    let nIO_ki := n16 + 2 ^ 18
    let nIO_auth := max (n20 + 2 ^ 18) (2 ^ 20)
    let nIO_sess := sessionIOBound 64 1 n16
    CryptoVerification.E2E.bhE2ECostBudgetMin setupW64 budgetOnlineOnlyW64 1 1 1 1 64 =
      CryptoVerification.E2E.bhE2ECostBudget setupW64 budgetOnlineOnlyW64 1 1 1 1 64 ∧
    CryptoVerification.E2E.Abstract.modelStepCostMin setupW64 64 1 budgetOnlineOnlyW64 1 (fun _ => 1) =
      min (CryptoVerification.E2E.bhE2ECostBudget setupW64 budgetOnlineOnlyW64 1 1 1 1 64)
          (CryptoVerification.E2E.bhE2ECostBudgetByKindN setupW64 budgetOnlineOnlyW64 1 1 1 1 64) ∧
    CryptoVerification.E2E.Abstract.modelAdvKMPrimCap setupW64 64 1 budgetOnlineOnlyW64 1 (fun _ => 1) =
      CryptoVerification.E2E.bhE2ECostBudget setupW64 budgetOnlineOnlyW64 1 1 1 1 64 ∧
    CryptoVerification.E2E.Abstract.modelSessMPrimCap setupW64 64 1 budgetOnlineOnlyW64 1 (fun _ => 1) =
      2 * CryptoVerification.E2E.bhE2ECostBudget setupW64 budgetOnlineOnlyW64 1 1 1 1 64 +
        CryptoVerification.E2E.Abstract.sessionPrimCap 64 1 1 ∧
    RAMWordWindow 64 ∧
    SetupFits32 setupW64 ∧
    RAMWidthOK 64 (16 * pqxdhAddrBudget setupW64 budgetOnlineOnlyW64 1024 nIO_ki) nIO_ki ∧
    RAMWidthOK 64 (16 * pqxdhAddrBudget setupW64 budgetOnlineOnlyW64 1024 nIO_auth) nIO_auth ∧
    RAMWidthOK 64 (16 * modelAddrBudget setupW64 64 1 budgetOnlineOnlyW64 1 (fun _ => 1) 1024 n16) nIO_sess ∧
    RAMWidthOK 64 (16 * cliAddrBudget setupW64 64 1 budgetOnlineOnlyW64 1 (fun _ => 1) 1024 n16) nIO_sess := by
  have hMinEq :
      CryptoVerification.E2E.bhE2ECostBudgetMin setupW64 budgetOnlineOnlyW64 1 1 1 1 64 =
        CryptoVerification.E2E.bhE2ECostBudget setupW64 budgetOnlineOnlyW64 1 1 1 1 64 :=
    bhE2ECostBudgetMin_eq_unsplit_of_le setupW64 budgetOnlineOnlyW64 1 1 1 1 64 le_rfl
  have hqDR : ∑ _ ∈ Finset.range 1, (1 : ℕ) = 1 := by simp
  have hqInst : Finset.sup (Finset.range 1) (fun _ => (1 : ℕ)) = 1 := by simp
  refine ⟨hMinEq,
    by unfold CryptoVerification.E2E.Abstract.modelStepCostMin; dsimp only; rw [hqDR, hqInst, hMinEq],
    by unfold CryptoVerification.E2E.Abstract.modelAdvKMPrimCap; dsimp only; rw [hqDR, hqInst, hMinEq],
    by unfold CryptoVerification.E2E.Abstract.modelSessMPrimCap CryptoVerification.E2E.Abstract.modelAdvKMPrimCap; dsimp only; rw [hqDR, hqInst, hMinEq],
    by dsimp only [RAMWordWindow]; decide,
    by dsimp only [SetupFits32, setupW64]; decide,
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide),
    ramWidthOK_of_mul_lt_pow (by decide)⟩

end Computational.Proofs.WordRAM.Abstract.NonVacuityWitness


