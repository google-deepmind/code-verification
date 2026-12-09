/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage, bhHndlKindRedWithSessionTracked, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlKeyIndAnsBudget, hndlBhAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, RAMComputesWithinCanonWordsWhere, RAMPhaseMPrimWordsAt, deqOnAnsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt, ramMPrimCountAt appear in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted, kemFailSessionTracker appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist -- proof-setup: allow-public-import DEqS, reSampR, SampFn appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import CfgLiftRel, shiftLiftInstr8, emb8, proj8 appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec appears in public signatures
import Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedEval
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.ReSampModelLink

/-!
# HNDL `kindRed` Foundation: Answer Budgets, Native Chain/Obs Specs, RAM Transfers, & Semantic Bridge (`HndlKindBase`)

Supplies the clean foundation for lifting `bhHndlKindRedWithSessionTracked` into native Word-RAM
membership (Seam 2 of `Computational/Proofs/Hndl/Glue/Headline.lean:89–95`):

1. **HNDL `KeyInd` Answer Budgets, Word-RAM Classes, & Advantage Congruence (§1):**
   * `hndlKeyIndAnsChal`, `hndlKeyIndAnsBudgetWords`: agree identically with classical `2 ^ 20` /
     `min (max n_ki (2 ^ 17)) (2 ^ 20)` on every `kq ≠ .revealDhSecrets`, while allowing
     `hndlKeyIndAnsBudget S bK .revealDhSecrets = 290 * min (min bK.q_on bK.q_total) S.N_dh + 2 ^ 17`
     on `.revealDhSecrets`.
   * `KeyIndHndlMPrimRAMWithinWords`, `KeyIndHndlMPrimRAMWithin`, `InSecKeyInd1KeyHndlMPrim`:
     native Word-RAM `KeyInd` adversary classes and insecurity supremum for `KeyInd1KeyHndlAdvantage`.
   * `keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt`: proves `KeyInd1KeyHndlAdvantage S P B₁ =
     KeyInd1KeyHndlAdvantage S P B₂` under `deqOnAnsAt (hndlKeyIndAnsBudget S bK)` for any
     `QueryBounded` `B₁, B₂` via a counter-capped `pqxdhKeyIndImpl1KeyHndlCapped` oracle and
     `HndlPrefixRevDh.encode_dhSecretsResp_len_le`.
2. **HNDL `KindChain`/`KindObs` Predicates & Generic No-Bad-Query RAM Transfers (§2):**
   * `HndlKindLoopWithin`, `HndlKindChainWithin`, `HndlKindObsLoop`, `HndlKindObsChain`:
     HNDL counterparts of `HaltedCompNativeChain.{KindLoopWithin, KindChainWithin, KindObsLoop,
     KindObsChain}` using `hndlKeyIndAnsChal`, `hndlKeyIndAnsBudget`, and `hndlBhAnsBudget`.
   * `ramRun_transfer_of_noBadQuery`: transfers `ramRunHaltsAt`, `ramCanonQueriesWhere`,
     `ramMPrimCountAt`, `ramMPrimWordsAt`, and `evalRAMPhase` (under `restrictAnsAt ∘ simMPrimAdv`)
     across any two answer budgets `ans₁, ans₂` agreeing off a forbidden predicate `bad`.
   * `ramMPrimCountAt_shiftLift8`, `ramMPrimWordsAt_shiftLift8`, `ramMPrimCountAt_pureExec`,
     `ramMPrimWordsAt_pureExec`, and `ramMPrim{Count,Words}At_of_trueHead`: phase-level `MPrim`
     accounting across `shiftLift8`, pure prologues, and `.revealDhSecrets` (`true :: _`) handlers.
3. **HNDL Wrapped-`kindRed` Semantic Bridge (`hndlWrapKindRed`, §3):**
   * `hndlWrapKindImpl`, `hndlWrapKindRed`: wraps any single-stage `CostedReduction` over
     `e2eKeyIndTargetIface` (or `reSampI` thereof) so `.inl (.inl .revealDhSecrets)` forwards
     directly to `keyIndSpec S` with unchanged state.
   * `hndlWrapKindRed_reSampR_deq` / `hndlWrapKindRed_reSampR_queryBounded_iff` /
     `hndlWrapKindRed_reSampR_allQueriesFit_iff`: exact `deqOnAnsAt`, `QueryBounded`, and
     `AllQueriesFit` transfer across `reSampR`.
   * `hndlWrapKindRed_adv_eq_tracked`: proves exact `KeyInd1KeyHndlAdvantage` equality (and
     `QueryBounded` + `AllQueriesFit`) between `hndlWrapKindRed (redsHalted ...).kindRed` and
     `bhHndlKindRedWithSessionTracked (kemFailCoreTracker ...) P C K qep decT encT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase

open scoped ENNReal BigOperators
open OracleComp OracleSpec

open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMComputesWithinCanonWhere RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum evalRAMPhase packBits ramInstrPreCost
  ramLoad ramQueryPreOK ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  KeyIndResponse KeyIndState Primitives QueryBounded QueryBudget Setup evalHkdfOrRo
  isGameQuery isKeyIndOnlineQuery keyIndSpec pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  recordKeyIndResp registerAdvKey runKeyIndInitiate sampleBytes32 sampleDRKey96
  sampleKemKeyGen)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open _root_.CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHTargetQuery BHTargetResp
  BhShallowRed Bytes SampledSessionKey bhDrvKiQueryOk bhE2EDrvWon bhE2EFinishStartSpk
  bhE2EGuard bhE2EMirror bhFwdU bhLiftP bhNoOpkRespPromoted bhShallowImplOfHandle
  bhTargetGameSpec bhTargetQenc bhTargetRdec e2eTargetGameCodec keyIndReductionBudget)
open _root_.CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget
  simMPrimAdv)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame)
open _root_.ReductionDsl (BV256 Comp CostedReduction E2EKeyIndTag Env Expr FinT GameCodec Iface
  Ops Sig Ty UniformSamplerTag AtomicBaseUnif atomicE2EOps atomicSig e2eKeyIndTargetIface
  handlerImpl keyIndQT keyIndQenc keyIndRT keyIndRenc sidT sidV smQT smQenc)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage allTestedSessionsFreshHndl
  bhHndlDrvKiQueryOk bhHndlKindHandleWithSessionTracked bhHndlKindRedWithSessionTracked
  pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget hndlKeyIndAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (encode_dhSecretsResp_len_le)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel emb8 emb8_injective
  liftCond8 proj8 proj8Data shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker
  bhClassifyTarget bhClassifyTargetOnly bhE2EStepLocalSmSessionTracked
  bhE2EStepLocalSmSessionTracked_eq_filter bhFilterSmQuery)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (kemFailSessionTracker redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst (HaltedKindSimInvInst
  isQueryBoundP_min isSendKiQuery nextSendDone nextSessDone)
open Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst (isKiQ isSendQ isSendQ_inl_inl
  isSessQ isStartQ)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (KeyIndSetupBounded
  pqxdhKeyIndImpl1KeyReal_preserves_setupBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (KeyIndStateShort
  hkdfDerive96_byte_lens keyIndResponse_shortAns_of_nominal keyIndStateShort_empty
  sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMComputesWithinCanonWordsWhere RAMPhaseMPrimWordsAt deqOnAnsAt ramMPrimWordsAt
  simulateQ_stateT_deq_of_deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (CoinSwap coinSwap_eval_reSampC inlCoins)

private theorem mem_supportAnsAt_pure {ι α : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {a b : α} :
    a ∈ supportAnsAt (spec := W) ansW (pure b) ↔ a = b := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_query_inl_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= k) ↔
      ∃ v : unifSpec.Range u, x ∈ supportAnsAt (spec := W) ansW (k v) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inl u)) =
      restrictAnsAt (spec := W) ansW (.inl u) := by
    simp [OracleSpec.query]
  rw [hQ]; simp [restrictAnsAt]

private theorem mem_supportAnsAt_query_inr_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (q0 : W.Domain)
    (k : W.Range q0 → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q0) >>= k) ↔
      ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧
        x ∈ supportAnsAt (spec := W) ansW (k ans) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr q0)) =
      restrictAnsAt (spec := W) ansW (.inr q0) := by
    simp [OracleSpec.query]
  rw [hQ]
  constructor
  · rintro ⟨ans, hMem, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image] at hMem
    rcases hMem with ⟨⟨a, ha⟩, _, rfl⟩
    exact ⟨a, ha, hk⟩
  · rintro ⟨ans, hSh, hk⟩
    refine ⟨ans, ?_, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨ans, hSh⟩, by simp, rfl⟩

/-! ## §1. HNDL KeyInd Budgets, Word-RAM Classes, & Advantage Congruence -/

section KeyIndHndlRamClass

/-- Per-query HNDL challenger answer-bit budget on `keyIndSpec S` used by `HndlKindChainWithin`:
equals `2 ^ 20` on every `kq ≠ .revealDhSecrets` (matching classical `ansChal` verbatim) and
`hndlKeyIndAnsBudget S bK .revealDhSecrets` on `.revealDhSecrets`. -/
@[expose] def hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget) : KeyIndQuery S → ℕ
  | .revealDhSecrets => hndlKeyIndAnsBudget S bK .revealDhSecrets
  | _ => 2 ^ 20

/-- Per-query HNDL clamped words answer-bit budget on `keyIndSpec S`:
equals `min (max n_ki (2 ^ 17)) (2 ^ 20)` on every `kq ≠ .revealDhSecrets` (matching classical
`KeyIndMPrimRAMWithinWords` verbatim) and `hndlKeyIndAnsBudget S bK .revealDhSecrets` on
`.revealDhSecrets`. -/
@[expose] def hndlKeyIndAnsBudgetWords (S : Setup) (bK : QueryBudget) (n_ki : ℕ) :
    KeyIndQuery S → ℕ
  | .revealDhSecrets => hndlKeyIndAnsBudget S bK .revealDhSecrets
  | _ => min (max n_ki (2 ^ 17)) (2 ^ 20)

theorem keyIndAnsBudget_le_hndlKeyIndAnsBudget (S : Setup) (bK : QueryBudget)
    (kq : KeyIndQuery S) :
    keyIndAnsBudget S kq ≤ hndlKeyIndAnsBudget S bK kq := by
  cases kq <;> dsimp only [keyIndAnsBudget, hndlKeyIndAnsBudget] <;> omega

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsBudgetWords (S : Setup) (bK : QueryBudget)
    (n_ki : ℕ) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsBudgetWords S bK n_ki kq := by
  cases kq <;> dsimp only [hndlKeyIndAnsBudget, hndlKeyIndAnsBudgetWords] <;> omega

theorem hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget)
    (n_ki : ℕ) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudgetWords S bK n_ki kq ≤ hndlKeyIndAnsChal S bK kq := by
  cases kq <;> dsimp only [hndlKeyIndAnsBudgetWords, hndlKeyIndAnsChal] <;> omega

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget)
    (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsChal S bK kq :=
  (hndlKeyIndAnsBudget_le_hndlKeyIndAnsBudgetWords S bK 0 kq).trans
    (hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal S bK 0 kq)

theorem hndlKeyIndAnsChal_eq_classic_of_ne (S : Setup) (bK : QueryBudget)
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    hndlKeyIndAnsChal S bK kq = 2 ^ 20 := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ => rfl

theorem hndlKeyIndAnsBudget_eq_classic_of_ne (S : Setup) (bK : QueryBudget)
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    hndlKeyIndAnsBudget S bK kq = keyIndAnsBudget S kq := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ => rfl

/-- Native Word-RAM HNDL `KeyInd` adversary class with cumulative `MPrimGA` word count `W_mp`
(HNDL counterpart of `AbstractBridge.KeyIndMPrimRAMWithinWords`). -/
@[expose] def KeyIndHndlMPrimRAMWithinWords {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (S : Setup)
    (MP : ModelPrimBundle ℓ Pt) (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim W_mp : ℕ)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) bK.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWordsWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudgetWords S bK n_ki))
      T (bK.q_total + q_mprim) W_mp Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  AllQueriesFit n_ki oa

/-- Native Word-RAM HNDL `KeyInd` adversary class with `MPrimGA ℓ Pt` oracle access up to
`q_mprim` calls (HNDL counterpart of `HeadlineAbstract.KeyIndMPrimRAMWithin`). -/
@[expose] def KeyIndHndlMPrimRAMWithin (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim : ℕ)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) bK.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S bK))
      T (bK.q_total + q_mprim) Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  AllQueriesFit n_ki oa

private theorem supportAnsAt_mono_ans_kb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {oa : OracleComp (unifSpec + spec) α} {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ans₁ oa) :
    x ∈ supportAnsAt (spec := spec) ans₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa [supportAnsAt] using hx
  | query_bind q mx ih =>
      simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hx ⊢
      rcases q with u | sq
      · obtain ⟨v, hv, hxv⟩ := hx
        exact ⟨v, hv, ih v hxv⟩
      · obtain ⟨a, ha, hxa⟩ := hx
        simp only [restrictAnsAt, support_map, Set.mem_image] at ha ⊢
        obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
        have ha2 : MainSecurity.ShortAnsAt spec ans₂ sq a' :=
          le_trans ha' (Nat.add_le_add_left (hLe sq) _)
        exact ⟨a', ⟨⟨a', ha2⟩, by simp, rfl⟩, ih a' hxa⟩

private theorem ramRunHaltsAt_mono_ans_kb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ans₂ memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ans₁ memOK post fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hNext⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hN := hNext st (supportAnsAt_mono_ans_kb hLe hst)
        cases st with
        | fault => exact hN
        | halt _ _ => exact hN
        | next c' => exact ramRunHaltsAt_mono_ans_kb hLe hN⟩

private theorem ramCanonQueriesWhere_mono_ans_kb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      MainSecurity.ramCanonQueriesWhere spec w qBufOK p maxTime ans₂ fuel c →
      MainSecurity.ramCanonQueriesWhere spec w qBufOK p maxTime ans₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hCur, hNext⟩ =>
      ⟨hCur, fun st hst => by
        have hN := hNext st (supportAnsAt_mono_ans_kb hLe hst)
        cases st with
        | fault => trivial
        | halt _ _ => trivial
        | next c' => exact ramCanonQueriesWhere_mono_ans_kb hLe hN⟩

private theorem eqOnAnsAt_mono_ans_kb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (h : MainSecurity.eqOnAnsAt (spec := spec) ans₂ oa₁ oa₂) :
    MainSecurity.eqOnAnsAt (spec := spec) ans₁ oa₁ oa₂ := by
  let liftImpl : QueryImpl (unifSpec + MainSecurity.specAnsAt spec ans₂)
      (OracleComp (unifSpec + MainSecurity.specAnsAt spec ans₁)) := fun q =>
    match q with
    | .inl u => query (spec := unifSpec + MainSecurity.specAnsAt spec ans₁) (.inl u)
    | .inr sq => (fun (a : { a : spec.Range sq // MainSecurity.ShortAnsAt spec ans₁ sq a }) =>
        (⟨a.1, le_trans a.2 (Nat.add_le_add_left (hLe sq) _)⟩ :
          { a : spec.Range sq // MainSecurity.ShortAnsAt spec ans₂ sq a })) <$>
        query (spec := unifSpec + MainSecurity.specAnsAt spec ans₁) (.inr sq)
  have hComp : ∀ (oa : OracleComp (unifSpec + spec) α),
      simulateQ (restrictAnsAt (spec := spec) ans₁) oa =
        simulateQ liftImpl (simulateQ (restrictAnsAt (spec := spec) ans₂) oa) := fun oa => by
    rw [← QueryImpl.simulateQ_compose]
    refine congrArg (fun f => simulateQ f oa) (funext fun q => ?_)
    rcases q with u | sq
    · simp [QueryImpl.compose, restrictAnsAt, liftImpl]
    · simp [QueryImpl.compose, restrictAnsAt, liftImpl, simulateQ_map, Functor.map_map]
  change simulateQ (restrictAnsAt (spec := spec) ans₁) oa₁ =
    simulateQ (restrictAnsAt (spec := spec) ans₁) oa₂
  rw [hComp oa₁, hComp oa₂, h]

theorem KeyIndHndlMPrimRAMWithinWords.toKeyIndHndlMPrimRAMWithin {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} {w n_ki T D : ℕ} {bK : QueryBudget} {q_mprim W_mp : ℕ}
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (h : KeyIndHndlMPrimRAMWithinWords ℓ S MP w n_ki T D bK q_mprim W_mp oa) :
    KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D bK q_mprim oa := by
  obtain ⟨⟨g, hQ_ki, hQ_mp, ⟨Sp, r, p, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S bK) q ≤
        ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudgetWords S bK n_ki) q := by
    rintro (_ | kq)
    · exact le_rfl
    · exact hndlKeyIndAnsBudget_le_hndlKeyIndAnsBudgetWords S bK n_ki kq
  refine ⟨⟨g, ?_, ?_, ⟨Sp, r, p, dOut, hBits, fun x hx => ?_⟩, hEq⟩, hFit⟩
  · convert hQ_ki using 2; rename_i x; rcases x with _ | (_ | _) <;> rfl
  · convert hQ_mp using 2; rename_i x; rcases x with _ | (_ | _) <;> rfl
  · obtain ⟨hH, hC, _, hE⟩ := hRun x hx
    exact ⟨let ⟨c₀, hL, hR⟩ := hH; ⟨c₀, hL, ramRunHaltsAt_mono_ans_kb hAnsLe hR⟩,
      fun c₀ hL => ramCanonQueriesWhere_mono_ans_kb hAnsLe (hC c₀ hL),
      eqOnAnsAt_mono_ans_kb hAnsLe hE⟩

/-- Protocol-level 1-key HNDL real-HKDF handshake insecurity over `KeyIndHndlMPrimRAMWithin`
(HNDL counterpart of `HeadlineAbstract.InSecKeyInd1KeyRealMPrim`). -/
@[expose] noncomputable def InSecKeyInd1KeyHndlMPrim (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup)
    (MP : ModelPrimBundle ℓ Pt) (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : BoundedAdv (KeyIndAdversary S) bK)
    (_ : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D bK q_mprim B.1.run),
    KeyInd1KeyHndlAdvantage S MP.P B.1

theorem le_inSecKeyInd1KeyHndlMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w n_ki T D : ℕ} {bK : QueryBudget} {q_mprim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) bK)
    (hRAM : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D bK q_mprim B.1.run) :
    KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      InSecKeyInd1KeyHndlMPrim ℓ Pt S MP w n_ki T D bK q_mprim :=
  le_iSup_of_le B (le_iSup_of_le hRAM le_rfl)

/-! ### `keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt` via Counter-Capped HNDL Oracle -/

private def pqxdhKeyIndImpl1KeyHndlCapped (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S × ℕ × ℕ) ProbComp) := fun q =>
  StateT.mk fun s =>
    let st := s.1
    let rOn := s.2.1
    let rTot := s.2.2
    if rTot = 0 then pure (.noneResp, (st, rOn, 0))
    else match q with
    | .roQuery secrets => do
        let (r, st') ← (pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st
        pure (r, (st', rOn, rTot - 1))
    | q =>
        if rOn = 0 then pure (.noneResp, (st, 0, rTot - 1))
        else do
          let (r, st') ← (pqxdhKeyIndImpl1KeyHndl S P q).run st
          pure (r, (st', rOn - 1, rTot - 1))

private theorem simulateQ_hndlCapped_fst_eq {S : Setup} {P : Primitives} {α : Type}
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (st : KeyIndState S) (rOn rTot : ℕ),
      IsQueryBoundP oa isKeyIndOnlineQuery rOn →
      IsQueryBoundP oa (fun q => isGameQuery q = true) rTot →
      Prod.map id Prod.fst <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndState S × ℕ × ℕ) ProbComp) +
            pqxdhKeyIndImpl1KeyHndlCapped S P) oa).run (st, rOn, rTot) =
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndState S) ProbComp) +
            pqxdhKeyIndImpl1KeyHndl S P) oa).run st := by
  let implCap : QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S × ℕ × ℕ) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S × ℕ × ℕ) ProbComp) +
      pqxdhKeyIndImpl1KeyHndlCapped S P
  let implFull : QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      pqxdhKeyIndImpl1KeyHndl S P
  change ∀ (st : KeyIndState S) (rOn rTot : ℕ),
    IsQueryBoundP oa isKeyIndOnlineQuery rOn →
    IsQueryBoundP oa (fun q => isGameQuery q = true) rTot →
    Prod.map id Prod.fst <$> (simulateQ implCap oa).run (st, rOn, rTot) =
      (simulateQ implFull oa).run st
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro st rOn rTot _ _
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      intro st rOn rTot hOn hTot
      rw [isQueryBoundP_query_bind_iff] at hOn hTot
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
      rcases q with u | kq
      · have hL : (implCap (.inl u)).run (st, rOn, rTot) =
            ((fun a => (a, (st, rOn, rTot))) <$> ($ᵗ Fin (u + 1) : ProbComp (Fin (u + 1)))) := by
          change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
            fun a => pure (a, (st, rOn, rTot))) = _
          rw [map_eq_bind_pure_comp]; rfl
        have hR : (implFull (.inl u)).run st =
            ((fun a => (a, st)) <$> ($ᵗ Fin (u + 1) : ProbComp (Fin (u + 1)))) := by
          change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>=
            fun a => pure (a, st)) = _
          rw [map_eq_bind_pure_comp]; rfl
        rw [hL, hR, bind_map_left, bind_map_left]
        refine bind_congr fun a => ?_
        have hOn' : IsQueryBoundP (mx a) isKeyIndOnlineQuery rOn := by
          simpa [isKeyIndOnlineQuery] using hOn.2 a
        have hTot' : IsQueryBoundP (mx a) (fun q => isGameQuery q = true) rTot := hTot.2 a
        exact ih a st rOn rTot hOn' hTot'
      · have hTotPos : 0 < rTot := hTot.1.resolve_left (by simp [isGameQuery])
        have hTotNe : rTot ≠ 0 := by omega
        have hTotNext : ∀ a, IsQueryBoundP (mx a) (fun q => isGameQuery q = true) (rTot - 1) :=
          fun a => hTot.2 a
        by_cases hro : ∃ secrets, kq = .roQuery secrets
        · rcases hro with ⟨secrets, rfl⟩
          have hOnNext : ∀ a, IsQueryBoundP (mx a) isKeyIndOnlineQuery rOn := by
            intro a; simpa [isKeyIndOnlineQuery] using hOn.2 a
          have hStep : (implCap (.inr (.roQuery secrets))).run (st, rOn, rTot) =
              ((pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st >>=
                fun p => pure (p.1, (p.2, rOn, rTot - 1))) := by
            change (if rTot = 0 then _ else _) = _
            simp [hTotNe]
          have hStepR : (implFull (.inr (.roQuery secrets))).run st =
              (pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st := rfl
          rw [hStep, hStepR, bind_assoc]
          simp only [pure_bind]
          exact bind_congr fun p => ih p.1 p.2 rOn (rTot - 1) (hOnNext p.1) (hTotNext p.1)
        · have hOnK : isKeyIndOnlineQuery (S := S) (.inr kq) := by
            cases kq with | roQuery secrets => exact absurd ⟨secrets, rfl⟩ hro | _ => trivial
          have hOnPos : 0 < rOn := hOn.1.resolve_left (fun h => h hOnK)
          have hOnNe : rOn ≠ 0 := by omega
          have hOnNext : ∀ a, IsQueryBoundP (mx a) isKeyIndOnlineQuery (rOn - 1) := by
            intro a; simpa [hOnK] using hOn.2 a
          have hStep : (implCap (.inr kq)).run (st, rOn, rTot) =
              ((pqxdhKeyIndImpl1KeyHndl S P kq).run st >>=
                fun p => pure (p.1, (p.2, rOn - 1, rTot - 1))) := by
            cases kq with
            | roQuery secrets => exact absurd ⟨secrets, rfl⟩ hro
            | _ =>
                change (if rTot = 0 then _ else if rOn = 0 then _ else _) = _
                simp [hTotNe, hOnNe]
          have hStepR : (implFull (.inr kq)).run st =
              (pqxdhKeyIndImpl1KeyHndl S P kq).run st := rfl
          rw [hStep, hStepR, bind_assoc]
          simp only [pure_bind]
          exact bind_congr fun p => ih p.1 p.2 (rOn - 1) (rTot - 1) (hOnNext p.1) (hTotNext p.1)

private structure KeyIndStateHndlShort (S : Setup) (bK : QueryBudget)
    (s : KeyIndState S × ℕ × ℕ) : Prop where
  short : KeyIndStateShort s.1
  ekSk : ∀ e ∈ s.1.sessions, e.ekASk.length ≤ 32
  setup : KeyIndSetupBounded S s.1
  cntOn : s.1.principals.length + s.1.spkBundles.length + s.1.opkEntries.length +
      s.1.sessions.length + s.2.1 ≤ bK.q_on
  cntTot : s.1.principals.length + s.1.spkBundles.length + s.1.opkEntries.length +
      s.1.sessions.length + s.2.2 ≤ bK.q_total

private theorem keyIndStateHndlShort_empty (S : Setup) (bK : QueryBudget) (secb : Bool) :
    KeyIndStateHndlShort S bK (KeyIndState.empty S secb, bK.q_on, bK.q_total) :=
  ⟨keyIndStateShort_empty S secb, by simp [KeyIndState.empty], KeyIndSetupBounded.empty S secb,
   by simp [KeyIndState.empty], by simp [KeyIndState.empty]⟩

private theorem stateT_bind_mem_loc {σ α β : Type} {m : StateT σ ProbComp α}
    {k : α → StateT σ ProbComp β} {st : σ} {out : β × σ}
    (h : out ∈ support ((m >>= k).run st)) :
    ∃ mid ∈ support (m.run st), out ∈ support ((k mid.1).run mid.2) := by
  simpa [StateT.run_bind, support_bind, Set.mem_iUnion] using h

private theorem stateT_monadLift_mem_loc {σ α : Type} {c : ProbComp α} {st : σ} {a : α} {s' : σ}
    (h : (a, s') ∈ support ((liftM c : StateT σ ProbComp α).run st)) :
    a ∈ support c ∧ s' = st := by
  change (a, s') ∈ support (c >>= fun x => pure (x, st)) at h
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨a', ha', rfl, rfl⟩ := h
  exact ⟨ha', rfl⟩

private theorem sampleBytes32_len_loc {bs : SignalPqxdh.Bytes} (h : bs ∈ support sampleBytes32) :
    bs.length = 32 := by
  simp only [sampleBytes32, support_map, Set.mem_image] at h
  obtain ⟨_, -, rfl⟩ := h
  simp [SignalPqxdh.word256ToBytes]

private theorem sampleDRKey96_len_loc {dk : SignalPqxdh.DRKey} (h : dk ∈ support sampleDRKey96) :
    dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨rk, hrk, ck, hck, pk, hpk, rfl⟩ := h
  exact ⟨(sampleBytes32_len_loc hrk).le, (sampleBytes32_len_loc hck).le, (sampleBytes32_len_loc hpk).le⟩

private theorem sampleKemKeyGen_pk_len_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {kp : SignalPqxdh.Bytes × SignalPqxdh.Bytes} (hkp : kp ∈ support (sampleKemKeyGen P)) :
    kp.1.length ≤ 1568 := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff] at hkp
  obtain ⟨seed, -, rfl⟩ := hkp
  have hk := (hP.kemKeyGen_valid seed).1
  dsimp only [SignalPqxdh.kyberPkLen] at hk
  omega

private theorem evalHkdfOrRo_false_short_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (roCache : List (SignalPqxdh.Bytes × SignalPqxdh.DRKey))
    (hRo : ∀ c ∈ roCache,
      c.2.rootKey.length ≤ 32 ∧ c.2.chainKey.length ≤ 32 ∧ c.2.pqrKey.length ≤ 32)
    (secrets : SignalPqxdh.Bytes)
    {out : SignalPqxdh.DRKey × List (SignalPqxdh.Bytes × SignalPqxdh.DRKey)}
    (hout : out ∈ support (evalHkdfOrRo false P roCache secrets)) :
    (out.1.rootKey.length ≤ 32 ∧ out.1.chainKey.length ≤ 32 ∧ out.1.pqrKey.length ≤ 32) ∧
      ∀ c ∈ out.2,
        c.2.rootKey.length ≤ 32 ∧ c.2.chainKey.length ≤ 32 ∧ c.2.pqrKey.length ≤ 32 := by
  unfold evalHkdfOrRo at hout
  simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  have hd := hkdfDerive96_byte_lens hP secrets
  exact ⟨⟨hd.1.le, hd.2.1.le, hd.2.2.le⟩, hRo⟩

private theorem shortAnsAt_hndl_of_nominal {S : Setup} {bK : QueryBudget} (q : KeyIndQuery S)
    (r : KeyIndResponse)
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
          (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
          b.pqspkSig.length ≤ 64
      | .dhSecretsResp _ _ _ _ => False) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q r :=
  Nat.le_trans (keyIndResponse_shortAns_of_nominal S le_rfl q r hr).2
    (Nat.add_le_add_left (keyIndAnsBudget_le_hndlKeyIndAnsBudget S bK q) _)

private def dhSumLen {S : Setup} (st : KeyIndState S) : ℕ :=
  st.principals.length + st.spkBundles.length + st.opkEntries.length + st.sessions.length

private theorem recordKeyIndResp_hndl_loc {S : Setup} {P : Primitives} {st : KeyIndState S}
    (hst : KeyIndStateShort st) (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    (r : SignalPqxdh.KeyIndRespEntry S)
    (hdr : r.drKeyReal.rootKey.length ≤ 32 ∧ r.drKeyReal.chainKey.length ≤ 32 ∧
      r.drKeyReal.pqrKey.length ≤ 32)
    {out : Unit × KeyIndState S} (hout : out ∈ support ((recordKeyIndResp S P r).run st)) :
    KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
      dhSumLen out.2 = dhSumLen st := by
  unfold recordKeyIndResp at hout
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  rcases hfind : st.sessions.find? _ with _ | s0
  · rw [hfind] at hout
    obtain ⟨⟨dkRand, st1⟩, hdk, hout⟩ := stateT_bind_mem_loc hout
    obtain ⟨hdkMem, rfl⟩ := stateT_monadLift_mem_loc hdk
    have hdkL := sampleDRKey96_len_loc hdkMem
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    refine ⟨⟨hst.prins, hst.spks, hst.opks, hst.sess, fun x hx => ?_, hst.ro⟩, hek, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hdr.1, hdr.2.1, hdr.2.2, hdkL.1, hdkL.2.1, hdkL.2.2⟩
    · exact hst.resps x hrest
  · rw [hfind] at hout; dsimp only at hout
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    have hs0 := hst.sess s0 (List.mem_of_find?_eq_some hfind)
    refine ⟨⟨hst.prins, hst.spks, hst.opks, hst.sess, fun x hx => ?_, hst.ro⟩, hek, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hdr.1, hdr.2.1, hdr.2.2, hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩
    · exact hst.resps x hrest

set_option maxHeartbeats 800000 in
private theorem runKeyIndInitiate_hndl_loc {S : Setup} {P : Primitives} {bK : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    {st : KeyIndState S} (hst : KeyIndStateShort st)
    (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((runKeyIndInitiate false S P sid u bundle).run st)) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out.1 ∧
      KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
      dhSumLen out.2 ≤ dhSumLen st + 1 := by
  have hNone : ∀ {out' : KeyIndResponse × KeyIndState S},
      out' ∈ support ((pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp _).run st) →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out'.1 ∧
        KeyIndStateShort out'.2 ∧ (∀ e ∈ out'.2.sessions, e.ekASk.length ≤ 32) ∧
        dhSumLen out'.2 ≤ dhSumLen st + 1 := by
    intro out' h'
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h'
    subst h'
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial, hst, hek, Nat.le_succ _⟩
  unfold runKeyIndInitiate at hout
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  by_cases hany : (st.sessions.any fun e => e.sid == sid) = true
  · simp only [hany, ↓reduceIte] at hout; exact hNone hout
  simp only [hany, Bool.false_eq_true, ↓reduceIte] at hout
  rcases hfind : st.principals.find? _ with _ | ⟨uid, uEntry⟩
  · rw [hfind] at hout; exact hNone hout
  rw [hfind] at hout; dsimp only at hout
  have hu := hst.prins (uid, uEntry) (List.mem_of_find?_eq_some hfind)
  by_cases hkosk : (!SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries
      st.advKeys bundle) = true
  · simp only [hkosk, ↓reduceIte] at hout; exact hNone hout
  simp only [hkosk, Bool.false_eq_true, ↓reduceIte] at hout
  obtain ⟨⟨ekASk, st0⟩, hekS, hout⟩ := stateT_bind_mem_loc hout
  obtain ⟨hekMem, hst0⟩ := stateT_monadLift_mem_loc hekS; rw [hst0] at hout
  have hekLen : ekASk.length ≤ 32 := (sampleBytes32_len_loc hekMem).le
  obtain ⟨⟨kemCoins, st1⟩, hkc, hout⟩ := stateT_bind_mem_loc hout
  obtain ⟨_, hst1⟩ := stateT_monadLift_mem_loc hkc; rw [hst1] at hout
  split_ifs at hout
  · exact hNone hout
  rcases henc : P.kemEncaps bundle.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
  · rw [henc] at hout; exact hNone hout
  rw [henc] at hout; dsimp only at hout
  have hctLen : kemCt.length ≤ 1568 := by
    have hk := (hP.kemEncaps_len bundle.pqspkB kemCoins ss kemCt henc).2
    omega
  have hekPkLen : (P.x25519Base ekASk).length ≤ 32 := (hP.x25519Base_len ekASk).le
  obtain ⟨⟨⟨drKeyReal, roCache'⟩, st2⟩, hkdf, hout⟩ := stateT_bind_mem_loc hout
  obtain ⟨hkdfMem, hst2⟩ := stateT_monadLift_mem_loc hkdf; rw [hst2] at hout
  obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
  dsimp only [SignalPqxdh.keyIndPartnerRandKey?] at hout
  rcases hpart : st.respSessions.find? _ with _ | r0
  · rw [hpart] at hout
    obtain ⟨⟨drKeyRand, st3⟩, hdkR, hout⟩ := stateT_bind_mem_loc hout
    obtain ⟨hdkRMem, hst3⟩ := stateT_monadLift_mem_loc hdkR; rw [hst3] at hout
    have hdrRand := sampleDRKey96_len_loc hdkRMem
    obtain ⟨⟨_, st4⟩, hset, hout⟩ := stateT_bind_mem_loc hout
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
    rcases hset with ⟨_, hst4_eq⟩
    have hst4 : KeyIndStateShort st4 := by
      rw [hst4_eq]
      refine ⟨hst.prins, hst.spks, hst.opks, fun x hx => ?_, hst.resps, hro'⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hdrRand.1, hdrRand.2.1, hdrRand.2.2⟩
      · exact hst.sess x hrest
    have hek4 : ∀ e ∈ st4.sessions, e.ekASk.length ≤ 32 := by
      rw [hst4_eq]; intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hekLen
      · exact hek e hrest
    have hsum4 : dhSumLen st4 ≤ dhSumLen st + 1 := by
      rw [hst4_eq]; unfold dhSumLen; simp; omega
    rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
      rw [hfhp] at hout <;> dsimp only at hout <;>
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout)
    · exact ⟨shortAnsAt_hndl_of_nominal q _
        ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hu.2.1, hekPkLen, hctLen⟩, hst4, hek4, hsum4⟩
    · exact ⟨shortAnsAt_hndl_of_nominal q _ ⟨hu.2.1, hekPkLen, hctLen⟩, hst4, hek4, hsum4⟩
  · rw [hpart] at hout
    have hr0 := hst.resps r0 (List.mem_of_find?_eq_some hpart)
    obtain ⟨⟨_, st4⟩, hset, hout⟩ := stateT_bind_mem_loc hout
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
    rcases hset with ⟨_, hst4_eq⟩
    have hst4 : KeyIndStateShort st4 := by
      rw [hst4_eq]
      refine ⟨hst.prins, hst.spks, hst.opks, fun x hx => ?_, hst.resps, hro'⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hr0.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.2.2.2⟩
      · exact hst.sess x hrest
    have hek4 : ∀ e ∈ st4.sessions, e.ekASk.length ≤ 32 := by
      rw [hst4_eq]; intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hekLen
      · exact hek e hrest
    have hsum4 : dhSumLen st4 ≤ dhSumLen st + 1 := by
      rw [hst4_eq]; unfold dhSumLen; simp; omega
    rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
      rw [hfhp] at hout <;> dsimp only at hout <;>
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout)
    · exact ⟨shortAnsAt_hndl_of_nominal q _
        ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hu.2.1, hekPkLen, hctLen⟩, hst4, hek4, hsum4⟩
    · exact ⟨shortAnsAt_hndl_of_nominal q _ ⟨hu.2.1, hekPkLen, hctLen⟩, hst4, hek4, hsum4⟩

set_option maxHeartbeats 1200000 in
private theorem pqxdhKeyIndImpl1KeyReal_hndlStep {S : Setup} {P : Primitives} {bK : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S) (hne : q ≠ .revealDhSecrets)
    {st : KeyIndState S} (hst : KeyIndStateShort st)
    (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    (hsetup : KeyIndSetupBounded S st)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P q).run st)) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out.1 ∧
      KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
      KeyIndSetupBounded S out.2 ∧
      dhSumLen out.2 ≤ dhSumLen st + (match q with | .roQuery _ => 0 | _ => 1) := by
  have hSetup' : KeyIndSetupBounded S out.2 :=
    (pqxdhKeyIndImpl1KeyReal_preserves_setupBounded q hsetup hout).1
  have hNone : ∀ {out' : KeyIndResponse × KeyIndState S},
      out' ∈ support ((pure KeyIndResponse.noneResp : StateT (KeyIndState S) ProbComp _).run st) →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out'.1 ∧
        KeyIndStateShort out'.2 ∧ (∀ e ∈ out'.2.sessions, e.ekASk.length ≤ 32) ∧
        KeyIndSetupBounded S out'.2 ∧
        dhSumLen out'.2 ≤ dhSumLen st + (match q with | .roQuery _ => 0 | _ => 1) := by
    intro out' h'
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h'
    subst h'
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial, hst, hek, hsetup, Nat.le_add_right _ _⟩
  cases q with
  | revealDhSecrets => exact absurd rfl hne
  | initPrin u =>
      unfold pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      obtain ⟨⟨secIKA0, st0⟩, hs0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hs0Mem, hst0⟩ := stateT_monadLift_mem_loc hs0; rw [hst0] at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have h0 : secIKA0.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
      have hpk0 : (P.x25519Base secIKA0).length ≤ 32 := (hP.x25519Base_len secIKA0).le
      refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hpk0, hpk0⟩,
        ⟨fun p hp => ?_, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨h0, hpk0, h0, hpk0⟩
        · exact hst.prins p hrest
      · dsimp only [dhSumLen]; simp; omega
  | roQuery secrets =>
      unfold pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      obtain ⟨⟨⟨dk, roCache'⟩, st0⟩, hkdf, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hkdfMem, hst0⟩ := stateT_monadLift_mem_loc hkdf; rw [hst0] at hout
      obtain ⟨hdk, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro secrets hkdfMem
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨shortAnsAt_hndl_of_nominal _ _ hdk,
        ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩, hek, hSetup', le_rfl⟩
  | corruptIK u =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hf : st.principals.find? _ with _ | ⟨idx, uEntry⟩
      · rw [hf] at hout; exact hNone hout
      rw [hf] at hout; dsimp only at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hu := hst.prins (idx, uEntry) (List.mem_of_find?_eq_some hf)
      refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hu.1, hu.2.2.1⟩,
        ⟨fun p hp => ?_, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', ?_⟩
      · obtain ⟨⟨i0, e0⟩, hm0, hmap⟩ := List.mem_map.mp hp
        have h0 := hst.prins (i0, e0) hm0
        split_ifs at hmap <;> subst hmap <;> exact h0
      · dsimp only [dhSumLen]; simp
  | genSPK u j =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      rcases hf : st.principals.find? _ with _ | ⟨idx, uEntry⟩
      · rw [hf] at hout; exact hNone hout
      rw [hf] at hout; dsimp only at hout
      have hu := hst.prins (idx, uEntry) (List.mem_of_find?_eq_some hf)
      obtain ⟨⟨spkSk, st0⟩, hs0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hs0Mem, hst0⟩ := stateT_monadLift_mem_loc hs0; rw [hst0] at hout
      obtain ⟨⟨sigR1, st1⟩, hs1, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, hst1⟩ := stateT_monadLift_mem_loc hs1; rw [hst1] at hout
      obtain ⟨⟨⟨pqPk, pqSk⟩, st2⟩, hs2, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hs2Mem, hst2⟩ := stateT_monadLift_mem_loc hs2; rw [hst2] at hout
      obtain ⟨⟨sigR2, st3⟩, hs3, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, hst3⟩ := stateT_monadLift_mem_loc hs3; rw [hst3] at hout
      obtain ⟨⟨_, st4⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hSpkSk : spkSk.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
      have hSpkPk : (P.x25519Base spkSk).length ≤ 32 := (hP.x25519Base_len spkSk).le
      have hSig1 : (P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeEC (P.x25519Base spkSk)) sigR1).length ≤ 64 :=
        (sigSign_byte_len hP _ _ _).le
      have hPqPk : pqPk.length ≤ 1568 := sampleKemKeyGen_pk_len_loc hP hs2Mem
      have hSig2 : (P.sigSign uEntry.secIKAsign (SignalPqxdh.encodeKEM pqPk) sigR2).length ≤ 64 :=
        (sigSign_byte_len hP _ _ _).le
      refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hu.2.1, hSpkPk, hSig1, (fun _ h => by cases h), hPqPk, hSig2⟩,
        ⟨hst.prins, fun x hx => ?_, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨hSpkSk, hSpkPk, hSig1, hPqPk, hSig2⟩
        · exact hst.spks x hrest
      · dsimp only [dhSumLen]; simp; omega
  | genOPK u j o =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      obtain ⟨⟨opkSk, st0⟩, hs0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hs0Mem, hst0⟩ := stateT_monadLift_mem_loc hs0; rw [hst0] at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hSk : opkSk.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
      have hPk : (P.x25519Base opkSk).length ≤ 32 := (hP.x25519Base_len opkSk).le
      refine ⟨shortAnsAt_hndl_of_nominal _ _ hPk,
        ⟨hst.prins, hst.spks, fun x hx => ?_, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨hSk, hPk⟩
        · exact hst.opks x hrest
      · dsimp only [dhSumLen]; simp; omega
  | initiateOPK u i bundle =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      obtain ⟨hA, hS, hE, hL⟩ := runKeyIndInitiate_hndl_loc hP _ (.sendOPK u i) u bundle hst hek hout
      exact ⟨hA, hS, hE, hSetup', hL⟩
  | initiateNoOPK u i bundle =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      obtain ⟨hA, hS, hE, hL⟩ := runKeyIndInitiate_hndl_loc hP _ (.sendNoOPK u i) u bundle hst hek hout
      exact ⟨hA, hS, hE, hSetup', hL⟩
  | acceptOPK k j o hdr =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      · exact hNone hout
      · exact hNone hout
      rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hfp] at hout; exact hNone hout
      rw [hfp] at hout; dsimp only at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩
      · rw [hfb] at hout; exact hNone hout
      rw [hfb] at hout; dsimp only at hout
      rcases hfo : st.opkEntries.find? _ with _ | ⟨_, _⟩
      · rw [hfo] at hout; exact hNone hout
      rw [hfo] at hout; dsimp only at hout
      split_ifs at hout
      · exact hNone hout
      rcases hacc : SignalPqxdh.Model.acceptKeys P _ with _ | _
      · rw [hacc] at hout; exact hNone hout
      rw [hacc] at hout; dsimp only at hout
      rcases hdec : P.kemDecaps _ _ with _ | ss
      · rw [hdec] at hout; exact hNone hout
      rw [hdec] at hout; dsimp only at hout
      obtain ⟨⟨⟨drKeyReal, roCache'⟩, st0⟩, hkdf, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hkdfMem, hst0⟩ := stateT_monadLift_mem_loc hkdf; rw [hst0] at hout
      obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, hst1_eq⟩
      have hst1 : KeyIndStateShort st1 := by
        subst hst1_eq
        refine ⟨hst.prins, hst.spks, fun x hx => ?_, hst.sess, hst.resps, hro'⟩
        obtain ⟨⟨i0, o0⟩, hm0, hmap⟩ := List.mem_map.mp hx
        have ho0 := hst.opks (i0, o0) hm0
        split_ifs at hmap <;> subst hmap <;> exact ho0
      have hek1 : ∀ e ∈ st1.sessions, e.ekASk.length ≤ 32 := by subst hst1_eq; exact hek
      have hsum1 : dhSumLen st1 = dhSumLen st := by subst hst1_eq; unfold dhSumLen; simp
      obtain ⟨⟨_, st2⟩, hrec, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hst2, hek2, hsum2⟩ := recordKeyIndResp_hndl_loc hst1 hek1 _ hdrReal hrec
      rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with _ | _ <;>
        rw [hfhp] at hout <;> dsimp only at hout <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout)
      · exact ⟨shortAnsAt_hndl_of_nominal _ _ hdrReal, hst2, hek2, hSetup',
          by dsimp only; rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩
      · exact ⟨shortAnsAt_hndl_of_nominal _ .acceptFreshResp trivial, hst2, hek2, hSetup',
          by dsimp only; rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩
  | acceptNoOPK k j l hdr =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · exact hNone hout
      · exact hNone hout
      · exact hNone hout
      rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hfp] at hout; exact hNone hout
      rw [hfp] at hout; dsimp only at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩
      · rw [hfb] at hout; exact hNone hout
      rw [hfb] at hout; dsimp only at hout
      rcases hacc : SignalPqxdh.Model.acceptKeys P _ with _ | _
      · rw [hacc] at hout; exact hNone hout
      rw [hacc] at hout; dsimp only at hout
      rcases hdec : P.kemDecaps _ _ with _ | ss
      · rw [hdec] at hout; exact hNone hout
      rw [hdec] at hout; dsimp only at hout
      obtain ⟨⟨⟨drKeyReal, roCache'⟩, st0⟩, hkdf, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hkdfMem, hst0⟩ := stateT_monadLift_mem_loc hkdf; rw [hst0] at hout
      obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, hst1_eq⟩
      have hst1 : KeyIndStateShort st1 := by
        subst hst1_eq
        exact ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩
      have hek1 : ∀ e ∈ st1.sessions, e.ekASk.length ≤ 32 := by subst hst1_eq; exact hek
      have hsum1 : dhSumLen st1 = dhSumLen st := by subst hst1_eq; unfold dhSumLen; simp
      obtain ⟨⟨_, st2⟩, hrec, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨hst2, hek2, hsum2⟩ := recordKeyIndResp_hndl_loc hst1 hek1 _ hdrReal hrec
      rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with _ | _ <;>
        rw [hfhp] at hout <;> dsimp only at hout <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout)
      · exact ⟨shortAnsAt_hndl_of_nominal _ _ hdrReal, hst2, hek2, hSetup',
          by dsimp only; rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩
      · exact ⟨shortAnsAt_hndl_of_nominal _ .acceptFreshResp trivial, hst2, hek2, hSetup',
          by dsimp only; rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩
  | testSession sid =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      by_cases htest : (!SignalPqxdh.isKeyIndSessionTestable st sid) = true
      · simp only [htest, ↓reduceIte] at hout; exact hNone hout
      simp only [htest, Bool.false_eq_true, ↓reduceIte] at hout
      rcases hfs : st.sessions.find? _ with _ | e
      · rw [hfs] at hout
        rcases hfr : st.respSessions.find? _ with _ | r
        · rw [hfr] at hout; exact hNone hout
        rw [hfr] at hout; dsimp only at hout
        obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
        have hdk : (if st.secb then r.drKeyReal else r.drKeyRand).rootKey.length ≤ 32 ∧
            (if st.secb then r.drKeyReal else r.drKeyRand).chainKey.length ≤ 32 ∧
            (if st.secb then r.drKeyReal else r.drKeyRand).pqrKey.length ≤ 32 := by
          cases st.secb <;> simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
        refine ⟨shortAnsAt_hndl_of_nominal _ _ hdk,
          ⟨hst.prins, hst.spks, hst.opks, hst.sess, fun x hx => ?_, hst.ro⟩, hek, hSetup', ?_⟩
        · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
          have hx0 := hst.resps x0 hm0
          split_ifs at hmap <;> subst hmap <;> exact hx0
        · dsimp only [dhSumLen]; omega
      rw [hfs] at hout; dsimp only at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have he := hst.sess e (List.mem_of_find?_eq_some hfs)
      have hdk : (if st.secb then e.drKeyReal else e.drKeyRand).rootKey.length ≤ 32 ∧
          (if st.secb then e.drKeyReal else e.drKeyRand).chainKey.length ≤ 32 ∧
          (if st.secb then e.drKeyReal else e.drKeyRand).pqrKey.length ≤ 32 := by
        cases st.secb <;> simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2]
      refine ⟨shortAnsAt_hndl_of_nominal _ _ hdk,
        ⟨hst.prins, hst.spks, hst.opks, fun x hx => ?_, hst.resps, hst.ro⟩, fun x hx => ?_,
        hSetup', ?_⟩
      · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
        have hx0 := hst.sess x0 hm0
        split_ifs at hmap <;> subst hmap <;> exact hx0
      · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
        have hx0 := hek x0 hm0
        split_ifs at hmap <;> subst hmap <;> exact hx0
      · dsimp only [dhSumLen]; simp
  | revealSessionKey sid =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hfs : st.sessions.find? _ with _ | e
      · rw [hfs] at hout
        rcases hfr : st.respSessions.find? _ with _ | r
        · rw [hfr] at hout; exact hNone hout
        rw [hfr] at hout; dsimp only at hout
        split_ifs at hout
        · exact hNone hout
        obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
        refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hr.1, hr.2.1, hr.2.2.1⟩,
          ⟨hst.prins, hst.spks, hst.opks, hst.sess, fun x hx => ?_, hst.ro⟩, hek, hSetup', ?_⟩
        · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
          have hx0 := hst.resps x0 hm0
          split_ifs at hmap <;> subst hmap <;> exact hx0
        · dsimp only [dhSumLen]; omega
      rw [hfs] at hout; dsimp only at hout
      split_ifs at hout
      · exact hNone hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have he := hst.sess e (List.mem_of_find?_eq_some hfs)
      refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨he.1, he.2.1, he.2.2.1⟩,
        ⟨hst.prins, hst.spks, hst.opks, fun x hx => ?_, hst.resps, hst.ro⟩, fun x hx => ?_,
        hSetup', ?_⟩
      · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
        have hx0 := hst.sess x0 hm0
        split_ifs at hmap <;> subst hmap <;> exact hx0
      · obtain ⟨x0, hm0, hmap⟩ := List.mem_map.mp hx
        have hx0 := hek x0 hm0
        split_ifs at hmap <;> subst hmap <;> exact hx0
      · dsimp only [dhSumLen]; simp
  | revealSpkSk u j =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨idx, bEntry⟩
      · rw [hfb] at hout; exact hNone hout
      rw [hfb] at hout; dsimp only at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hb := hst.spks (idx, bEntry) (List.mem_of_find?_eq_some hfb)
      refine ⟨shortAnsAt_hndl_of_nominal _ _ hb.1,
        ⟨hst.prins, fun x hx => ?_, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', ?_⟩
      · obtain ⟨⟨i0, b0⟩, hm0, hmap⟩ := List.mem_map.mp hx
        have hb0 := hst.spks (i0, b0) hm0
        split_ifs at hmap <;> subst hmap <;> exact hb0
      · dsimp only [dhSumLen]; simp
  | registerKey sk =>
      unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      dsimp only [registerAdvKey] at hout
      split_ifs at hout
      · exact hNone hout
      dsimp only at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨shortAnsAt_hndl_of_nominal _ _ (hP.x25519Base_len sk).le,
        ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup',
        by dsimp only [dhSumLen]; omega⟩

private theorem pqxdhKeyIndImpl1KeyHndlCapped_shortAnsAt {S : Setup} {P : Primitives}
    {bK : QueryBudget} (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S)
    (s : KeyIndState S × ℕ × ℕ) (hs : KeyIndStateHndlShort S bK s) :
    ∀ x ∈ support (((pqxdhKeyIndImpl1KeyHndlCapped S P) q).run s),
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q x.1 ∧
        KeyIndStateHndlShort S bK x.2 := by
  rcases s with ⟨st, rOn, rTot⟩
  intro x hx
  change x ∈ support (if rTot = 0 then pure (.noneResp, (st, rOn, 0)) else _) at hx
  by_cases hTot0 : rTot = 0
  · simp only [hTot0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial,
      ⟨hs.short, hs.ekSk, hs.setup, hs.cntOn, by simpa [hTot0] using hs.cntTot⟩⟩
  simp only [hTot0, ↓reduceIte] at hx
  cases q with
  | roQuery secrets =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      have hStep := pqxdhKeyIndImpl1KeyReal_hndlStep (bK := bK) hP (.roQuery secrets)
        (by intro h; cases h) hs.short hs.ekSk hs.setup hmem
      have hOn := hs.cntOn; have hTot := hs.cntTot; dsimp only at hOn hTot
      refine ⟨hStep.1, ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, ?_, ?_⟩⟩
      · have hL := hStep.2.2.2.2; dsimp only [dhSumLen] at hL ⊢; omega
      · have hL := hStep.2.2.2.2; dsimp only [dhSumLen] at hL ⊢; omega
  | revealDhSecrets =>
      have hOn := hs.cntOn; have hTot := hs.cntTot; dsimp only at hOn hTot
      by_cases hOn0 : rOn = 0
      · simp only [hOn0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨shortAnsAt_hndl_of_nominal _ .noneResp trivial,
          ⟨hs.short, hs.ekSk, hs.setup, by dsimp only; omega, by dsimp only; omega⟩⟩
      simp only [hOn0, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl at hmem
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, Bool.false_eq_true,
        ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, hstEq⟩
      rw [hstEq]
      have h1 : ∀ y ∈ st.principals.map (fun (_, e) => e.secIKA0), y.length ≤ 32 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩; exact (hs.short.prins p hp).1
      have h2 : ∀ y ∈ st.spkBundles.map (fun (_, b) => b.spkSk), y.length ≤ 32 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; exact (hs.short.spks b hb).1
      have h3 : ∀ y ∈ st.opkEntries.map (fun (_, o) => o.opkSk), y.length ≤ 32 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨o, ho, rfl⟩; exact (hs.short.opks o ho).1
      have h4 : ∀ y ∈ st.sessions.map (fun e => e.ekASk), y.length ≤ 32 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨e, he, rfl⟩; exact hs.ekSk e he
      have hEnc := encode_dhSecretsResp_len_le _ _ _ _ h1 h2 h3 h4
      simp only [List.length_map] at hEnc
      have hSumSetup : st.principals.length + st.spkBundles.length + st.opkEntries.length +
          st.sessions.length ≤ S.N_dh :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          hs.setup.principals_le hs.setup.spkBundles_le) hs.setup.opkEntries_le) hs.setup.sessions_le
      have hSumMin : st.principals.length + st.spkBundles.length + st.opkEntries.length +
          st.sessions.length ≤ min (min bK.q_on bK.q_total) S.N_dh := by omega
      have hShort : ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) .revealDhSecrets
          (.dhSecretsResp (st.principals.map (fun (_, e) => e.secIKA0))
            (st.spkBundles.map (fun (_, b) => b.spkSk))
            (st.opkEntries.map (fun (_, o) => o.opkSk))
            (st.sessions.map (fun e => e.ekASk))) := by
        change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
            BitCodec.encode (KeyIndResponse.dhSecretsResp _ _ _ _)).length ≤
          (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length +
            hndlKeyIndAnsBudget S bK .revealDhSecrets
        rw [List.length_append]
        dsimp only [hndlKeyIndAnsBudget]
        omega
      exact ⟨hShort, ⟨hs.short, hs.ekSk, hs.setup, by dsimp only; omega, by dsimp only; omega⟩⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | revealSessionKey _ | revealSpkSk _ _ | registerKey _ =>
      have hOn := hs.cntOn; have hTot := hs.cntTot; dsimp only at hOn hTot
      by_cases hOn0 : rOn = 0
      · simp only [hOn0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨shortAnsAt_hndl_of_nominal _ .noneResp trivial,
          ⟨hs.short, hs.ekSk, hs.setup, by dsimp only; omega, by dsimp only; omega⟩⟩
      simp only [hOn0, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      have hStep := pqxdhKeyIndImpl1KeyReal_hndlStep (bK := bK) hP _
        (by intro h; cases h) hs.short hs.ekSk hs.setup hmem
      refine ⟨hStep.1, ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, ?_, ?_⟩⟩
      · have hL := hStep.2.2.2.2; dsimp only [dhSumLen] at hL ⊢; omega
      · have hL := hStep.2.2.2.2; dsimp only [dhSumLen] at hL ⊢; omega

/-- **Unconditional `KeyInd1KeyHndlAdvantage` equality under `deqOnAnsAt (hndlKeyIndAnsBudget S bK)`**
for any `QueryBounded` `KeyInd` adversaries `B₁, B₂` (including `.revealDhSecrets`). -/
theorem keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {bK : QueryBudget} {B₁ B₂ : KeyIndAdversary S}
    (hB₁ : QueryBounded B₁ bK) (hB₂ : QueryBounded B₂ bK)
    (hDeq : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK) B₁.run B₂.run) :
    KeyInd1KeyHndlAdvantage S P B₁ = KeyInd1KeyHndlAdvantage S P B₂ := by
  unfold KeyInd1KeyHndlAdvantage pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  congr 1
  apply EvalDistEq.evalDist_eq
  refine EvalDistEq.bind (EvalDistEq.refl _) fun secb => ?_
  dsimp only
  have hCap1 := simulateQ_hndlCapped_fst_eq (S := S) (P := P) B₁.run
    (KeyIndState.empty S secb) bK.q_on bK.q_total hB₁.2.2.2.2 hB₁.2.2.2.1
  have hCap2 := simulateQ_hndlCapped_fst_eq (S := S) (P := P) B₂.run
    (KeyIndState.empty S secb) bK.q_on bK.q_total hB₂.2.2.2.2 hB₂.2.2.2.1
  have hDeqCap := simulateQ_stateT_deq_of_deqOnAnsAt (spec := keyIndSpec S)
    (hndlKeyIndAnsBudget S bK) (KeyIndStateHndlShort S bK)
    (pqxdhKeyIndImpl1KeyHndlCapped S P) (pqxdhKeyIndImpl1KeyHndlCapped_shortAnsAt hP) hDeq
    (KeyIndState.empty S secb, bK.q_on, bK.q_total) (keyIndStateHndlShort_empty S bK secb)
  have hDeqUn := hDeqCap.map (Prod.map id Prod.fst)
  rw [hCap1, hCap2] at hDeqUn
  exact EvalDistEq.bind hDeqUn fun _ => EvalDistEq.refl _

theorem keyInd1KeyHndl_advantage_eq_of_eqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {bK : QueryBudget} {B₁ B₂ : KeyIndAdversary S}
    (hB₁ : QueryBounded B₁ bK) (hB₂ : QueryBounded B₂ bK)
    (hEq : _root_.MainSecurity.eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK)
      B₁.run B₂.run) :
    KeyInd1KeyHndlAdvantage S P B₁ = KeyInd1KeyHndlAdvantage S P B₂ :=
  keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt hP hB₁ hB₂
    (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsAt.of_eqOnAnsAt hEq)

end KeyIndHndlRamClass

/-! ## §2. HNDL `KindChain`/`KindObs` Predicates & Generic No-Bad-Query RAM Transfers -/

section HndlKindChainAndTransfer

/-- Dual-tracked (`qFuel` and per-kind `(c0, c1)`) 1-stage native loop halting, canonical-query,
`MPrim` count/word, and canonical `BhGA` response certificate for `R_kind` under HNDL budgets
(`hndlKeyIndAnsChal` on `keyIndSpec S` and `hndlBhAnsBudget` on `BhGA S ℓ`). -/
@[expose] def HndlKindLoopWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b bK : QueryBudget) (qStart w nIO S_R : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, T_rem, c_rem, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
      ∀ b_out : Bool,
        ∃ tF cF wF : ℕ,
          tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
          RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
            (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True)
            snap (BitCodec.encode b_out) ∧
          RAMPhaseCanonQueriesWhere W_chal w
            (fun _ qbs =>
              match qbs with
              | false :: _ => True
              | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
            R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
          RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out)
  | fuel + 1, c0, c1, T_rem, c_rem, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
      (∀ b_out : Bool,
        ∃ tF cF wF : ℕ,
          tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
          RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
            (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True)
            snap (BitCodec.encode b_out) ∧
          RAMPhaseCanonQueriesWhere W_chal w
            (fun _ qbs =>
              match qbs with
              | false :: _ => True
              | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
            R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
          RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
          RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out)) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if CryptoVerification.E2E.bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c1 - 1 else c1
        ∃ tH cH wH : ℕ,
          tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq ∧
          tH ≤ T_rem ∧ cH ≤ c_rem ∧ wH ≤ W_rem ∧
          RAMPhaseHaltsStepAt W_chal w R.handleP tH tH S_R ansChal
            (fun touched => ∀ a ∈ touched, a < S_R)
            (fun outBits snap' =>
              outBits ≠ [] →
                (∃ ans : (BhGA S ℓ).Range gq,
                  BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                    BitCodec.encode gq ++ outBits) ∧
                outBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
                BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
                HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R fuel c0' c1'
                  (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W_chal w
            (fun _ qbs =>
              match qbs with
              | false :: _ => True
              | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
            R.handleP tH ansChal snap (BitCodec.encode gq) ∧
          RAMPhaseMPrimCountAt W_chal w R.handleP tH cH ansChal snap (BitCodec.encode gq) ∧
          RAMPhaseMPrimWordsAt W_chal w R.handleP tH wH ansChal snap (BitCodec.encode gq))

/-- End-to-end 1-stage HNDL native chain certificate (`initP` → `HndlKindLoopWithin`). -/
@[expose] def HndlKindChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b bK : QueryBudget) (qStart w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ)
    (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
  ∃ tI cI wI : ℕ,
    tI ≤ R.tInit ∧ tI ≤ T_R ∧ cI ≤ c_R ∧ wI ≤ W_R ∧
    RAMPhaseHaltsStepAt W_chal w R.initP tI tI S_R ansChal
      (fun touched => ∀ a ∈ touched, a < S_R)
      (fun _ snap₀ =>
        HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R qFuel cnt0 cnt1
          (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W_chal w
      (fun _ qbs =>
        match qbs with
        | false :: _ => True
        | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
      R.initP tI ansChal (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W_chal w R.initP tI cI ansChal (RAMSnapshot.empty R.r)
      (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W_chal w R.initP tI wI ansChal (RAMSnapshot.empty R.r)
      (BitCodec.encode ())

/-- Honest-challenger (`restrictAnsAt (hndlKeyIndAnsBudget S bK) ∘ simMPrimAdv`) 1-stage loop
response certificate for HNDL `R_kind`. -/
@[expose] def HndlKindObsLoop {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b bK : QueryBudget) (qStart w nIO : ℕ)
    (R : OracleRAMTransducer) : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, _ => True
  | fuel + 1, c0, c1, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if CryptoVerification.E2E.bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c1 - 1 else c1
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq)))),
          p.1 ≠ [] ∧
          (∃ ans : (BhGA S ℓ).Range gq,
            BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
              BitCodec.encode gq ++ p.1 ∧
            (bhGame S ℓ).decR gq p.1 = ans) ∧
          p.1.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
          BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq p.1) ∧
          HndlKindObsLoop S ℓ MP b bK qStart w nIO R fuel c0' c1' p.2

/-- End-to-end honest-challenger 1-stage HNDL observation chain (`initP` → `HndlKindObsLoop`). -/
@[expose] def HndlKindObsChain {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b bK : QueryBudget) (qStart w nIO qFuel
      cnt0 cnt1 : ℕ) (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
          (BitCodec.encode ())))),
    HndlKindObsLoop S ℓ MP b bK qStart w nIO R qFuel cnt0 cnt1 p.2

/-! ### Generic No-Bad-Query Answer-Budget Transfer (`ramRun_transfer_of_noBadQuery`) -/

private theorem supportAnsAt_ramStepWithin_eq_of_not_query {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ} {c : RAMCfg r}
    (hNQ : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen)) :
    supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) =
      supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => rfl
  | some ins =>
      dsimp only
      split_ifs with hPreT
      · cases ins with
        | query ptr len out outLen => exact absurd hp (hNQ ptr len out outLen)
        | rand dst hi =>
            ext st
            simp only [ramStep, hp, bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind]
            constructor <;> (rintro ⟨v, hv⟩; refine ⟨v, ?_⟩; split_ifs at hv ⊢ <;>
              (try simp only [mem_supportAnsAt_pure] at hv ⊢) <;>
              (try split_ifs at hv ⊢ <;> simp only [mem_supportAnsAt_pure] at hv ⊢) <;> exact hv)
        | «macro» _ _ _ _ _ =>
            ext st; simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure]
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
        | halt _ _ =>
            ext st
            simp only [ramStep, hp]
            (try split_ifs) <;> simp only [pure_bind, mem_supportAnsAt_pure] <;>
              (try split_ifs <;> simp only [mem_supportAnsAt_pure])
      · rfl

private theorem supportAnsAt_ramStepWithin_eq_of_query_ansEq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ} {c : RAMCfg r}
    {ptr len out outLen : Fin r}
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    {q : W.Domain}
    (hDec : BitCodec.decode (α := W.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, []))
    (hAnsEq : ans₁ q = ans₂ q) :
    supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) =
      supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
  unfold ramStepWithin
  rw [hp]; dsimp only
  split_ifs with hPreT
  · unfold ramStep; rw [hp]; dsimp only
    split_ifs with hFitsA
    · rw [hDec]; dsimp only
      ext st
      simp only [bind_assoc, mem_supportAnsAt_query_inr_bind, ShortAnsAt, hAnsEq]
      constructor <;>
        (rintro ⟨ans, hSh, hRest⟩; refine ⟨ans, hSh, ?_⟩;
         split_ifs at hRest ⊢ <;>
           (try simp only [pure_bind] at hRest ⊢; try split_ifs at hRest ⊢) <;>
           simpa [mem_supportAnsAt_pure] using hRest)
    · ext st; simp [mem_supportAnsAt_pure]
  · ext st; simp [mem_supportAnsAt_pure]

/-- **Generic No-Bad-Query Transfer:** whenever `p` satisfies `ramCanonQueriesWhere ... qBufOK`
under `ans₁`, and every `qBufOK`-admitted query decodes to a `q` with `ans₁ q = ans₂ q`, then
`ramRunHaltsAt`, `ramCanonQueriesWhere`, `ramMPrimCountAt`, and `ramMPrimWordsAt` ALL transfer
simultaneously from `ans₁` to `ans₂` (for ANY fuel and ANY number of queries!). -/
theorem ramRun_transfer_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hBufAnsEq : ∀ rawLen bs, qBufOK rawLen bs →
      ∃ q : W.Domain, bs = BitCodec.encode q ∧ ans₁ q = ans₂ q) :
    ∀ {fuel c_rem W_rem : ℕ} {c : RAMCfg r},
      _root_.MainSecurity.ramCanonQueriesWhere W w qBufOK p T ans₁ fuel c →
      _root_.MainSecurity.ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c ∧
      (ramRunHaltsAt W w p T Q S ans₁ memOK post fuel c →
        ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c) ∧
      (ramMPrimCountAt W w p T ans₁ fuel c_rem c →
        ramMPrimCountAt W w p T ans₂ fuel c_rem c) ∧
      (ramMPrimWordsAt W w p T ans₁ fuel W_rem c →
        ramMPrimWordsAt W w p T ans₂ fuel W_rem c)
  | 0, _, _, _, _ => ⟨trivial, id, fun _ => trivial, fun _ => trivial⟩
  | fuel + 1, c_rem, W_rem, c, ⟨hCan, hCanN⟩ => by
      have hStepEq : supportAnsAt (spec := W) ans₂
          (ramStepWithin (spec := W) w RAMMacros.none T p c) =
          supportAnsAt (spec := W) ans₁
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        cases hp : p[c.pc]? with
        | none =>
            exact supportAnsAt_ramStepWithin_eq_of_not_query (fun _ _ _ _ h => by rw [hp] at h; cases h)
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                rw [hp] at hCan
                by_cases hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T
                · obtain ⟨q, hEnc, hEq⟩ := hBufAnsEq _ _ (hCan hPreT)
                  have hDec : BitCodec.decode (α := W.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
                      some (q, []) := by
                    rw [hEnc]; simpa [List.append_nil] using hLaw q []
                  exact supportAnsAt_ramStepWithin_eq_of_query_ansEq hp hDec hEq
                · have hPreT' : ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
                  ext st
                  simp [ramStepWithin, hp, ramInstrPreCost, hPreT', mem_supportAnsAt_pure]
            | _ =>
                exact supportAnsAt_ramStepWithin_eq_of_not_query (fun _ _ _ _ h => by rw [hp] at h; cases h)
      refine ⟨⟨hCan, fun st hst => ?_⟩, fun ⟨ht, hq, hs, hm, hPre, hNext⟩ => ?_,
        fun hMC st hst => ?_, fun hMW st hst => ?_⟩
      · rw [hStepEq] at hst
        cases st with
        | next c' =>
            exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK) (post := post)
              hLaw hBufAnsEq (c_rem := 0) (W_rem := 0) (hCanN (.next c') hst)).1
        | fault | halt _ _ => trivial
      · refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
        rw [hStepEq] at hst
        have hN := hNext st hst
        cases st with
        | fault | halt _ _ => exact hN
        | next c' =>
            exact (ramRun_transfer_of_noBadQuery hLaw hBufAnsEq (c_rem := 0) (W_rem := 0)
              (hCanN (.next c') hst)).2.1 hN
      · rw [hStepEq] at hst
        have hM := hMC st hst
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            dsimp only at hM ⊢
            cases hp : p[c.pc]? with
            | none =>
                rw [hp] at hM; exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                  (post := post) hLaw hBufAnsEq (c_rem := c_rem) (W_rem := 0) (hCanN (.next c') hst)).2.2.1 hM
            | some ins =>
                rw [hp] at hM
                cases ins with
                | query ptr len out outLen =>
                    dsimp only at hM ⊢
                    split_ifs at hM ⊢ with hhd
                    · exact ⟨hM.1, (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                        (post := post) hLaw hBufAnsEq (c_rem := c_rem - 1) (W_rem := 0)
                        (hCanN (.next c') hst)).2.2.1 hM.2⟩
                    · exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                        (post := post) hLaw hBufAnsEq (c_rem := c_rem) (W_rem := 0)
                        (hCanN (.next c') hst)).2.2.1 hM
                | _ =>
                    exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                      (post := post) hLaw hBufAnsEq (c_rem := c_rem) (W_rem := 0)
                      (hCanN (.next c') hst)).2.2.1 hM
      · rw [hStepEq] at hst
        have hW := hMW st hst
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            dsimp only at hW ⊢
            cases hp : p[c.pc]? with
            | none =>
                rw [hp] at hW; exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                  (post := post) hLaw hBufAnsEq (c_rem := 0) (W_rem := W_rem)
                  (hCanN (.next c') hst)).2.2.2 hW
            | some ins =>
                rw [hp] at hW
                cases ins with
                | query ptr len out outLen =>
                    dsimp only at hW ⊢
                    split_ifs at hW ⊢ with hhd
                    · exact ⟨hW.1, (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                        (post := post) hLaw hBufAnsEq (c_rem := 0)
                        (W_rem := W_rem - (c'.time - c.time - 1))
                        (hCanN (.next c') hst)).2.2.2 hW.2⟩
                    · exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                        (post := post) hLaw hBufAnsEq (c_rem := 0) (W_rem := W_rem)
                        (hCanN (.next c') hst)).2.2.2 hW
                | _ =>
                    exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK)
                      (post := post) hLaw hBufAnsEq (c_rem := 0) (W_rem := W_rem)
                      (hCanN (.next c') hst)).2.2.2 hW

private theorem isQueryBoundP_zero_bind_support {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P]
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (hmx : mx.IsQueryBoundP P 0) (hf : ∀ a ∈ support mx, (f a).IsQueryBoundP P 0) :
    (mx >>= f).IsQueryBoundP P 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa using hf a (by simp)
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at hmx
      have hnp : ¬ P q := hmx.1.resolve_right (by omega)
      simp only [bind_assoc]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hnp, fun u => ?_⟩
      simp only [hnp, ↓reduceIte]
      exact ih u (by simpa [hnp] using hmx.2 u)
        (fun a ha => hf a (by simp only [mem_support_bind_iff, mem_support_query, true_and]; exact ⟨u, ha⟩))

/-- Lift a predicate `Bad : α → Prop` to `ℕ ⊕ α` (false on `.inl`). -/
@[expose] def badSumPred {α : Type} (Bad : α → Prop) : ℕ ⊕ α → Prop
  | .inl _ => False
  | .inr q => Bad q

instance instDecidablePredBadSumPred {α : Type} (Bad : α → Prop) [DecidablePred Bad] :
    DecidablePred (badSumPred Bad) := fun q => by
  cases q with
  | inl _ => exact isFalse id
  | inr q0 => dsimp only [badSumPred]; infer_instance

private noncomputable def castAnsImpl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ans₁ ans₂ : W.Domain → ℕ)
    (Bad : W.Domain → Prop) [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q)
    (hWit : ∀ q, Bad q → ∃ a : W.Range q, ShortAnsAt W ans₁ q a) :
    QueryImpl (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₁)
      (OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₂)) := fun q =>
  match q with
  | .inl u => liftM ((unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₂).query (.inl u))
  | .inr q0 =>
      if h : Bad q0 then
        pure ⟨Classical.choose (hWit q0 h), Classical.choose_spec (hWit q0 h)⟩
      else
        (fun ⟨a, ha⟩ => ⟨a, by unfold ShortAnsAt at ha ⊢; rw [hEq q0 h]; exact ha⟩) <$>
          liftM ((unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₂).query (.inr q0))

private theorem simulateQ_oracleSpec_query {ι : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : ι) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp [OracleSpec.query]

private theorem mem_support_oracleSpec_query {ι : Type} {spec : OracleSpec ι}
    (q : ι) (a : spec.Range q) :
    a ∈ support (query (spec := spec) q : OracleComp spec (spec.Range q)) ↔ True := by
  simp [OracleSpec.query]

private theorem isQueryBoundP_bind_of_zero_left_loc {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {P : ι → Prop} [DecidablePred P] {n : ℕ}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (hmx : mx.IsQueryBoundP P 0) (hf : ∀ a ∈ support mx, (f a).IsQueryBoundP P n) :
    (mx >>= f).IsQueryBoundP P n := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa using hf a (by simp)
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at hmx
      have hnp : ¬ P q := hmx.1.resolve_right (by omega)
      simp only [bind_assoc]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hnp, fun u => ?_⟩
      simp only [hnp, ↓reduceIte]
      exact ih u (by simpa [hnp] using hmx.2 u)
        (fun a ha => hf a (by simp only [mem_support_bind_iff, mem_support_query, true_and]; exact ⟨u, ha⟩))

private theorem isQueryBoundP_bind_of_zero_right_loc {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {P : ι → Prop} [DecidablePred P] {n : ℕ}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (hmx : mx.IsQueryBoundP P n) (hf : ∀ a ∈ support mx, (f a).IsQueryBoundP P 0) :
    (mx >>= f).IsQueryBoundP P n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure a => simpa using (hf a (by simp)).mono (Nat.zero_le n)
  | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at hmx
      simp only [bind_assoc]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hmx.1, fun u => ih u (hmx.2 u) fun a ha =>
        hf a (by simp only [mem_support_bind_iff, mem_support_query, true_and]; exact ⟨u, ha⟩)⟩

private theorem isQueryBoundP_query_bind_iff' {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] {q : ι} {mx : spec.Range q → OracleComp spec α} {n : ℕ} :
    ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx).IsQueryBoundP P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ u, (mx u).IsQueryBoundP P (if P q then n - 1 else n) := by
  simpa [OracleSpec.query] using
    (isQueryBoundP_query_bind_iff (spec := spec) (p := P) (t := q) (mx := mx) (n := n))

private theorem simulateQ_castAnsImpl_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} {Bad : W.Domain → Prop} [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q)
    (hWit : ∀ q, Bad q → ∃ a : W.Range q, ShortAnsAt W ans₁ q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α)
    (hB : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa).IsQueryBoundP
      (badSumPred Bad) 0) :
    simulateQ (castAnsImpl ans₁ ans₂ Bad hEq hWit)
        (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa) =
      simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₂) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q mx ih =>
      rcases q with u | q0
      · simp only [simulateQ_bind, simulateQ_spec_query, _root_.MainSecurity.restrictAnsAt] at hB ⊢
        rw [isQueryBoundP_query_bind_iff'] at hB
        simp only [simulateQ_oracleSpec_query, castAnsImpl]
        exact bind_congr fun v => ih v (by simpa [badSumPred] using hB.2 v)
      · simp only [simulateQ_bind, simulateQ_spec_query, _root_.MainSecurity.restrictAnsAt,
          bind_map_left] at hB ⊢
        rw [isQueryBoundP_query_bind_iff'] at hB
        have hNotBad : ¬ Bad q0 := hB.1.resolve_right (by omega)
        simp only [simulateQ_oracleSpec_query, castAnsImpl, hNotBad, ↓reduceDIte, bind_map_left]
        refine bind_congr fun a => ?_
        have hNext : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) (mx a.1)).IsQueryBoundP
            (badSumPred Bad) 0 := by
          simpa [badSumPred, hNotBad] using hB.2 ⟨a.1, by
            have ha := a.2; unfold ShortAnsAt at ha ⊢; rw [hEq q0 hNotBad]; exact ha⟩
        exact ih a.1 hNext

/-- Transfer `eqOnAnsAt` from `ans₁` to `ans₂` whenever `ans₁ = ans₂` off `Bad` and `oa₁` makes
zero `Bad` queries under `restrictAnsAt ans₁`. -/
theorem eqOnAnsAt_congr_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} {Bad : W.Domain → Prop} [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q)
    (hWit : ∀ q, Bad q → ∃ a : W.Range q, ShortAnsAt W ans₁ q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (hB1 : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa₁).IsQueryBoundP
      (badSumPred Bad) 0)
    (hAns : _root_.MainSecurity.eqOnAnsAt (spec := W) ans₁ oa₁ oa₂) :
    _root_.MainSecurity.eqOnAnsAt (spec := W) ans₂ oa₁ oa₂ := by
  have hB2 : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa₂).IsQueryBoundP
      (badSumPred Bad) 0 := by
    rw [← hAns]; exact hB1
  unfold _root_.MainSecurity.eqOnAnsAt at hAns ⊢
  rw [← simulateQ_castAnsImpl_restrictAnsAt hEq hWit oa₁ hB1,
    ← simulateQ_castAnsImpl_restrictAnsAt hEq hWit oa₂ hB2, hAns]

/-- Transfer `deqOnAnsAt` from `ans₁` to `ans₂` whenever `ans₁ = ans₂` off `Bad` and both `oa₁, oa₂`
make zero `Bad` queries under `restrictAnsAt ans₁`. -/
theorem deqOnAnsAt_congr_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} {Bad : W.Domain → Prop} [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q)
    (hWit : ∀ q, Bad q → ∃ a : W.Range q, ShortAnsAt W ans₁ q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (hB1 : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa₁).IsQueryBoundP
      (badSumPred Bad) 0)
    (hB2 : (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ans₁) oa₂).IsQueryBoundP
      (badSumPred Bad) 0)
    (hDeq : deqOnAnsAt (spec := W) ans₁ oa₁ oa₂) :
    deqOnAnsAt (spec := W) ans₂ oa₁ oa₂ := by
  intro σ impl hCoin s
  let ci := castAnsImpl ans₁ ans₂ Bad hEq hWit
  let impl' : QueryImpl (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₁)
      (StateT σ ProbComp) := fun q => simulateQ impl (ci q)
  have hComp : ∀ {β : Type} (c : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (spec := W) ans₁) β)
      (st : σ), (simulateQ impl (simulateQ ci c)).run st = (simulateQ impl' c).run st := by
    intro β c
    induction c using OracleComp.inductionOn with
    | pure x => intro _; simp
    | query_bind q k ih =>
        intro st
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, impl']
        exact bind_congr fun p => ih p.1 p.2
  rw [← simulateQ_castAnsImpl_restrictAnsAt hEq hWit oa₁ hB1,
    ← simulateQ_castAnsImpl_restrictAnsAt hEq hWit oa₂ hB2, hComp, hComp]
  refine hDeq σ impl' (fun n st => ?_) s
  have h1 := hCoin n st
  simpa [Computational.Proofs.WordRAM.Session.MapsCongr.advCoin, impl', ci, castAnsImpl,
    simulateQ_oracleSpec_query] using h1

/-- `KeyIndResponse.noneResp` is always `ShortAnsAt` under `keyIndAnsBudget S`. -/
theorem shortAnsAt_keyInd_noneResp (S : Setup) (kq : KeyIndQuery S) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) kq .noneResp := by
  have h := shortAnsAt_hndl_of_nominal (S := S) (bK := ⟨0, 0, 0, 0⟩) kq .noneResp trivial
  cases kq with
  | revealDhSecrets =>
      have hRo := shortAnsAt_hndl_of_nominal (S := S) (bK := ⟨0, 0, 0, 0⟩)
        (.roQuery []) .noneResp trivial
      unfold ShortAnsAt hndlKeyIndAnsBudget at hRo
      change (BitCodec.encode (KeyIndQuery.roQuery [] : KeyIndQuery S) ++
        BitCodec.encode (KeyIndResponse.noneResp)).length ≤
        (BitCodec.encode (KeyIndQuery.roQuery [] : KeyIndQuery S)).length + 2 ^ 17 at hRo
      rw [List.length_append] at hRo
      unfold ShortAnsAt keyIndAnsBudget
      change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
        BitCodec.encode (KeyIndResponse.noneResp)).length ≤
        (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length + 2 ^ 17
      rw [List.length_append]; omega
  | _ => simpa [hndlKeyIndAnsBudget, keyIndAnsBudget] using h

private theorem liftProbComp_query_bind_keyInd {S : Setup} {α : Type}
    (u : unifSpec.Domain) (mx : unifSpec.Range u → ProbComp α) :
    (liftM (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) :
        OracleComp (unifSpec + keyIndSpec S) α) =
      (query (spec := unifSpec + keyIndSpec S) (.inl u) >>= fun v =>
        (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α)) := by
  change simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S)))
    (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) = _
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

private theorem isQueryBoundP_zero_restrictAnsAt_liftProbComp {S : Setup}
    {ansK : KeyIndQuery S → ℕ} {Bad : KeyIndQuery S → Prop} [DecidablePred Bad]
    {α : Type} (pc : ProbComp α) :
    (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK)
      (liftM pc : OracleComp (unifSpec + keyIndSpec S) α)).IsQueryBoundP
      (badSumPred Bad) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]
      simp only [simulateQ_bind, simulateQ_oracleSpec_query, _root_.MainSecurity.restrictAnsAt]
      rw [isQueryBoundP_query_bind_iff']
      exact ⟨Or.inl id, fun v => by simpa [badSumPred] using ih v⟩

private theorem support_restrictAnsAt_liftProbComp {S : Setup}
    {ansK : KeyIndQuery S → ℕ} {α : Type} (pc : ProbComp α) :
    support (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK)
      (liftM pc : OracleComp (unifSpec + keyIndSpec S) α)) = support pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]
      ext y
      simp only [simulateQ_bind, simulateQ_oracleSpec_query, _root_.MainSecurity.restrictAnsAt,
        mem_support_bind_iff, mem_support_oracleSpec_query, mem_support_query, true_and, ih]
      exact Iff.rfl

private theorem support_liftProbComp_keyInd {S : Setup} {α : Type} (pc : ProbComp α) :
    support (liftM pc : OracleComp (unifSpec + keyIndSpec S) α) = support pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]
      ext y
      simp only [mem_support_bind_iff, mem_support_oracleSpec_query, mem_support_query, true_and, ih]
      exact Iff.rfl

/-- If `p` satisfies `RAMPhaseCanonQueriesWhere` forbidding `Bad` `KeyIndQuery`s under `ansKChal`
and `ansK₁ ≤ ansKChal`, then simulating `evalRAMPhase` through `simMPrimAdv` and
`restrictAnsAt ansK₁` makes zero `Bad` queries. -/
theorem evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    (hLaw : LawfulBitCodec (MPrimGA ℓ Pt + keyIndSpec S).Domain)
    (MP : ModelPrimBundle ℓ Pt)
    {r w T : ℕ} {p : RAMProgram r} {ansK₁ ansKChal : KeyIndQuery S → ℕ}
    (hLeChal : ∀ kq, ansK₁ kq ≤ ansKChal kq)
    (hShortMPrim : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a)
    {Bad : KeyIndQuery S → Prop} [DecidablePred Bad]
    {qBufOK : ℕ → List Bool → Prop}
    (hBuf : ∀ rawLen bs, qBufOK rawLen bs →
      ∃ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
        bs = BitCodec.encode q ∧ ∀ kq, q = .inr kq → ¬ Bad kq)
    {snap : RAMSnapshot r} {bs : List Bool}
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansKChal) snap bs) :
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK₁)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none p T snap bs))).IsQueryBoundP
      (badSumPred Bad) 0 := by
  intro W_chal
  have hAux : ∀ (fuel : ℕ) {c : RAMCfg r},
      _root_.MainSecurity.ramCanonQueriesWhere W_chal w qBufOK p T
        (ansBudgetSum (mprimAnsBudget ℓ) ansKChal) fuel c →
      (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK₁)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (ramRunWithin (spec := W_chal) w RAMMacros.none p T fuel c))).IsQueryBoundP
        (badSumPred Bad) 0 := by
    intro fuel
    induction fuel with
    | zero => intro _ _; simp
    | succ fuel ih =>
        intro c ⟨hCur, hNext⟩
        rw [ramRunWithin.eq_def]
        dsimp only
        rw [simulateQ_bind, simulateQ_bind]
        have hStep :
            (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK₁)
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (ramStepWithin (spec := W_chal) w RAMMacros.none T p c))).IsQueryBoundP
              (badSumPred Bad) 0 ∧
            ∀ st ∈ support (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := keyIndSpec S) ansK₁)
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (ramStepWithin (spec := W_chal) w RAMMacros.none T p c))),
              st ∈ supportAnsAt (spec := W_chal) (ansBudgetSum (mprimAnsBudget ℓ) ansKChal)
                (ramStepWithin (spec := W_chal) w RAMMacros.none T p c) := by
          unfold ramStepWithin
          cases hp : p[c.pc]? with
          | none =>
              refine ⟨by simp, fun st hst => ?_⟩
              simp [mem_supportAnsAt_pure] at hst ⊢; exact hst
          | some ins =>
              dsimp only
              split_ifs with hPreT
              · cases ins with
                | query ptr len out outLen =>
                    rw [hp] at hCur
                    have hPreQ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                      dsimp only [ramInstrPreCost] at hPreT; omega
                    obtain ⟨q, hEnc, hNB⟩ := hBuf _ _ (hCur hPreQ)
                    have hDec : BitCodec.decode (α := W_chal.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
                        some (q, []) := by
                      rw [hEnc]; simpa [List.append_nil] using hLaw q []
                    unfold ramStep; rw [hp]; dsimp only
                    split_ifs with hFitsA
                    · rw [hDec]; dsimp only
                      rcases q with mq | kq
                      · simp only [bind_assoc, simulateQ_bind, simulateQ_oracleSpec_query]
                        have hMq : ∃ pc : ProbComp ((MPrimGA ℓ Pt).Range mq),
                            simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq)) = liftM pc := by
                          rcases mq with p | p
                          · exact ⟨_, rfl⟩
                          · exact ⟨_, rfl⟩
                        rcases hMq with ⟨pc, hpc⟩
                        rw [hpc]
                        constructor
                        · refine isQueryBoundP_zero_bind_support
                            (isQueryBoundP_zero_restrictAnsAt_liftProbComp pc) fun a _ => ?_
                          split_ifs <;> simp only [pure_bind, simulateQ_pure] <;>
                            (try split_ifs) <;> simp
                        · intro st hst
                          simp only [mem_support_bind_iff] at hst
                          rcases hst with ⟨a, ha, x, hx, hst⟩
                          rw [mem_supportAnsAt_query_inr_bind]
                          have ha' : a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) := by
                            rw [hpc, support_liftProbComp_keyInd]
                            rwa [support_restrictAnsAt_liftProbComp] at ha
                          refine ⟨a, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
                            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansKChal mq a).mpr
                              (hShortMPrim mq a ha'), ?_⟩
                          split_ifs at hx ⊢
                          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
                            subst hx; dsimp only at hst
                            simp only [pure_bind]
                            split_ifs at hst ⊢ <;>
                              (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst;
                               rw [mem_supportAnsAt_pure]; exact hst)
                          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
                            subst hx; dsimp only at hst
                            simp only [pure_bind]
                            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                            rw [mem_supportAnsAt_pure]; exact hst
                      · have hNotBad : ¬ Bad kq := hNB kq rfl
                        have hSimKi : simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inr kq)) =
                            query (spec := unifSpec + keyIndSpec S) (.inr kq) := rfl
                        simp only [bind_assoc, simulateQ_bind, simulateQ_oracleSpec_query, hSimKi,
                          _root_.MainSecurity.restrictAnsAt, bind_map_left]
                        constructor
                        · rw [isQueryBoundP_query_bind_iff']
                          refine ⟨Or.inl hNotBad, fun a => ?_⟩
                          simp only [badSumPred, hNotBad, ↓reduceIte]
                          split_ifs <;> simp only [pure_bind, simulateQ_pure] <;>
                            (try split_ifs) <;> simp
                        · intro st hst
                          simp only [mem_support_bind_iff, mem_support_oracleSpec_query,
                            true_and] at hst
                          rcases hst with ⟨⟨a, haShort⟩, x, hx, hst⟩
                          rw [mem_supportAnsAt_query_inr_bind]
                          refine ⟨a, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
                            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansKChal kq a).mpr
                              (haShort.trans (Nat.add_le_add_left (hLeChal kq) _)), ?_⟩
                          split_ifs at hx ⊢
                          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
                            subst hx; dsimp only at hst
                            simp only [pure_bind]
                            split_ifs at hst ⊢ <;>
                              (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst;
                               rw [mem_supportAnsAt_pure]; exact hst)
                          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
                            subst hx; dsimp only at hst
                            simp only [pure_bind]
                            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                            rw [mem_supportAnsAt_pure]; exact hst
                    · refine ⟨by simp, fun st hst => ?_⟩
                      simp [mem_supportAnsAt_pure] at hst ⊢; exact hst
                | rand dst hi =>
                    have hSimU : simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inl (c.data.regs hi)) =
                        query (spec := unifSpec + keyIndSpec S) (.inl (c.data.regs hi)) := rfl
                    simp only [ramStep, hp, bind_assoc, pure_bind, simulateQ_bind,
                      simulateQ_oracleSpec_query, hSimU, _root_.MainSecurity.restrictAnsAt]
                    constructor
                    · rw [isQueryBoundP_query_bind_iff']
                      refine ⟨Or.inl id, fun v => ?_⟩
                      simp only [badSumPred, ↓reduceIte]
                      split_ifs <;> simp only [simulateQ_pure] <;>
                        (try split_ifs) <;> simp
                    · intro st hst
                      simp only [mem_support_bind_iff, mem_support_oracleSpec_query,
                        true_and] at hst
                      rcases hst with ⟨v, hv⟩
                      rw [mem_supportAnsAt_query_inl_bind]
                      refine ⟨v, ?_⟩
                      split_ifs at hv ⊢ <;>
                        simp only [simulateQ_pure] at hv ⊢ <;>
                        (try split_ifs at hv ⊢) <;>
                        (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv;
                         rw [mem_supportAnsAt_pure]; exact hv)
                | «macro» _ _ _ _ _ =>
                    refine ⟨by simp [ramStep, hp, RAMMacros.none], fun st hst => ?_⟩
                    simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure] at hst ⊢; exact hst
                | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
                | branch _ _ | halt _ _ =>
                    constructor
                    · simp only [ramStep, hp]
                      (try split_ifs) <;> simp only [pure_bind, simulateQ_pure] <;>
                        (try split_ifs) <;> simp
                    · intro st hst
                      simp only [ramStep, hp] at hst ⊢
                      (try split_ifs at hst ⊢) <;> simp only [pure_bind, simulateQ_pure] at hst ⊢ <;>
                        (try split_ifs at hst ⊢) <;>
                        (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst;
                         rw [mem_supportAnsAt_pure]; exact hst)
              · refine ⟨by simp, fun st hst => ?_⟩
                simp [mem_supportAnsAt_pure] at hst ⊢; exact hst
        refine isQueryBoundP_zero_bind_support hStep.1 fun st hst => ?_
        have hMem := hStep.2 st hst
        cases st with
        | fault => simp
        | halt _ _ => simp
        | next c' => exact ih (hNext (.next c') hMem)
  unfold evalRAMPhase _root_.MainSecurity.ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => simp
  | some c₀ =>
      dsimp only
      simp only [simulateQ_bind]
      exact isQueryBoundP_zero_bind_support (hAux T (hCan c₀ hL)) fun x _ => by
        cases x <;> simp

/-! ### `MPrim` Count & Word Accounting across `shiftLift8`, `PureExec`, and `true :: _` Handlers -/

private theorem supportAnsAt_ramStepWithin_mono_T_of_noFault {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c : RAMCfg r}
    (hT : T₁ ≤ T₂)
    (hNoFault₁ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₁ p c))
    {st : RAMStep r}
    (hst : st ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₂ p c)) :
    st ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₁ p c) := by
  unfold ramStepWithin at hNoFault₁ hst ⊢
  cases hp : p[c.pc]? with
  | none =>
      rw [hp] at hNoFault₁
      exact absurd (by simp [mem_supportAnsAt_pure]) hNoFault₁
  | some ins =>
      rw [hp] at hNoFault₁ hst
      dsimp only at hNoFault₁ hst ⊢
      have hPreT₁ : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T₁ := by
        by_contra hOver
        exact hNoFault₁ (by simp [hOver, mem_supportAnsAt_pure])
      have hPreT₂ : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T₂ :=
        le_trans hPreT₁ hT
      simp only [hPreT₁, ↓reduceIte] at hNoFault₁ ⊢
      simp only [hPreT₂, ↓reduceIte] at hst
      simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hNoFault₁ hst ⊢
      rcases hst with ⟨s, hsMem, hst⟩
      refine ⟨s, hsMem, ?_⟩
      cases s with
      | fault =>
          exact absurd ⟨.fault, hsMem, by simp⟩ hNoFault₁
      | next c' =>
          have hc' : c'.time ≤ T₁ := by
            by_contra hOver
            exact hNoFault₁ ⟨.next c', hsMem, by simp [hOver]⟩
          have hc'2 : c'.time ≤ T₂ := le_trans hc' hT
          simp only [hc'2, ↓reduceIte] at hst
          simp only [hc', ↓reduceIte]; exact hst
      | halt out c' =>
          have hc' : c'.time ≤ T₁ := by
            by_contra hOver
            exact hNoFault₁ ⟨.halt out c', hsMem, by simp [hOver]⟩
          have hc'2 : c'.time ≤ T₂ := le_trans hc' hT
          simp only [hc'2, ↓reduceIte] at hst
          simp only [hc', ↓reduceIte]; exact hst

theorem ramMPrimCountAt_mono_T {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    (hT : T₁ ≤ T₂) {Q S : ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T₁ Q S ansW memOK post fuel c →
      ramMPrimCountAt W w p T₁ ansW fuel c_rem c →
      ramMPrimCountAt W w p T₂ ansW fuel c_rem c
  | 0, _, _, _, _ => trivial
  | fuel + 1, c_rem, c, ⟨_, _, _, _, _, hNext⟩, hMC => by
      intro st hst
      have hst₁ := supportAnsAt_ramStepWithin_mono_T_of_noFault hT (fun hf => hNext .fault hf) hst
      have hM := hMC st hst₁
      cases st with
      | fault | halt _ _ => trivial
      | next c' =>
          dsimp only at hM ⊢
          cases hp : p[c.pc]? with
          | none =>
              rw [hp] at hM
              exact ramMPrimCountAt_mono_T hT (hNext (.next c') hst₁) hM
          | some ins =>
              rw [hp] at hM
              cases ins with
              | query ptr len out outLen =>
                  dsimp only at hM ⊢
                  split_ifs at hM ⊢ with hhd
                  · exact ⟨hM.1, ramMPrimCountAt_mono_T hT (hNext (.next c') hst₁) hM.2⟩
                  · exact ramMPrimCountAt_mono_T hT (hNext (.next c') hst₁) hM
              | _ => exact ramMPrimCountAt_mono_T hT (hNext (.next c') hst₁) hM

theorem ramMPrimWordsAt_mono_T {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    (hT : T₁ ≤ T₂) {Q S : ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel W_rem : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T₁ Q S ansW memOK post fuel c →
      ramMPrimWordsAt W w p T₁ ansW fuel W_rem c →
      ramMPrimWordsAt W w p T₂ ansW fuel W_rem c
  | 0, _, _, _, _ => trivial
  | fuel + 1, W_rem, c, ⟨_, _, _, _, _, hNext⟩, hMW => by
      intro st hst
      have hst₁ := supportAnsAt_ramStepWithin_mono_T_of_noFault hT (fun hf => hNext .fault hf) hst
      have hW := hMW st hst₁
      cases st with
      | fault | halt _ _ => trivial
      | next c' =>
          dsimp only at hW ⊢
          cases hp : p[c.pc]? with
          | none =>
              rw [hp] at hW
              exact ramMPrimWordsAt_mono_T hT (hNext (.next c') hst₁) hW
          | some ins =>
              rw [hp] at hW
              cases ins with
              | query ptr len out outLen =>
                  dsimp only at hW ⊢
                  split_ifs at hW ⊢ with hhd
                  · exact ⟨hW.1, ramMPrimWordsAt_mono_T hT (hNext (.next c') hst₁) hW.2⟩
                  · exact ramMPrimWordsAt_mono_T hT (hNext (.next c') hst₁) hW
              | _ => exact ramMPrimWordsAt_mono_T hT (hNext (.next c') hst₁) hW

/-- Any program whose canonical queries NEVER start with `false` (`∀ rawLen bs, qBufOK rawLen bs →
bs.head? ≠ some false`) satisfies `ramMPrimCountAt ... 0` and `ramMPrimWordsAt ... 0`. -/
theorem ramMPrim_zero_of_noFalseHead {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    (hNoFalse : ∀ rawLen bs, qBufOK rawLen bs → bs.head? ≠ some false) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      _root_.MainSecurity.ramCanonQueriesWhere W w qBufOK p T ansW fuel c →
      ramMPrimCountAt W w p T ansW fuel 0 c ∧
      ramMPrimWordsAt W w p T ansW fuel 0 c
  | 0, _, _ => ⟨trivial, trivial⟩
  | fuel + 1, c, ⟨hCur, hNext⟩ => by
      refine ⟨fun st hst => ?_, fun st hst => ?_⟩
      · cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            dsimp only
            cases hp : p[c.pc]? with
            | none => exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).1
            | some ins =>
                cases ins with
                | query ptr len out outLen =>
                    rw [hp] at hCur
                    by_cases hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T
                    · have hne := hNoFalse _ _ (hCur hPreT)
                      simp only [hne, ↓reduceIte]
                      exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).1
                    · have hPreT' : ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
                      exfalso
                      simp [ramStepWithin, hp, ramInstrPreCost, hPreT', mem_supportAnsAt_pure] at hst
                | _ => exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).1
      · cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            dsimp only
            cases hp : p[c.pc]? with
            | none => exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).2
            | some ins =>
                cases ins with
                | query ptr len out outLen =>
                    rw [hp] at hCur
                    by_cases hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T
                    · have hne := hNoFalse _ _ (hCur hPreT)
                      simp only [hne, ↓reduceIte]
                      exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).2
                    · have hPreT' : ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
                      exfalso
                      simp [ramStepWithin, hp, ramInstrPreCost, hPreT', mem_supportAnsAt_pure] at hst
                | _ => exact (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') hst)).2

/-- Prepending a pure (`PureExec`) prologue preserves `ramMPrimCountAt` and `ramMPrimWordsAt`. -/
theorem ramMPrim_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {steps : ℕ} {c₀ c₁ : RAMCfg r}
    (hPE : PureExec w T S memOK p steps c₀ c₁) :
    ∀ {fuel c_rem W_rem : ℕ},
      (ramMPrimCountAt W w p T ansW fuel c_rem c₁ →
        ramMPrimCountAt W w p T ansW (steps + fuel) c_rem c₀) ∧
      (ramMPrimWordsAt W w p T ansW fuel W_rem c₁ →
        ramMPrimWordsAt W w p T ansW (steps + fuel) W_rem c₀) := by
  induction hPE with
  | refl c =>
      intro fuel c_rem W_rem
      rw [Nat.zero_add]
      exact ⟨id, id⟩
  | @step n c c' c'' hNotQ _ _ _ _ hDet _ ih =>
      intro fuel c_rem W_rem
      rw [Nat.succ_add]
      refine ⟨fun hMC st hst => ?_, fun hMW st hst => ?_⟩
      · have hEq : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') :=
          hDet (W := W)
        rw [hEq, mem_supportAnsAt_pure] at hst; subst hst
        dsimp only
        cases hp' : p[c.pc]? with
        | none => exact (ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).1 hMC
        | some ins =>
            cases ins with
            | query ptr len out outLen => exact absurd hp' (hNotQ ptr len out outLen)
            | _ => exact (ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).1 hMC
      · have hEq : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') :=
          hDet (W := W)
        rw [hEq, mem_supportAnsAt_pure] at hst; subst hst
        dsimp only
        cases hp' : p[c.pc]? with
        | none => exact (ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).2 hMW
        | some ins =>
            cases ins with
            | query ptr len out outLen => exact absurd hp' (hNotQ ptr len out outLen)
            | _ => exact (ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).2 hMW

private theorem ramStepWithin_shiftLift8_next_loc {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hRel : CfgLiftRel off Δt c c₀)
    (hNoFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀))
    {c' : RAMCfg (r + 8)}
    (hst : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    ∃ c₀', RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) ∧ CfgLiftRel off Δt c' c₀' := by
  obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
  have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
    rw [← hdata]; rfl
  unfold ramStepWithin at hNoFault₀ hst ⊢
  rw [hpc'] at hst
  cases hIns : p₀[c₀.pc]? with
  | none =>
      rw [hIns] at hNoFault₀
      exact absurd (by simp [mem_supportAnsAt_pure]) hNoFault₀
  | some ins =>
      rw [hIns] at hNoFault₀ hst
      dsimp only [Option.map_some] at hNoFault₀ hst ⊢
      have hPre₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
        by_contra hOver; exact hNoFault₀ (by simp [hOver, mem_supportAnsAt_pure])
      have hPreEq : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
          ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
        cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
      have hPre : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
        rw [hPreEq]; omega
      simp only [hPre₀, ↓reduceIte] at hNoFault₀ ⊢
      simp only [hPre, ↓reduceIte] at hst
      cases ins with
      | const d v =>
          have hf : Fits w v := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hf, ht₁,
            ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          refine ⟨{ c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }, ?_,
            by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩
          · simp only [ramStep, hIns, hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]
          · dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
      | copy d s =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq s, ht₁,
            ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          refine ⟨{ c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.regs s), time := c₀.time + 1 }, ?_,
            by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩
          · simp only [ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]
          · dsimp only; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
      | bin f d i j =>
          have hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j)) := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq i, hRegEq j,
            hf, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          let c₀' : RAMCfg r :=
            { c₀ with
              pc := c₀.pc + 1
              data := c₀.data.set d (f.eval (c₀.data.regs i) (c₀.data.regs j))
              time := c₀.time + 1 }
          refine ⟨c₀', ?_, by dsimp [c₀']; omega, ?_, by dsimp [c₀']; omega, hq, htch⟩
          · simp only [c₀', ramStep, hIns, hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]
          · dsimp only [c₀']; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
      | load d a =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq a, hMemEq,
            ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          let c₀' : RAMCfg r :=
            { c₀ with
              pc := c₀.pc + 1
              data := c₀.data.set d (c₀.data.mem (c₀.data.regs a))
              time := c₀.time + 1
              touched := insert (c₀.data.regs a) c₀.touched }
          refine ⟨c₀', ?_, by dsimp [c₀']; omega, ?_, by dsimp [c₀']; omega, hq,
            by dsimp [c₀']; rw [htch]⟩
          · simp only [c₀', ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]
          · dsimp only [c₀']; rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
      | store a s =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq a, hRegEq s,
            ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          let c₀' : RAMCfg r :=
            { c₀ with
              pc := c₀.pc + 1
              data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩
              time := c₀.time + 1
              touched := insert (c₀.data.regs a) c₀.touched }
          refine ⟨c₀', ?_, by dsimp [c₀']; omega, ?_, by dsimp [c₀']; omega, hq,
            by dsimp [c₀']; rw [htch]⟩
          · simp only [c₀', ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]
          · dsimp only [c₀']
            cases hd : c.data with
            | mk regs mem =>
                rw [hd] at hdata; simp only [proj8Data] at hdata ⊢; rw [← hdata]
      | jump t =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          exact ⟨{ c₀ with pc := t, time := c₀.time + 1 },
            by simp only [ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure],
            rfl, hdata, by dsimp; omega, hq, htch⟩
      | branch cnd t =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          cases cnd with
          | eq i j =>
              simp only [shiftLiftInstr8, liftCond8, ramStep, hpc', hIns, Option.map_some,
                hRegEq i, hRegEq j, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure,
                RAMStep.next.injEq] at hst
              subst hst
              let c₀' : RAMCfg r :=
                { c₀ with
                  pc := if decide (c₀.data.regs i = c₀.data.regs j) then t else c₀.pc + 1
                  time := c₀.time + 1 }
              refine ⟨c₀', by simp only [c₀', ramStep, hIns, ht₀, ↓reduceIte, pure_bind,
                mem_supportAnsAt_pure], ?_, hdata, by dsimp [c₀']; omega, hq, htch⟩
              dsimp only [c₀']; split_ifs <;> omega
          | lt i j =>
              simp only [shiftLiftInstr8, liftCond8, ramStep, hpc', hIns, Option.map_some,
                hRegEq i, hRegEq j, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure,
                RAMStep.next.injEq] at hst
              subst hst
              let c₀' : RAMCfg r :=
                { c₀ with
                  pc := if decide (c₀.data.regs i < c₀.data.regs j) then t else c₀.pc + 1
                  time := c₀.time + 1 }
              refine ⟨c₀', by simp only [c₀', ramStep, hIns, ht₀, ↓reduceIte, pure_bind,
                mem_supportAnsAt_pure], ?_, hdata, by dsimp [c₀']; omega, hq, htch⟩
              dsimp only [c₀']; split_ifs <;> omega
      | rand d s =>
          have ht₀ : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
          have ht₁ : c.time + 1 ≤ T := by omega
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            bind_assoc, mem_supportAnsAt_query_inl_bind] at hNoFault₀ hst ⊢
          rw [hRegEq s] at hst
          rcases hst with ⟨v, hv⟩
          have hf : Fits w v.val := by
            by_contra hnf
            exact hNoFault₀ ⟨v, by simp [hnf, mem_supportAnsAt_pure]⟩
          simp only [hf, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hv
          subst hv
          refine ⟨{ c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 },
            ⟨v, by simp only [hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]⟩,
            by dsimp; omega, ?_, by dsimp; omega, hq, htch⟩
          have h1 := RamGadgets.proj8Data_set_emb8 c.data d v.val
          rw [hdata] at h1; exact h1
      | query ptr len out outLen =>
          have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            hRegEq ptr, hRegEq len, hRegEq out, hMemEq, hfA, ↓reduceIte] at hNoFault₀ hst ⊢
          cases hDec : BitCodec.decode (α := W.Domain)
              (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
          | none =>
              rw [hDec] at hNoFault₀
              exact absurd (by simp [mem_supportAnsAt_pure]) hNoFault₀
          | some qr =>
              rcases qr with ⟨q, rem⟩
              rw [hDec] at hNoFault₀ hst
              dsimp only at hNoFault₀ hst ⊢
              simp only [bind_assoc, mem_supportAnsAt_query_inr_bind] at hNoFault₀ hst ⊢
              rcases hst with ⟨ans, hSh, hans⟩
              let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
              let ws := packBits w bits
              have hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) := by
                by_contra hnf
                exact hNoFault₀ ⟨ans, hSh, by simp [bits, ws, hnf, mem_supportAnsAt_pure]⟩
              have ht₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                by_contra hOver
                exact hNoFault₀ ⟨ans, hSh, by simp [bits, ws, hfB, hOver, mem_supportAnsAt_pure]⟩
              have ht₁ : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by omega
              simp only [bits, ws] at hfB ht₀ ht₁
              simp only [hfB, and_self, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure,
                RAMStep.next.injEq] at hans
              subst hans
              let c₀' : RAMCfg r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen bits.length,
                    writeWords c₀.data.mem (c₀.data.regs out) ws⟩
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) }
              refine ⟨c₀',
                ⟨ans, hSh, by simp only [c₀', bits, ws, hfB, and_self, ht₀, ↓reduceIte, pure_bind,
                  mem_supportAnsAt_pure]⟩,
                by dsimp only [c₀']; omega, ?_, by dsimp only [c₀', bits, ws]; omega,
                by dsimp only [c₀']; omega, by dsimp only [c₀', bits, ws]; rw [htch]⟩
              dsimp only [c₀', bits, ws]
              cases hd : c.data with
              | mk regs mem =>
                  rw [hd] at hdata hMemEq hRegEq
                  simp only [proj8Data] at hdata ⊢
                  congr 1
                  funext j
                  simp only [Function.update, emb8_injective.eq_iff]
                  split_ifs with h
                  · subst h; simp
                  · exact hRegEq j
      | «macro» _ _ _ _ _ =>
          exfalso; apply hNoFault₀
          simp only [ramStep, hIns, RAMMacros.none]
          split_ifs <;> simp [mem_supportAnsAt_pure]
      | halt ptr len =>
          exfalso
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some] at hst
          split_ifs at hst <;> (try simp only [pure_bind] at hst; try split_ifs at hst) <;>
            simp [mem_supportAnsAt_pure] at hst

/-- Transfers `ramMPrimCountAt` and `ramMPrimWordsAt` across `shiftLift8` under `CfgLiftRel`
(assuming `p₀` halts so no faults occur). -/
theorem ramMPrim_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel₁ fuel₂ c_rem W_rem : ℕ} {c : RAMCfg (r + 8)} {c₁ : RAMCfg r},
      fuel₁ ≤ fuel₂ →
      CfgLiftRel off steps c c₁ →
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel₁ c₁ →
      (ramMPrimCountAt W w p₀ T₀ ansW fuel₁ c_rem c₁ →
        ramMPrimCountAt W w p T ansW fuel₂ c_rem c) ∧
      (ramMPrimWordsAt W w p₀ T₀ ansW fuel₁ W_rem c₁ →
        ramMPrimWordsAt W w p T ansW fuel₂ W_rem c) := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel₁ ih =>
      intro fuel₂ c_rem W_rem c c₁ hle hRel hH
      obtain ⟨_, _, _, _, _, hNext⟩ := hH
      cases fuel₂ with
      | zero => omega
      | succ fuel₂ =>
          have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
          have ⟨hpc0, hdata0, htime0, _, _⟩ := hRel
          have hpc : p[c.pc]? = (p₀[c₁.pc]?).map (shiftLiftInstr8 off) := by
            rw [hpc0]; exact hSlice c₁.pc
          have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₁.data.regs j := fun j => by
            rw [← hdata0]; rfl
          have hMemEq : c.data.mem = c₁.data.mem := by rw [← hdata0]; rfl
          refine ⟨fun hMC st hst => ?_, fun hMW st hst => ?_⟩
          · cases st with
            | fault | halt _ _ => trivial
            | next c' =>
                obtain ⟨c₁', hst₁, hRel'⟩ := ramStepWithin_shiftLift8_next_loc hSlice hT hRel
                  (fun hf => hNext .fault hf) hst
                have hM₁ := hMC (.next c₁') hst₁
                dsimp only at hM₁ ⊢
                rw [hpc]
                cases hp₀ : p₀[c₁.pc]? with
                | none =>
                    rw [hp₀] at hM₁
                    exact (ih (W_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).1 hM₁
                | some ins =>
                    rw [hp₀] at hM₁
                    cases ins with
                    | query ptr len out outLen =>
                        dsimp only [Option.map, shiftLiftInstr8] at hM₁ ⊢
                        have hUnp : unpackWords w c.data.mem (c.data.regs (emb8 ptr))
                            (c.data.regs (emb8 len)) =
                            unpackWords w c₁.data.mem (c₁.data.regs ptr) (c₁.data.regs len) := by
                          rw [hMemEq, hRegEq ptr, hRegEq len]
                        rw [hUnp]
                        split_ifs at hM₁ ⊢ with hhd
                        · exact ⟨hM₁.1, (ih (W_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).1 hM₁.2⟩
                        · exact (ih (W_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).1 hM₁
                    | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
                    | branch _ _ | rand _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                        dsimp only [Option.map, shiftLiftInstr8] at hM₁ ⊢
                        exact (ih (W_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).1 hM₁
          · cases st with
            | fault | halt _ _ => trivial
            | next c' =>
                obtain ⟨c₁', hst₁, hRel'⟩ := ramStepWithin_shiftLift8_next_loc hSlice hT hRel
                  (fun hf => hNext .fault hf) hst
                have hW₁ := hMW (.next c₁') hst₁
                dsimp only at hW₁ ⊢
                rw [hpc]
                cases hp₀ : p₀[c₁.pc]? with
                | none =>
                    rw [hp₀] at hW₁
                    exact (ih (c_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).2 hW₁
                | some ins =>
                    rw [hp₀] at hW₁
                    cases ins with
                    | query ptr len out outLen =>
                        dsimp only [Option.map, shiftLiftInstr8] at hW₁ ⊢
                        have hUnp : unpackWords w c.data.mem (c.data.regs (emb8 ptr))
                            (c.data.regs (emb8 len)) =
                            unpackWords w c₁.data.mem (c₁.data.regs ptr) (c₁.data.regs len) := by
                          rw [hMemEq, hRegEq ptr, hRegEq len]
                        have hdt : c'.time - c.time - 1 = c₁'.time - c₁.time - 1 := by
                          have h2 := hRel'.2.2.1; omega
                        rw [hUnp, hdt]
                        split_ifs at hW₁ ⊢ with hhd
                        · exact ⟨hW₁.1, (ih (c_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).2 hW₁.2⟩
                        · exact (ih (c_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).2 hW₁
                    | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
                    | branch _ _ | rand _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                        dsimp only [Option.map, shiftLiftInstr8] at hW₁ ⊢
                        exact (ih (c_rem := 0) hle' hRel' (hNext (.next c₁') hst₁)).2 hW₁

end HndlKindChainAndTransfer

/-! ## §3. HNDL Wrapped-`kindRed` Semantic Bridge (`hndlWrapKindRed`) -/

section HndlWrapKindRed

/-- HNDL wrapper on a single-stage `CostedReduction` query handler: intercepts
`.inl (.inl .revealDhSecrets)` and forwards it directly to `keyIndSpec S` with unchanged state;
all other queries delegate to `R.impl`. -/
@[expose] def hndlWrapKindImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT R.σ.denote (OracleComp (unifSpec + keyIndSpec S))) := fun q =>
  match q with
  | .inr (.inl (.inl .revealDhSecrets)) =>
      StateT.mk fun s => do
        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
          OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
        pure (kr, s)
  | q => R.impl q

/-- Evaluates `R` wrapped with `hndlWrapKindImpl` on adversary `B_A`. -/
@[expose] def hndlWrapKindRed {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool := do
  let (_, s) ← R.init.eval (.cons () .nil)
  let (b, s') ← (simulateQ (hndlWrapKindImpl R) B_A).run s
  R.finish.eval (.cons s' (.cons b .nil))

/-- `CoinSwap` transfer of `hndlWrapKindRed` across `reSampR`. -/
theorem coinSwap_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (f : SampFn I) (hfwd : (fun n => I.fwdU n) = inlCoins (W := keyIndSpec S))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    CoinSwap (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  unfold hndlWrapKindRed
  refine (coinSwap_eval_reSampC f hfwd hf R.init _).bind fun ⟨_, s⟩ => ?_
  refine (CoinSwap.simulateQ_run (fun q s₀ => ?_) B_A s).bind fun ⟨b, s'⟩ => ?_
  · rcases q with u | ((kq | ctl) | sm)
    · exact .refl _
    · cases kq with
      | revealDhSecrets => exact .refl _
      | _ => exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
    · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
    · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
  · exact coinSwap_eval_reSampC f hfwd hf R.finish _

/-- `DEqS` transfer of `hndlWrapKindRed` across `reSampR`. -/
theorem deqS_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    DEqS I.fwdU (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  unfold hndlWrapKindRed
  refine (eval_reSampC f hf R.init _).bind fun ⟨_, s⟩ => ?_
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (s₀ : R.σ.denote),
      DEqS I.fwdU ((simulateQ (hndlWrapKindImpl (reSampR f R)) oa).run s₀)
        ((simulateQ (hndlWrapKindImpl R) oa).run s₀) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _; exact DEqS.refl _
    | query_bind q mx ih =>
        intro s₀
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        have hStep : DEqS I.fwdU ((hndlWrapKindImpl (reSampR f R) q).run s₀)
            ((hndlWrapKindImpl R q).run s₀) := by
          rcases q with u | ((kq | ctl) | sm)
          · exact DEqS.refl _
          · cases kq with
            | revealDhSecrets => exact DEqS.refl _
            | _ => exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
          · exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
          · exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
        exact hStep.bind fun p => ih p.1 p.2
  exact (hSim B_A s).bind fun ⟨b, s'⟩ => eval_reSampC f hf R.finish _

/-- `deqOnAnsAt` transfer of `hndlWrapKindRed` across `reSampR` for ANY `ansBudget`. -/
theorem deqOnAnsAt_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (ansB : KeyIndQuery S → ℕ) :
    deqOnAnsAt (spec := keyIndSpec S) ansB
      (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  have hDeqS := deqS_hndlWrapKindRed_reSampR f hf R B_A
  intro σ impl hCoin s
  let impl' : QueryImpl (unifSpec + keyIndSpec S) (StateT σ ProbComp) :=
    fun q => match q with
      | .inl u => impl (.inl u)
      | .inr kq =>
          StateT.mk fun s0 =>
            (simulateQ impl (restrictAnsAt (spec := keyIndSpec S) ansB (.inr kq))).run s0
  have hEqSim : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      (simulateQ impl (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansB) oa)).run s =
        (simulateQ impl' oa).run s := by
    intro oa
    have hAux : ∀ {α : Type} (c : OracleComp (unifSpec + keyIndSpec S) α) (st : σ),
        (simulateQ impl (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansB) c)).run st =
          (simulateQ impl' c).run st := by
      intro α c
      induction c using OracleComp.inductionOn with
      | pure x => intro _; simp
      | query_bind q mx ih =>
          intro st
          rcases q with u | kq
          · simp only [simulateQ_bind, simulateQ_spec_query, _root_.MainSecurity.restrictAnsAt,
              simulateQ_oracleSpec_query, StateT.run_bind, impl']
            exact bind_congr fun p => ih p.1 p.2
          · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, impl']
            exact bind_congr fun p => ih p.1 p.2
    exact hAux oa s
  rw [hEqSim, hEqSim]
  refine hDeqS σ impl' (fun n st => ?_) s
  have h1 := hCoin n st
  simpa [e2eKeyIndTargetIface, Computational.Proofs.WordRAM.Session.MapsCongr.advCoin,
    simulateQ_oracleSpec_query, impl'] using h1

/-- `QueryBounded` invariance for `hndlWrapKindRed` across `reSampR`. -/
theorem hndlWrapKindRed_reSampR_queryBounded_iff {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (b : QueryBudget) :
    QueryBounded (⟨hndlWrapKindRed (reSampR f R) B_A⟩ : KeyIndAdversary S) b ↔
      QueryBounded (⟨hndlWrapKindRed R B_A⟩ : KeyIndAdversary S) b := by
  have hCS := coinSwap_hndlWrapKindRed_reSampR f rfl hf R B_A
  refine and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndRoQuery]) b.q_ro)
    (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndSendQuery]) S.N_send_tot)
      (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndRecvQuery]) S.N_recv_tot)
        (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [isGameQuery]) b.q_total)
          (hCS.isQueryBoundP_iff (fun _ => by simp [isKeyIndOnlineQuery]) b.q_on))))

private theorem allQueriesFit_iff_isQueryBoundP_loc {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllQueriesFit n oa ↔
      oa.IsQueryBoundP (badSumPred (fun q : G.Domain => ¬ (BitCodec.encode q).length ≤ n)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllQueriesFit]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff]
      rcases q with u | g
      · have hL : AllQueriesFit n (liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) >>= mx) ↔
            ∀ v, AllQueriesFit n (mx v) := by
          unfold AllQueriesFit; simp [OracleComp.construct_query_bind]
        rw [hL]
        simp only [badSumPred, not_false_eq_true, true_or, ↓reduceIte, true_and, ih]
      · have hL : AllQueriesFit n (liftM (OracleSpec.query (spec := unifSpec + G) (.inr g)) >>= mx) ↔
            (BitCodec.encode g).length ≤ n ∧ ∀ v, AllQueriesFit n (mx v) := by
          unfold AllQueriesFit; simp [OracleComp.construct_query_bind]
        rw [hL]
        simp only [badSumPred, not_not, Nat.lt_irrefl, or_false]
        constructor
        · rintro ⟨hle, hmx⟩
          refine ⟨hle, fun v => ?_⟩
          have hnf : ¬ ¬ (BitCodec.encode g).length ≤ n := not_not.mpr hle
          simp only [hnf, ↓reduceIte]
          exact (ih v).mp (hmx v)
        · rintro ⟨hle, hmx⟩
          refine ⟨hle, fun v => ?_⟩
          have hnf : ¬ ¬ (BitCodec.encode g).length ≤ n := not_not.mpr hle
          exact (ih v).mpr (by simpa [hnf] using hmx v)

/-- `AllQueriesFit` invariance for `hndlWrapKindRed` across `reSampR`. -/
theorem hndlWrapKindRed_reSampR_allQueriesFit_iff {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (n : ℕ) :
    AllQueriesFit n (hndlWrapKindRed (reSampR f R) B_A) ↔
      AllQueriesFit n (hndlWrapKindRed R B_A) := by
  have hCS := coinSwap_hndlWrapKindRed_reSampR f rfl hf R B_A
  rw [allQueriesFit_iff_isQueryBoundP_loc, allQueriesFit_iff_isQueryBoundP_loc]
  exact hCS.isQueryBoundP_iff (fun _ => id) 0

/-! ### Exact Equivalence of `hndlWrapKindRed (redsHalted ...).kindRed` to `bhHndlKindRedWithSessionTracked` -/

private def bhHndlKindHandleWithHaltedClamped {S : Setup} {ℓ : ℕ} {SessH : Type}
    (nSpk nOpk : ℕ) (initTrack : SampledSessionKey → SessH)
    (stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ →
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH)))
    (P : Primitives) (C : Crypto) (K : MlKem)
    (σH : BHE2EDrvState S ℓ × List SessH) (q : BHTargetQuery S ℓ (BitVec 512)) :
    OracleComp (unifSpec + keyIndSpec S) (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List SessH)) :=
  match q with
  | .inl (.inl .revealDhSecrets) => do
      let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
      return (.inl (.inl kr), σH)
  | .inl (.inl kq) =>
      if bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
          !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq then do
        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
          OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
        return (.inl (.inl kr),
          (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped nSpk nOpk
            σH.1 kq kr, σH.2))
      else
        pure (.inl (.inl .noneResp), σH)
  | .inl (.inr sid) =>
      match (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with
      | none => pure (.inl (.inr none), σH)
      | some (u, j) => do
          let ts ← (liftM ((unifSpec + keyIndSpec S).query (.inr (.testSession sid))) :
            OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
          match ts with
          | .drKeyResp dk =>
              let sk ← (liftM ((unifSpec + keyIndSpec S).query (.inr (.revealSpkSk u j))) :
                OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
              let bv ← bhLiftP (G := keyIndSpec S) ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              let fin := Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked
                initTrack C K (some σH.1.b) σH sid (.drKeyResp dk) sk bv
              return (.inl (.inr fin.1), fin.2)
          | _ => pure (.inl (.inr none), σH)
  | .inr (i, sq) => do
      let res ← bhLiftP (G := keyIndSpec S) (stepLocalSmH σH i sq)
      return (.inr res.1, res.2)

private def bhHndlKindRedWithHaltedClamped {S : Setup} {ℓ : ℕ} {SessH : Type}
    (nSpk nOpk : ℕ) (initTrack : SampledSessionKey → SessH)
    (stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ →
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH)))
    (P : Primitives) (C : Crypto) (K : MlKem) :
    BhShallowRed (bhTargetGameSpec S ℓ (BitVec 512)) (unifSpec + keyIndSpec S)
      Unit Bool Unit Bool (BHE2EDrvState S ℓ × List SessH) where
  init _ := do
    let drvH ← bhLiftP (G := keyIndSpec S)
      (do let b ← ($ᵗ Bool : ProbComp Bool)
          return (({ b := b } : BHE2EDrvState S ℓ), ([] : List SessH)))
    return ((), drvH)
  impl := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
    (bhHndlKindHandleWithHaltedClamped nSpk nOpk initTrack stepLocalSmH P C K)
  finish drvH aOut := pure (aOut == drvH.1.b || bhE2EDrvWon drvH.1 drvH.1.b)

private structure HndlClampedKindInv {S : Setup} {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (qKiDone qSendDone qStartDone : ℕ) (qSessDone : ℕ → ℕ)
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) : Prop where
  base : HaltedKindSimInvInst
    (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.KemBridgeTrackInvLocal C.F K)
    C K b qStart qs qKiDone qSendDone qStartDone qSessDone σH
  bundles_clamped : σH.1.bundles.length ≤ min b.q_total S.N_spk_tot
  opks_clamped : σH.1.opks.length ≤ min b.q_total S.N_opk_tot

private theorem HndlClampedKindInv.drvMirrorBounded {S : Setup} {ℓ : ℕ}
    {C : Crypto} {K : MlKem} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ}
    {σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)}
    (h : HndlClampedKindInv C K b qStart qs qKiDone qSendDone qStartDone qSessDone σH) :
    Computational.Proofs.E2E.Dsl.M3Interfaces.DrvMirrorBounded b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot)
      (min b.q_total S.N_send_tot) b.q_total (min qStart (min b.q_total S.N_send_tot)) σH.1 :=
  ⟨h.base.mirror.prins_le.trans h.base.ki_le, h.bundles_clamped, h.opks_clamped,
   h.base.sends_length_le, h.base.mirror.corrPrins_le.trans h.base.ki_le,
   h.base.insts_length_le, h.base.instMeta_length_le, h.base.mirror.revSpks_le.trans h.base.ki_le,
   h.base.mirror.consumedOpks_le.trans h.base.ki_le⟩

private def isOnlineKiQ_loc {S : Setup} {ℓ : ℕ} :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop
  | .inr (.inl (.inl (.roQuery _))) => False
  | .inr (.inl (.inl _)) => True
  | _ => False

private instance {S : Setup} {ℓ : ℕ} : DecidablePred (@isOnlineKiQ_loc S ℓ) := fun q => by
  rcases q with _ | ((kq | _) | _)
  · exact isFalse id
  · cases kq <;> simp only [isOnlineKiQ_loc] <;> infer_instance
  · exact isFalse id
  · exact isFalse id

private theorem isQueryBoundP_mono_nat_loc {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (h : IsQueryBoundP X p n) (hnm : n ≤ m) : IsQueryBoundP X p m := by
  induction X using OracleComp.inductionOn generalizing n m with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp_right fun hp => by omega, fun u => ?_⟩
      by_cases hp : p t
      · simp only [hp, ↓reduceIte] at h ⊢
        exact ih u (by simpa [hp] using h.2 u) (by omega)
      · simp only [hp, ↓reduceIte] at h ⊢
        exact ih u (by simpa [hp] using h.2 u) hnm

private theorem isQueryBoundP_mono_pred_loc {ι : Type} {T : OracleSpec ι}
    {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hImp : ∀ t, p₂ t → p₁ t) {α : Type} {X : OracleComp T α} {n : ℕ}
    (h : IsQueryBoundP X p₁ n) : IsQueryBoundP X p₂ n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp (fun hnp hp2 => hnp (hImp t hp2)) id, fun u => ?_⟩
      by_cases hp2 : p₂ t
      · have hp1 := hImp t hp2
        simp only [hp2, ↓reduceIte]
        exact ih u (by simpa [hp1] using h.2 u)
      · simp only [hp2, ↓reduceIte]
        by_cases hp1 : p₁ t
        · exact isQueryBoundP_mono_nat_loc (ih u (by simpa [hp1] using h.2 u)) (Nat.sub_le n 1)
        · exact ih u (by simpa [hp1] using h.2 u)

private theorem isQueryBoundP_isOnlineKiQ_loc {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    B_A.IsQueryBoundP isOnlineKiQ_loc (onlineClampedBudget b).q_total := by
  rcases hB with ⟨_, _, _, hTot, hOn, _, _, _, _⟩
  have h1 : B_A.IsQueryBoundP isOnlineKiQ_loc b.q_on := by
    refine isQueryBoundP_mono_pred_loc (fun q hq => ?_) hOn
    rcases q with _ | ((kq | _) | _)
    · cases hq
    · cases kq <;> simp [isOnlineKiQ_loc, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
    · cases hq
    · cases hq
  have h2 : B_A.IsQueryBoundP isOnlineKiQ_loc b.q_total := by
    refine isQueryBoundP_mono_pred_loc (fun q hq => ?_) hTot
    rcases q with _ | ((kq | _) | _)
    · cases hq
    · cases kq <;> simp [isOnlineKiQ_loc, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
    · cases hq
    · cases hq
  exact isQueryBoundP_min B_A isOnlineKiQ_loc h1 h2

private theorem atomicKeyIndLiftP_map_loc {S : Setup} {ℓ : ℕ} {Pt α β : Type}
    (f : α → β) (p : ProbComp α) :
    (e2eKeyIndTargetIface S ℓ Pt).liftP (f <$> p) =
      f <$> (e2eKeyIndTargetIface S ℓ Pt).liftP p := by
  simp [Computational.Proofs.E2E.Dsl.KindRedHaltedEval.atomicKeyIndTargetIface_liftP_eq_bhLiftP,
    bhLiftP]

private theorem eval_query_keyInd_loc {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (qE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (kq : KeyIndQuery S) (hq : qE.eval ρ = keyIndQenc kq) :
    (Comp.query (O := atomicE2EOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ Pt)
      E2EKeyIndTag.keyInd qE).eval ρ =
      keyIndRenc <$> (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) := by
  dsimp only [Comp.eval, e2eKeyIndTargetIface]
  rw [hq, Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc]

private theorem finishStartSpkTracked_bundles_opks_eq_loc {S : Setup} {ℓ : ℕ} {SessH : Type}
    (initT : SampledSessionKey → SessH) (C : Crypto) (K : MlKem) (bm : Option Bool)
    (σH : BHE2EDrvState S ℓ × List SessH) (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : KeyIndResponse) (ac : BitVec 256) :
    (Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked initT C K bm σH
        sid kr1 kr2 ac).2.1.bundles = σH.1.bundles ∧
      (Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked initT C K bm σH
        sid kr1 kr2 ac).2.1.opks = σH.1.opks := by
  dsimp only [Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked]
  unfold bhE2EFinishStartSpk
  rcases bhE2EGuard σH.1 sid with _ | ⟨_, _, _, _⟩
  · exact ⟨rfl, rfl⟩
  · cases kr1 <;> cases kr2 <;> dsimp only <;> try exact ⟨rfl, rfl⟩
    split_ifs <;> exact ⟨rfl, rfl⟩

private theorem stepLocalSmSessionTracked_bundles_opks_eq_loc
    {S : Setup} {ℓ : ℕ} {Pt τ : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List τ)}
    (hout : out ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    out.2.1.bundles = σH.1.bundles ∧ out.2.1.opks = σH.1.opks := by
  rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hout
  split_ifs at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
  · rcases hd : σH.1.insts[i]? with _ | d
    · simp only [hd, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
    · rcases him : σH.1.instMeta[i]? with _ | im
      · simp only [hd, him, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
      · simp only [hd, him] at hout
        split_ifs at hout
        · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
        · rcases hgs : d.gs with _ | gs
          · simp only [hgs, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
          · rcases hflt : bhFilterSmQuery d im sq with _ | q'
            · simp only [hgs, hflt, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
            · simp only [hgs, hflt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
              rcases hout with ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩; exact ⟨rfl, rfl⟩

private theorem unpack_qb_loc {ι : Type} {spec : OracleSpec ι} {α : Type}
    {Pred : ι → Prop} [DecidablePred Pred] {q : ι} {mx : spec.Range q → OracleComp spec α} {n : ℕ}
    (h : (liftM (OracleSpec.query (spec := spec) q) >>= mx).IsQueryBoundP Pred n) :
    (Pred q → 0 < n ∧ ∀ v, (mx v).IsQueryBoundP Pred (n - 1)) ∧
    (¬ Pred q → ∀ v, (mx v).IsQueryBoundP Pred n) := by
  rw [isQueryBoundP_query_bind_iff] at h
  refine ⟨fun hp => ⟨h.1.resolve_left (fun hnp => hnp hp), fun v => ?_⟩, fun hnp v => ?_⟩
  · simpa [hp] using h.2 v
  · simpa [hnp] using h.2 v

private theorem comp_eval_bind_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ G} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun v => k.eval (.cons v ρ)) := rfl

private theorem comp_eval_caseOpt_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ G} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (cN : Comp O I Γ b) (cS : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.caseOpt e cN cS).eval ρ =
      match e.eval ρ with | none => cN.eval ρ | some v => cS.eval (.cons v ρ) := rfl

private def nextSessRem_loc (qStart : ℕ) (qSessRem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  fun k => if k < qStart ∧ i = k then qSessRem k - 1 else qSessRem k

set_option maxHeartbeats 1600000 in
/-- Step-1 exact `OracleComp` equivalence parameterized by abstract `smStep` (preventing `whnf`
expansion of the concrete `haltedStepLocalSmGenC` AST). -/
private theorem hndlWrapKindRed_kindRedHalted_eq_clamped {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst S ℓ Pt
      P C K decT encT (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.KemBridgeTrackInvLocal C.F K))
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qInst := Finset.sup (Finset.range qStart) qs
    let b0 := onlineClampedBudget b
    let T := kemFailSessionTracker (ℓ := ℓ) C.F K
    let subs := Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b0
    let R_orig := Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted subs b0 qStart qInst qep
    hndlWrapKindRed R_orig B_A =
      (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
        (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
        P C K).eval (fun _ => B_A) () := by
  intro qInst b0 T subs R_orig
  set nSpk := min b0.q_total S.N_spk_tot
  set nOpk := min b0.q_total S.N_opk_tot
  have hROrig : R_orig = Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted subs b0 qStart qInst qep := rfl
  let drvEnc := Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedEnc subs
  let hRef := bhHndlKindHandleWithHaltedClamped (S := S) (ℓ := ℓ) nSpk nOpk T.init
    (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K
  let R_ref := bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) nSpk nOpk T.init
    (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem : ℕ)
      (qSessDone qSessRem : ℕ → ℕ)
      (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
      oa.IsQueryBoundP isOnlineKiQ_loc qKiRem →
      oa.IsQueryBoundP isSendQ qSendRem →
      oa.IsQueryBoundP isStartQ qStartRem →
      (∀ k < qStart, oa.IsQueryBoundP (isSessQ k) (qSessRem k)) →
      qKiDone + qKiRem ≤ b0.q_total →
      qSendDone + qSendRem ≤ S.N_send_tot →
      qStartDone + qStartRem ≤ min qStart S.N_send_tot →
      (∀ k < qStart, qSessDone k + qSessRem k ≤ qs k) →
      HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone qSessDone σH →
      ((simulateQ (hndlWrapKindImpl R_orig) oa).run (drvEnc σH) =
        Prod.map id drvEnc <$> (simulateQ R_ref.impl oa).run σH) ∧
      ∀ p ∈ support ((simulateQ R_ref.impl oa).run σH),
        ∃ qKi' qSend' qSt' qSess',
          HndlClampedKindInv C K b0 qStart qs qKi' qSend' qSt' qSess' p.2 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure x =>
        intro qKiDone _ qSendDone _ qStartDone _ qSessDone _ σH _ _ _ _ _ _ _ _ hInv
        refine ⟨by simp, fun p hp => ?_⟩
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨qKiDone, qSendDone, qStartDone, qSessDone, hInv⟩
    | query_bind q mx ih =>
        intro qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem qSessDone qSessRem σH
          hOnB hSendB hStartB hSessB hqKi hqSend hqSt hqSess hInv
        have hOn := unpack_qb_loc hOnB
        have hSend := unpack_qb_loc hSendB
        have hStart := unpack_qb_loc hStartB
        have hSess' := fun k hk => unpack_qb_loc (hSessB k hk)
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        rcases q with u | t
        · have hL : (hndlWrapKindImpl R_orig (.inl u)).run (drvEnc σH) =
              (bhFwdU u >>= fun v => pure (v, drvEnc σH)) := by
            change ((e2eKeyIndTargetIface S ℓ Pt).fwdU u >>= fun v => pure (v, drvEnc σH)) = _
            rfl
          have hR : (R_ref.impl (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
          rw [hL, hR]
          simp only [bind_assoc, pure_bind, map_bind]
          have hC : ∀ v, ((simulateQ (hndlWrapKindImpl R_orig) (mx v)).run (drvEnc σH) =
              Prod.map id drvEnc <$> (simulateQ R_ref.impl (mx v)).run σH) ∧
              ∀ p ∈ support ((simulateQ R_ref.impl (mx v)).run σH),
                ∃ qKi' qSend' qSt' qSess',
                  HndlClampedKindInv C K b0 qStart qs qKi' qSend' qSt' qSess' p.2 := fun v =>
            ih v qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem qSessDone qSessRem σH
              (hOn.2 (by simp [isOnlineKiQ_loc]) v)
              (hSend.2 (by simp [isSendQ, bhClassifyTarget]) v)
              (hStart.2 (by simp [isStartQ, bhClassifyTarget]) v)
              (fun k hk => (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget]) v)
              hqKi hqSend hqSt hqSess hInv
          refine ⟨bind_congr fun v => (hC v).1, fun p hp => ?_⟩
          simp only [mem_support_bind_iff] at hp
          rcases hp with ⟨v, -, hpv⟩; exact (hC v).2 p hpv
        · rcases t with (kq | ctl) | ⟨i, sq⟩
          · by_cases hrev : kq = .revealDhSecrets
            · subst hrev
              have hOn1 := hOn.1 (by simp [isOnlineKiQ_loc])
              have hSend0 := hSend.2 (by simp [isSendQ, bhClassifyTarget, bhClassifyTargetOnly])
              have hSt0 := hStart.2 (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly])
              have hSs0 := fun k hk =>
                (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly])
              have hL : (hndlWrapKindImpl R_orig (.inr (.inl (.inl .revealDhSecrets)))).run (drvEnc σH) =
                  ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                    fun kr => pure (kr, drvEnc σH)) := rfl
              have hR : (R_ref.impl (.inr (.inl (.inl .revealDhSecrets)))).run σH =
                  ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                    fun kr => pure (kr, σH)) := by
                change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                    fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ), σH)) >>=
                  fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
                simp [bhTargetRdec]
              rw [hL, hR]
              simp only [bind_assoc, pure_bind, map_bind]
              have hInvNext : HndlClampedKindInv C K b0 qStart qs
                  (qKiDone + 1) qSendDone qStartDone qSessDone σH := by
                have hBase := HaltedKindSimInvInst.kiSkip_preserves hInv.base .revealDhSecrets
                  (by have := hOn1.1; omega) hInv.base.send_le
                exact ⟨by simpa [nextSendDone, isSendKiQuery] using hBase,
                  hInv.bundles_clamped, hInv.opks_clamped⟩
              have hC := fun kr => ih kr (qKiDone + 1) (qKiRem - 1) qSendDone qSendRem
                qStartDone qStartRem qSessDone qSessRem σH
                (hOn1.2 kr) (hSend0 kr) (hSt0 kr) (fun k hk => hSs0 k hk kr)
                (by have := hOn1.1; omega) hqSend hqSt hqSess hInvNext
              refine ⟨bind_congr fun kr => (hC kr).1, fun p hp => ?_⟩
              simp only [mem_support_bind_iff] at hp
              rcases hp with ⟨kr, -, hpv⟩; exact (hC kr).2 p hpv
            · -- Non-`.revealDhSecrets` `KeyIndQuery`: `hndlWrapKindImpl` = `R_orig.impl`!
              have hStepEq :
                  (hndlWrapKindImpl R_orig (.inr (.inl (.inl kq)))).run (drvEnc σH) =
                    (Prod.map id drvEnc <$> (R_ref.impl (.inr (.inl (.inl kq)))).run σH) := by
                have hImplL : (hndlWrapKindImpl R_orig (.inr (.inl (.inl kq)))).run (drvEnc σH) =
                    (R_orig.handle.eval (.cons (drvEnc σH)
                      (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) >>=
                      fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl kq)) rs.1, rs.2)) := by
                  cases kq with
                  | revealDhSecrets => exact absurd rfl hrev
                  | _ => rfl
                rw [hImplL]
                dsimp only [R_orig, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted]
                rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ki]
                let ρ_ki : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
                    Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
                    Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs,
                    (e2eTargetGameCodec S ℓ Pt).Q] :=
                  .cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                    (.cons (drvEnc σH) (.cons (.inl (.inl (keyIndQenc kq))) .nil)))
                have hokE : (subs.kiQueryOkE b0 qStart (.fst .v2) .v0).eval ρ_ki =
                    (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                      !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) :=
                  Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE_eval
                    b0 qStart hP (.fst .v2) .v0 ρ_ki rfl rfl
                    (hInv.base.mirror.prins_le.trans hInv.base.ki_le)
                    hInv.base.instMeta_length_le
                have hRefEq : (R_ref.impl (.inr (.inl (.inl kq)))).run σH =
                    if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                        !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
                      let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
                      pure (kr, (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                        nSpk nOpk σH.1 kq kr, σH.2))
                    else pure (.noneResp, σH) := by
                  cases kq with
                  | revealDhSecrets => exact absurd rfl hrev
                  | _ =>
                      change (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) = _
                      dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
                      split_ifs <;> simp only [bind_assoc, pure_bind, bhTargetRdec]
                rw [hRefEq]
                dsimp only [ρ_ki] at hokE
                rw [hokE]
                cases hok : (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                    !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq)
                · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Prod.map, id_eq, map_pure]
                  have hdec : (e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl kq))
                      (.inl (.inl (keyIndRenc .noneResp))) = .noneResp := by
                    dsimp only [e2eTargetGameCodec, _root_.ReductionDsl.e2eGameCodec]
                    exact Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndRdec_keyIndRenc .noneResp
                  exact congrArg (fun r => pure (r, drvEnc σH)) hdec
                · simp only [↓reduceIte]
                  have hq := eval_query_keyInd_loc (P := P) (C := C) (K := K) (decT := decT)
                    (encT := encT) .v0 ρ_ki kq rfl
                  dsimp only [ρ_ki] at hq
                  rw [hq]
                  simp only [bind_map_left, map_bind, bind_assoc, pure_bind]
                  refine bind_congr fun kr => ?_
                  have hm : (subs.mirrorE (.fst .v3) .v1 .v0).eval (.cons (keyIndRenc kr) ρ_ki) =
                      subs.drvEnc (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                        nSpk nOpk σH.1 kq kr) :=
                    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.mirrorClampedE_eval b0
                      (.fst .v3) .v1 .v0 (.cons (keyIndRenc kr) ρ_ki) σH.1 kq kr rfl rfl rfl
                  dsimp only [ρ_ki] at hm
                  simp only [hm, Prod.map, id_eq, map_pure]
                  rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndRdec_keyIndRenc]; rfl
              rw [hStepEq, bind_map_left, map_bind]
              by_cases hro : ∃ sec, kq = .roQuery sec
              · rcases hro with ⟨sec, rfl⟩
                have hC : ∀ rs ∈ support ((R_ref.impl (.inr (.inl (.inl (.roQuery sec))))).run σH),
                    HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone qSessDone rs.2 := by
                  intro rs hrs
                  change rs ∈ support (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) at hrs
                  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc] at hrs
                  split_ifs at hrs with hok
                  · simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
                      Set.mem_singleton_iff] at hrs
                    rcases hrs with ⟨kr, -, rfl⟩
                    have hMirRo : Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                        nSpk nOpk σH.1 (.roQuery sec) kr = σH.1 :=
                      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped_eq_of_lt
                        σH.1 (.roQuery sec) kr (fun h _ => nomatch h) (fun h _ => nomatch h)).trans
                        (by cases kr <;> rfl)
                    dsimp only; rw [hMirRo]; exact hInv
                  · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hrs
                    subst hrs; exact hInv
                have hCont := fun rs hrs => ih rs.1 qKiDone qKiRem qSendDone qSendRem
                  qStartDone qStartRem qSessDone qSessRem rs.2
                  (hOn.2 (by simp [isOnlineKiQ_loc]) rs.1)
                  (hSend.2 (by simp [isSendQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                  (hStart.2 (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                  (fun k hk => (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                  hqKi hqSend hqSt hqSess (hC rs hrs)
                refine ⟨bind_congr_of_forall_mem_support _ fun rs hrs => (hCont rs hrs).1, fun p hp => ?_⟩
                simp only [mem_support_bind_iff] at hp
                rcases hp with ⟨rs, hrs, hpv⟩; exact (hCont rs hrs).2 p hpv
              · have hNotRo : isOnlineKiQ_loc (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) := by
                  cases kq with
                  | roQuery sec => exact absurd ⟨sec, rfl⟩ hro
                  | _ => trivial
                have hOn1 := hOn.1 hNotRo
                have hSendNextLe : nextSendDone qSendDone kq ≤ S.N_send_tot := by
                  dsimp only [nextSendDone]
                  split_ifs with hsk
                  · have := (hSend.1 ((isSendQ_inl_inl kq).mpr hsk)).1; omega
                  · exact hInv.base.send_le
                have hC : ∀ rs ∈ support ((R_ref.impl (.inr (.inl (.inl kq)))).run σH),
                    HndlClampedKindInv C K b0 qStart qs
                      (qKiDone + 1) (nextSendDone qSendDone kq) qStartDone qSessDone rs.2 := by
                  intro rs hrs
                  have hRef' : (R_ref.impl (.inr (.inl (.inl kq)))).run σH =
                      if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                          !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
                        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                          OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
                        pure (kr, (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                          nSpk nOpk σH.1 kq kr, σH.2))
                      else pure (.noneResp, σH) := by
                    cases kq with
                    | revealDhSecrets => exact absurd rfl hrev
                    | _ =>
                        change (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) = _
                        dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
                        split_ifs <;> simp [bhTargetRdec]
                  rw [hRef'] at hrs
                  split_ifs at hrs with hok
                  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrs
                    rcases hrs with ⟨kr, -, rfl⟩
                    have hUnclamped := (HaltedKindSimInvInst.kiMirror_preserves
                      (σ := σH.1) (tracks := σH.2) hInv.base kq kr σH.1.st
                      (by have := hOn1.1; omega) hSendNextLe
                      (hInv.base.kiReach.mono (Nat.le_succ _))).1
                    have hMirClamp2 := Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvMirrorBounded_bhE2EMirrorClamped
                      (nP' := b0.q_total + 1) (nSend' := min b0.q_total S.N_send_tot + 1)
                      (nC' := b0.q_total + 1) hInv.drvMirrorBounded kq kr
                      (fun _ => le_rfl) (fun _ => le_rfl) (Nat.le_succ _) (Nat.le_succ _) le_rfl
                    have hMirQ : Computational.Proofs.E2E.Dsl.M3Interfaces.DrvQueryBounded
                        (qKiDone + 1) qStartDone
                        (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                          nSpk nOpk σH.1 kq kr) := by
                      refine ⟨hUnclamped.mirror.prins_le, ?_, ?_, hUnclamped.mirror.sends_le,
                        hUnclamped.mirror.corrPrins_le, hUnclamped.mirror.insts_le,
                        hUnclamped.mirror.instMeta_le, hUnclamped.mirror.revSpks_le,
                        hUnclamped.mirror.consumedOpks_le⟩
                      · dsimp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped]
                        split_ifs
                        · exact hUnclamped.mirror.bundles_le
                        · exact hInv.base.mirror.bundles_le.trans (Nat.le_succ _)
                      · dsimp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped]
                        split_ifs
                        · exact hUnclamped.mirror.opks_le
                        · exact hInv.base.mirror.opks_le.trans (Nat.le_succ _)
                    exact ⟨{ hUnclamped with
                      subsetSends := hUnclamped.subsetSends.of_sids_sends_eq rfl rfl
                      mirror := hMirQ }, hMirClamp2.bundles_le, hMirClamp2.opks_le⟩
                  · simp only [support_pure, Set.mem_singleton_iff] at hrs
                    subst hrs
                    exact ⟨HaltedKindSimInvInst.kiSkip_preserves hInv.base kq
                      (by have := hOn1.1; omega) hSendNextLe, hInv.bundles_clamped, hInv.opks_clamped⟩
                have hCont : ∀ rs ∈ support ((R_ref.impl (.inr (.inl (.inl kq)))).run σH),
                    ((simulateQ (hndlWrapKindImpl R_orig) (mx rs.1)).run (drvEnc rs.2) =
                      Prod.map id drvEnc <$> (simulateQ R_ref.impl (mx rs.1)).run rs.2) ∧
                    ∀ p ∈ support ((simulateQ R_ref.impl (mx rs.1)).run rs.2),
                      ∃ qKi' qSend' qSt' qSess',
                        HndlClampedKindInv C K b0 qStart qs qKi' qSend' qSt' qSess' p.2 := fun rs hrs => by
                  have hSt0 := hStart.2 (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1
                  have hSs0 := fun k hk =>
                    (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1
                  by_cases hsk : isSendKiQuery kq = true
                  · have hSend1 := hSend.1 ((isSendQ_inl_inl kq).mpr hsk)
                    have hNext : nextSendDone qSendDone kq = qSendDone + 1 := by simp [nextSendDone, hsk]
                    have hInv' := hC rs hrs; rw [hNext] at hInv'
                    exact ih rs.1 (qKiDone + 1) (qKiRem - 1) (qSendDone + 1) (qSendRem - 1)
                      qStartDone qStartRem qSessDone qSessRem rs.2
                      (hOn1.2 rs.1) (hSend1.2 rs.1) hSt0 hSs0
                      (by have := hOn1.1; omega) (by have := hSend1.1; omega) hqSt hqSess hInv'
                  · have hSend0 := hSend.2 (mt (isSendQ_inl_inl kq).mp hsk) rs.1
                    have hNext : nextSendDone qSendDone kq = qSendDone := by simp [nextSendDone, hsk]
                    have hInv' := hC rs hrs; rw [hNext] at hInv'
                    exact ih rs.1 (qKiDone + 1) (qKiRem - 1) qSendDone qSendRem
                      qStartDone qStartRem qSessDone qSessRem rs.2
                      (hOn1.2 rs.1) hSend0 hSt0 hSs0
                      (by have := hOn1.1; omega) hqSend hqSt hqSess hInv'
                refine ⟨bind_congr_of_forall_mem_support _ fun rs hrs => (hCont rs hrs).1, fun p hp => ?_⟩
                simp only [mem_support_bind_iff] at hp
                rcases hp with ⟨rs, hrs, hpv⟩; exact (hCont rs hrs).2 p hpv
          · cases ctl with
            | startDR sid =>
                have hSt1 := hStart.1 (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly])
                have hStepEq :
                    (hndlWrapKindImpl R_orig (.inr (.inl (.inr (.startDR sid))))).run (drvEnc σH) =
                      Prod.map id drvEnc <$> (R_ref.impl (.inr (.inl (.inr (.startDR sid))))).run σH := by
                  have hImplL : (hndlWrapKindImpl R_orig (.inr (.inl (.inr (.startDR sid))))).run (drvEnc σH) =
                      (R_orig.handle.eval (.cons (drvEnc σH)
                        (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr (.startDR sid)))) .nil)) >>=
                        fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) := rfl
                  rw [hImplL]
                  dsimp only [R_orig, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted]
                  rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ctl]
                  change (_ >>= fun rs => _) = Prod.map id drvEnc <$>
                    (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= fun rs => _)
                  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc,
                    Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC]
                  let Γ_ctl : List (Ty (atomicSig ℓ Pt)) :=
                    [sidT (ℓ := ℓ) (Pt := Pt) S,
                      Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
                      Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs,
                      (e2eTargetGameCodec S ℓ Pt).Q]
                  let ρ_ctl : Env Γ_ctl :=
                    .cons (sidV sid) (.cons (.inr (sidV sid))
                      (.cons (drvEnc σH) (.cons (.inl (.inr (sidV sid))) .nil)))
                  rw [comp_eval_bind_loc]
                  simp only [bind_assoc]
                  have hRet : (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
                      (Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .v2 .v0)).eval ρ_ctl =
                      pure (drvEnc σH, sidV sid) := rfl
                  dsimp only [ρ_ctl] at hRet
                  rw [hRet, pure_bind, comp_eval_caseOpt_loc]
                  let Γ1 := Ty.prod (Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs)
                    (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
                  let ρ1 : Env Γ1 := .cons (drvEnc σH, sidV sid) ρ_ctl
                  have hprep : (subs.prepStartSpkE b0 qStart (.fst (.fst .v0)) (.snd .v0)).eval ρ1 =
                      (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) :=
                    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE_eval
                      b0 qStart (.fst (.fst .v0)) (.snd .v0) ρ1 σH.1 sid rfl rfl hInv.drvMirrorBounded
                  dsimp only [ρ1, ρ_ctl] at hprep
                  rw [hprep]
                  rcases hguard : bhE2EGuard σH.1 sid with _ | ⟨_, _, u, j⟩
                  · simp [Option.map, Comp.eval, Expr.eval, bhTargetRdec]; rfl
                  · dsimp only [Option.map]
                    let Γ2 := Ty.prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
                      (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ1
                    let ρ2 : Env Γ2 := .cons (u, j) ρ1
                    rw [comp_eval_bind_loc]
                    have htsQ : (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE
                        (O := atomicE2EOps ℓ P C K decT encT) (.snd .v1)).eval ρ2 =
                        keyIndQenc (.testSession sid) := by simp [ρ2, ρ1, Expr.eval, Expr.v1]
                    have hq1 := eval_query_keyInd_loc
                      (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE (.snd .v1))
                      ρ2 (.testSession sid) htsQ
                    dsimp only [ρ2, ρ1, ρ_ctl] at hq1
                    rw [hq1]
                    simp only [bind_map_left, map_bind, bind_assoc]
                    refine bind_congr fun ts => ?_
                    let Γ3 := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ2
                    let ρ3 : Env Γ3 := .cons (keyIndRenc ts) ρ2
                    change ((if (Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE .v0).eval ρ3 = true then
                      (Comp.bind (Comp.query _root_.ReductionDsl.E2EKeyIndTag.keyInd
                          (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE .v1))
                        (Comp.bind (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt)
                            (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
                          (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
                            (.fst .v4) (.snd .v4) .v2 .v1 .v0))).eval ρ3
                    else
                      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
                        (Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .none (.fst .v2))).eval ρ3) >>= _) = _
                    rw [Computational.Proofs.E2E.Dsl.KindRedHalted.eval_krIsDrKeyRespAtomicE]
                    have hkr_dec : _root_.ReductionDsl.keyIndRdec
                        ((Expr.v0 : Expr (atomicE2EOps ℓ P C K decT encT) Γ3 _).eval ρ3) = ts := by
                      simp [ρ3, Expr.eval, Expr.v0,
                        Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndRdec_keyIndRenc]
                    rw [hkr_dec]
                    cases ts with
                    | drKeyResp dk =>
                        simp only [↓reduceIte]
                        rw [comp_eval_bind_loc]
                        have hskQ : (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE
                            (O := atomicE2EOps ℓ P C K decT encT) .v1).eval ρ3 =
                            keyIndQenc (.revealSpkSk u j) := by simp [ρ3, ρ2, Expr.eval, Expr.v1]
                        have hq2 := eval_query_keyInd_loc
                          (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE .v1)
                          ρ3 (.revealSpkSk u j) hskQ
                        dsimp only [ρ3, ρ2, ρ1, ρ_ctl] at hq2
                        rw [hq2]
                        simp only [bind_map_left, bind_assoc]
                        refine bind_congr fun sk => ?_
                        let Γ4 := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ3
                        let ρ4 : Env Γ4 := .cons (keyIndRenc sk) ρ3
                        have hsmp : (Comp.bind (.sample (I := e2eKeyIndTargetIface S ℓ Pt)
                            (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
                            (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
                              (.fst .v4) (.snd .v4) .v2 .v1 .v0)).eval ρ4 =
                            (bhLiftP (G := keyIndSpec S) ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
                              fun bv => (subs.finishStartSpkHaltedC b0 qStart
                                (.some (subs.drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0).eval
                                  (.cons bv ρ4)) := by
                          rw [comp_eval_bind_loc]
                          dsimp only [Comp.eval, e2eKeyIndTargetIface, _root_.ReductionDsl.atomicBaseSamplers,
                            _root_.ReductionDsl.unifSamplers]
                          rw [Computational.Proofs.E2E.Dsl.KindRedHaltedEval.atomicKeyIndTargetIface_liftP_eq_bhLiftP]
                          rfl
                        rw [hsmp]
                        simp only [bind_assoc]
                        refine bind_congr fun bv => ?_
                        let Γ5 := BV256 (ℓ := ℓ) (Pt := Pt) :: Γ4
                        let ρ5 : Env Γ5 := .cons bv ρ4
                        have hbit : (Expr.some (subs.drvBitE (.fst (.fst .v4)))).eval ρ5 = some σH.1.b :=
                          congrArg some (subs.drvBitE_eval (.fst (.fst .v4)) ρ5 σH.1 rfl)
                        have hfin : (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
                            (.fst .v4) (.snd .v4) .v2 .v1 .v0).eval ρ5 =
                            pure (let p := Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked
                                    T.init C K (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                                  (p.1, drvEnc p.2)) := by
                          refine (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC_eval
                            b0 qStart (.some (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvBitE (.fst (.fst .v4))))
                            (.fst .v4) (.snd .v4) .v2 .v1 .v0 ρ5 σH sid (.drKeyResp dk) sk rfl rfl rfl rfl
                            hInv.base.tracks_length_le hInv.drvMirrorBounded).trans ?_
                          dsimp only [subs,
                            Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
                            T, kemFailSessionTracker, kemFailCoreTracker, drvEnc,
                            Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedEnc,
                            Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked] at hbit ⊢
                          rw [hbit]
                          rfl
                        dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ_ctl] at hfin
                        rw [hfin]
                        simp [Prod.map, bhTargetRdec]
                    | _ =>
                        simp [Comp.eval, Expr.eval, bhTargetRdec]; rfl
                rw [hStepEq, bind_map_left, map_bind]
                have hC : ∀ rs ∈ support ((R_ref.impl (.inr (.inl (.inr (.startDR sid))))).run σH),
                    HndlClampedKindInv C K b0 qStart qs
                      qKiDone qSendDone (qStartDone + 1) qSessDone rs.2 := by
                  intro rs hrs
                  change rs ∈ support (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) at hrs
                  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc] at hrs
                  rcases hguard : (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with _ | ⟨u, j⟩
                  · rw [hguard] at hrs
                    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hrs
                    subst hrs
                    exact ⟨{ hInv.base with
                      start_le := by have := hSt1.1; omega
                      insts_le_start := hInv.base.insts_le_start.trans (Nat.le_succ _)
                      mirror := hInv.base.mirror.mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _) },
                      hInv.bundles_clamped, hInv.opks_clamped⟩
                  · rw [hguard] at hrs
                    simp only [bind_assoc, mem_support_bind_iff] at hrs
                    rcases hrs with ⟨ts, -, x, hx, hrsEq⟩
                    simp only [support_pure, Set.mem_singleton_iff] at hrsEq
                    subst hrsEq
                    cases ts with
                    | drKeyResp dk =>
                        simp only [mem_support_bind_iff, support_pure,
                          Set.mem_singleton_iff] at hx
                        rcases hx with ⟨sk, -, bv, -, rfl⟩
                        have hFinBase := (HaltedKindSimInvInst.finishStartSpkTracked_preserves
                          (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.kemBridgeTrackInvLocal_validSimTrackInv C.F K)
                          C K (some σH.1.b) (σ₀ := σH.1) (tracks := σH.2) hInv.base
                          (by have := hSt1.1; omega) sid (.drKeyResp dk) sk bv).1
                        obtain ⟨hbEq, hoEq⟩ := finishStartSpkTracked_bundles_opks_eq_loc T.init C K
                          (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                        exact ⟨hFinBase, hbEq ▸ hInv.bundles_clamped, hoEq ▸ hInv.opks_clamped⟩
                    | _ =>
                        simp only [support_pure, Set.mem_singleton_iff] at hx
                        subst hx
                        exact ⟨{ hInv.base with
                          start_le := by have := hSt1.1; omega
                          insts_le_start := hInv.base.insts_le_start.trans (Nat.le_succ _)
                          mirror := hInv.base.mirror.mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _) },
                          hInv.bundles_clamped, hInv.opks_clamped⟩
                have hCont := fun rs hrs => ih rs.1 qKiDone qKiRem qSendDone qSendRem
                  (qStartDone + 1) (qStartRem - 1) qSessDone qSessRem rs.2
                  (hOn.2 (by simp [isOnlineKiQ_loc]) rs.1)
                  (hSend.2 (by simp [isSendQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                  (hSt1.2 rs.1)
                  (fun k hk => (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                  hqKi hqSend (by have := hSt1.1; omega) hqSess (hC rs hrs)
                refine ⟨bind_congr_of_forall_mem_support _ fun rs hrs => (hCont rs hrs).1, fun p hp => ?_⟩
                simp only [mem_support_bind_iff] at hp
                rcases hp with ⟨rs, hrs, hpv⟩; exact (hCont rs hrs).2 p hpv
          · have hStepEq :
                (hndlWrapKindImpl R_orig (.inr (.inr ⟨i, sq⟩))).run (drvEnc σH) =
                  Prod.map id drvEnc <$> (R_ref.impl (.inr (.inr ⟨i, sq⟩))).run σH := by
              have hImplL : (hndlWrapKindImpl R_orig (.inr (.inr ⟨i, sq⟩))).run (drvEnc σH) =
                  (R_orig.handle.eval (.cons (drvEnc σH)
                    (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨i, sq⟩)) .nil)) >>=
                    fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inr ⟨i, sq⟩) rs.1, rs.2)) := rfl
              rw [hImplL]
              dsimp only [R_orig, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted]
              rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_sm]
              change (_ >>= fun rs => _) = Prod.map id drvEnc <$>
                (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= fun rs => _)
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              let ρ_sm : Env [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
                  Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs,
                  (e2eTargetGameCodec S ℓ Pt).Q] :=
                .cons (i, smQenc sq) (.cons (drvEnc σH) (.cons (.inr (i, smQenc sq)) .nil))
              have hHalted := hInv.base.toHaltedSimInv
                (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.kemBridgeTrackInvLocal_validSimTrackInv C.F K)
              have hsm := smStep.stepC_eval b0 qStart qInst qep
                hInv.base.insts_length_le hInv.base.metaAligned
                (hInv.base.mirror.corrPrins_le.trans hInv.base.ki_le)
                (hInv.base.mirror.revSpks_le.trans hInv.base.ki_le)
                (hInv.base.mirror.prins_le.trans hInv.base.ki_le)
                hHalted.sessions hInv.base.epoch_bounded
                hInv.base.tracks_length_le hHalted.tracks_inv
                .v1 (.fst .v0) (.snd .v0) ρ_sm i sq rfl rfl rfl
              change (((subs.haltedStepLocalSmC b0 qStart qInst qep .v1 (.fst .v0) (.snd .v0)).eval ρ_sm >>=
                fun v => pure ((.inr v.1 : (e2eTargetGameCodec S ℓ Pt).R.denote), v.2)) >>= _) = _
              dsimp only [subs, Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped]
              rw [hsm, atomicKeyIndLiftP_map_loc, bind_map_left]
              simp only [Computational.Proofs.E2E.Dsl.KindRedHaltedEval.atomicKeyIndTargetIface_liftP_eq_bhLiftP,
                bind_assoc, pure_bind, map_bind, map_pure]
              refine bind_congr fun res => ?_
              have hdec : (e2eTargetGameCodec S ℓ Pt).rdec (.inr ⟨i, sq⟩)
                  (.inr (Computational.Proofs.E2E.Dsl.KindRedHaltedEval.packAtomicSmRespEnc res.1)) =
                  bhTargetRdec (.inr ⟨i, sq⟩) (.inr res.1) := by
                have := Computational.Proofs.E2E.Dsl.KindRedHaltedEval.e2eTargetGameCodec_rdec_atomicKindRespEnc
                  (S := S) (ℓ := ℓ) (Pt := Pt) (.inr ⟨i, sq⟩) (.inr res.1)
                simpa [Computational.Proofs.E2E.Dsl.KindRedHaltedEval.atomicKindRespEnc] using this
              dsimp only [Prod.map, id_eq, drvEnc,
                Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedEnc, subs,
                Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped]
              dsimp only [e2eTargetGameCodec, _root_.ReductionDsl.e2eGameCodec] at hdec
              rw [hdec]
            rw [hStepEq, bind_map_left, map_bind]
            have hNextLe : ∀ (hi : i < qStart), qSessDone i + 1 ≤ qs i := fun hi => by
              have hpos := ((hSess' i hi).1 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly])).1
              have := hqSess i hi; omega
            have hC : ∀ rs ∈ support ((R_ref.impl (.inr (.inr ⟨i, sq⟩))).run σH),
                HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone
                  (nextSessDone qStart qSessDone i) rs.2 := by
              intro rs hrs
              change rs ∈ support (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) at hrs
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc] at hrs
              simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
                Set.mem_singleton_iff] at hrs
              rcases hrs with ⟨⟨sr, σH'⟩, h1, rfl⟩
              have hsm := Computational.Proofs.E2E.Dsl.KindRedHaltedEval.mem_support_of_bhLiftP _ h1
              have hSmBase := (HaltedKindSimInvInst.stepLocalSmSessionTracked_preserves
                (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.kemBridgeTrackInvLocal_validSimTrackInv C.F K)
                C K qep decT encT hInv.base i hNextLe sq hsm).1
              obtain ⟨hbEq, hoEq⟩ := stepLocalSmSessionTracked_bundles_opks_eq_loc T C K qep decT
                encT σH i sq hsm
              exact ⟨hSmBase, hbEq ▸ hInv.bundles_clamped, hoEq ▸ hInv.opks_clamped⟩
            have hCont : ∀ rs ∈ support ((R_ref.impl (.inr (.inr ⟨i, sq⟩))).run σH),
                ((simulateQ (hndlWrapKindImpl R_orig) (mx rs.1)).run (drvEnc rs.2) =
                  Prod.map id drvEnc <$> (simulateQ R_ref.impl (mx rs.1)).run rs.2) ∧
                ∀ p ∈ support ((simulateQ R_ref.impl (mx rs.1)).run rs.2),
                  ∃ qKi' qSend' qSt' qSess',
                    HndlClampedKindInv C K b0 qStart qs qKi' qSend' qSt' qSess' p.2 := fun rs hrs => by
              have hcSess : ∀ k < qStart,
                  (mx rs.1).IsQueryBoundP (isSessQ k) (nextSessRem_loc qStart qSessRem i k) := by
                intro k hk
                dsimp only [nextSessRem_loc]
                split_ifs with hki
                · rcases hki with ⟨_, hEq⟩
                  rw [hEq]
                  exact ((hSess' k hk).1 (by rw [hEq]; simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly])).2 rs.1
                · have hne : i ≠ k := fun h => hki ⟨hk, h⟩
                  exact (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly, hne]) rs.1
              have hqSess' : ∀ k < qStart,
                  nextSessDone qStart qSessDone i k + nextSessRem_loc qStart qSessRem i k ≤ qs k := by
                intro k hk
                by_cases hki : k = i
                · subst hki
                  simp only [nextSessDone, nextSessRem_loc, hk, and_self, ↓reduceIte]
                  have hpos := ((hSess' k hk).1 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly])).1
                  have := hqSess k hk; omega
                · have hki' : i ≠ k := Ne.symm hki
                  simp only [nextSessDone, nextSessRem_loc, hki, hki', and_false, ↓reduceIte]
                  exact hqSess k hk
              exact ih rs.1 qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem
                (nextSessDone qStart qSessDone i) (nextSessRem_loc qStart qSessRem i) rs.2
                (hOn.2 (by simp [isOnlineKiQ_loc]) rs.1)
                (hSend.2 (by simp [isSendQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                (hStart.2 (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly]) rs.1)
                hcSess hqKi hqSend hqSt hqSess' (hC rs hrs)
            refine ⟨bind_congr_of_forall_mem_support _ fun rs hrs => (hCont rs hrs).1, fun p hp => ?_⟩
            simp only [mem_support_bind_iff] at hp
            rcases hp with ⟨rs, hrs, hpv⟩; exact (hCont rs hrs).2 p hpv
  have hInitEq : R_orig.init.eval (.cons () .nil) =
      Prod.map id drvEnc <$> R_ref.init () := by
    dsimp only [R_orig, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted, R_ref,
      bhHndlKindRedWithHaltedClamped, Comp.eval, subs,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped]
    rw [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC_eval, atomicKeyIndLiftP_map_loc,
      bind_map_left]
    dsimp only [Computational.Proofs.E2E.Dsl.KindRedHaltedEval.atomicKeyIndTargetIface_liftP_eq_bhLiftP,
      bhLiftP]
    simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    rfl
  unfold hndlWrapKindRed BhShallowRed.eval
  rw [hInitEq, bind_map_left]
  have hOn0 := isQueryBoundP_isOnlineKiQ_loc hB
  rcases hB with ⟨_, hSend0, _, _, _, hStSend0, hStQ0, _, hSess0⟩
  have hStMin0 := isQueryBoundP_min B_A isStartQ hStQ0 hStSend0
  refine bind_congr_of_forall_mem_support _ fun ⟨_, σ0⟩ hσ0 => ?_
  dsimp only [Prod.map, id_eq]
  have hInv0 : HndlClampedKindInv C K b0 qStart qs 0 0 0 (fun _ => 0) σ0 := by
    dsimp only [R_ref, bhHndlKindRedWithHaltedClamped] at hσ0
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      true_and] at hσ0
    rcases hσ0 with ⟨drvH, hdrvH, rfl⟩
    have hdrvP := Computational.Proofs.E2E.Dsl.KindRedHaltedEval.mem_support_of_bhLiftP _ hdrvH
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdrvP
    rcases hdrvP with ⟨secb, -, rfl⟩
    exact ⟨HaltedKindSimInvInst.empty _ C K b0 qStart qs secb, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨hSimEq, hSimInv⟩ := hSim B_A 0 b0.q_total 0 S.N_send_tot 0 (min qStart S.N_send_tot)
    (fun _ => 0) qs σ0 hOn0 hSend0 hStMin0 hSess0 (by omega) (by omega) (by omega)
    (fun k _ => by omega) hInv0
  rw [hSimEq, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun ⟨b_out, σ_out⟩ hout => ?_
  rcases hSimInv (b_out, σ_out) hout with ⟨_, _, _, _, hInvOut⟩
  dsimp only [Prod.map, id_eq, R_ref, bhHndlKindRedWithHaltedClamped, R_orig,
    Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted, Comp.eval, subs,
    Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped]
  let ρ_f : Env [Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs, .bool] :=
    .cons (drvEnc σ_out) (.cons b_out .nil)
  exact congrArg pure (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindClampedE_eval
    b0 qStart (.fst .v0) .v1 ρ_f rfl hInvOut.base.insts_length_le)

/-- Step-1 exact `OracleComp` equivalence between `hndlWrapKindRed (redsHalted ...).kindRed B_A`
and `(bhHndlKindRedWithHaltedClamped ...).eval (fun _ => B_A) ()`. -/
private theorem hndlWrapKindRed_redsHalted_eq_clamped {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b0 := onlineClampedBudget b
    let T := kemFailSessionTracker (ℓ := ℓ) C.F K
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    hndlWrapKindRed R_orig B_A =
      (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
        (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
        P C K).eval (fun _ => B_A) () :=
  hndlWrapKindRed_kindRedHalted_eq_clamped S ℓ P C K qep decT encT
    { stepC := fun b' qSt qI qep' {_} σHE idxE sqE =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepCost := Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmCost ℓ
      stepSize := Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmSize
      stepC_cost := fun b' qSt qI qep' {_} σHE idxE sqE =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC_cost
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepC_size := fun b' qSt qI qep' {_} σHE idxE sqE =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC_size
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE
      stepC_queries := fun b' qSt qI qep' {_} σHE idxE sqE w =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC_queries
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE w
      stepCost_bound := fun b' qSt qI qep' =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmCost_le ℓ b' qSt qI qep'
      stepSize_bound := fun b' qSt qDR' qI qep' =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmSize_le S ℓ b' qSt qDR' qI qep'
      stepC_eval := fun b' qSt qI qep' {_} hInstLen hMeta hCorr hRev hPrin hSess hEp
          hTrLen hTrInv {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC_eval
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b' qSt qI qep' σHE idxE sqE ρ _ i sq
          hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen
          (fun st hst => ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩) }
    hP b qStart qs B_A hB

private theorem pqxdh1KeyHndl_stMono {S : Setup} (P : Primitives) (kq : KeyIndQuery S)
    (st : KeyIndState S) :
    ∀ out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run st),
      st.spkBundles.length ≤ out.2.spkBundles.length ∧
      st.opkEntries.length ≤ out.2.opkEntries.length := by
  intro out hout
  have h1 : ∀ {st0 st1 : KeyIndState S} (r : SignalPqxdh.KeyIndRespEntry S) {u : Unit × KeyIndState S},
      st0.spkBundles.length ≤ st1.spkBundles.length ∧ st0.opkEntries.length ≤ st1.opkEntries.length →
      u ∈ support ((recordKeyIndResp S P r).run st1) →
      st0.spkBundles.length ≤ u.2.spkBundles.length ∧ st0.opkEntries.length ≤ u.2.opkEntries.length := by
    intro st0 st1 r u h0 hu
    unfold recordKeyIndResp at hu
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hu
    rcases hpart : st1.sessions.find? _ with _ | s
    · rw [hpart] at hu
      obtain ⟨⟨_, st2⟩, hlift, hu⟩ := stateT_bind_mem_loc hu
      obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc hlift
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hu
      subst hu; exact h0
    · rw [hpart] at hu
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hu
      subst hu; exact h0
  cases kq with
  | revealDhSecrets =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl at hout
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, Bool.false_eq_true,
        ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
      subst hout; exact ⟨le_rfl, le_rfl⟩
  | initPrin u =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨⟨_, _⟩, h0, hout⟩ := stateT_bind_mem_loc hout
        obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
        obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
  | roQuery secrets =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      obtain ⟨⟨_, _⟩, h0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
      obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
  | corruptIK u =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hf : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hf] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · rw [hf] at hout; obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
  | genSPK u j =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases hf : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hf] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hf] at hout; dsimp only at hout
      obtain ⟨⟨_, _⟩, h0, hout⟩ := stateT_bind_mem_loc hout; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
      obtain ⟨⟨_, _⟩, h1', hout⟩ := stateT_bind_mem_loc hout; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h1'
      obtain ⟨⟨_, _⟩, h2, hout⟩ := stateT_bind_mem_loc hout; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h2
      obtain ⟨⟨_, _⟩, h3, hout⟩ := stateT_bind_mem_loc hout; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h3
      obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨Nat.le_succ _, le_rfl⟩
  | genOPK u j o =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨⟨_, _⟩, h0, hout⟩ := stateT_bind_mem_loc hout; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
      obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨le_rfl, Nat.le_succ _⟩
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      unfold runKeyIndInitiate at hout; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases hf : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hf] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hf] at hout; dsimp only at hout
      split at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨⟨_, st1⟩, h0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, h0eq⟩ := stateT_monadLift_mem_loc h0; subst st1
      obtain ⟨⟨_, st2⟩, h1', hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, h1eq⟩ := stateT_monadLift_mem_loc h1'; subst st2
      split at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases he : P.kemEncaps _ _ with _ | ⟨_, _⟩
      · rw [he] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [he] at hout; dsimp only at hout
      obtain ⟨⟨_, st3⟩, h2, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, h2eq⟩ := stateT_monadLift_mem_loc h2; subst st3
      rcases hp : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with _ | _
      · rw [hp] at hout; dsimp only at hout
        obtain ⟨⟨_, st3'⟩, h3, hout⟩ := stateT_bind_mem_loc hout
        obtain ⟨_, h3eq⟩ := stateT_monadLift_mem_loc h3; subst st3'
        obtain ⟨⟨_, st4⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, hst4_eq⟩
        rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
          rw [hfhp] at hout <;> dsimp only at hout <;>
          (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout;
           rw [hst4_eq]; exact ⟨le_rfl, le_rfl⟩)
      · rw [hp] at hout; dsimp only at hout
        obtain ⟨⟨_, st4⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, hst4_eq⟩
        rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with _ | _ <;>
          rw [hfhp] at hout <;> dsimp only at hout <;>
          (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout;
           rw [hst4_eq]; exact ⟨le_rfl, le_rfl⟩)
  | acceptOPK k j o hdr =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hfp] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfp] at hout; dsimp only at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩
      · rw [hfb] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfb] at hout; dsimp only at hout
      rcases hfo : st.opkEntries.find? _ with _ | ⟨_, _⟩
      · rw [hfo] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfo] at hout; dsimp only at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases ha : SignalPqxdh.Model.acceptKeys P _ with _ | _
      · rw [ha] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [ha] at hout; dsimp only at hout
      rcases hd : P.kemDecaps _ _ with _ | _
      · rw [hd] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hd] at hout; dsimp only at hout
      obtain ⟨⟨_, st0⟩, h0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, hst0⟩ := stateT_monadLift_mem_loc h0; rw [hst0] at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, hst1_eq⟩
      obtain ⟨⟨_, st2⟩, hrec, hout⟩ := stateT_bind_mem_loc hout
      have hM : st.spkBundles.length ≤ st2.spkBundles.length ∧
          st.opkEntries.length ≤ st2.opkEntries.length :=
        h1 (st0 := st) _ (by rw [hst1_eq]; exact ⟨le_rfl, by simp⟩) hrec
      rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with _ | _ <;>
        rw [hfhp] at hout <;> dsimp only at hout <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact hM)
  | acceptNoOPK k j l hdr =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩
      · rw [hfp] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfp] at hout; dsimp only at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩
      · rw [hfb] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfb] at hout; dsimp only at hout
      rcases ha : SignalPqxdh.Model.acceptKeys P _ with _ | _
      · rw [ha] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [ha] at hout; dsimp only at hout
      rcases hd : P.kemDecaps _ _ with _ | _
      · rw [hd] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hd] at hout; dsimp only at hout
      obtain ⟨⟨_, st0⟩, h0, hout⟩ := stateT_bind_mem_loc hout
      obtain ⟨_, hst0⟩ := stateT_monadLift_mem_loc h0; rw [hst0] at hout
      obtain ⟨⟨_, st1⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, hst1_eq⟩
      obtain ⟨⟨_, st2⟩, hrec, hout⟩ := stateT_bind_mem_loc hout
      have hM : st.spkBundles.length ≤ st2.spkBundles.length ∧
          st.opkEntries.length ≤ st2.opkEntries.length :=
        h1 (st0 := st) _ (by rw [hst1_eq]; exact ⟨le_rfl, le_rfl⟩) hrec
      rcases hfhp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with _ | _ <;>
        rw [hfhp] at hout <;> dsimp only at hout <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact hM)
  | testSession sid =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        subst hout; exact ⟨le_rfl, le_rfl⟩
      all_goals
        rcases hfs : st.sessions.find? _ with _ | _
        · rw [hfs] at hout
          rcases hfr : st.respSessions.find? _ with _ | _
          · rw [hfr] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
          rw [hfr] at hout; dsimp only at hout
          obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
          simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
          rcases hset with ⟨_, rfl⟩
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
        rw [hfs] at hout; dsimp only at hout
        obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
  | revealSessionKey sid =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hfs : st.sessions.find? _ with _ | _
      · rw [hfs] at hout
        rcases hfr : st.respSessions.find? _ with _ | _
        · rw [hfr] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
        rw [hfr] at hout; dsimp only at hout
        split_ifs at hout
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
        obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
        simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
        rcases hset with ⟨_, rfl⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfs] at hout; dsimp only at hout
      split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
  | revealSpkSk u j =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩
      · rw [hfb] at hout; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      rw [hfb] at hout; obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨by simp, le_rfl⟩
  | registerKey sk =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hout; dsimp only at hout
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
      dsimp only [registerAdvKey] at hout; split_ifs at hout
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨⟨_, _⟩, hset, hout⟩ := stateT_bind_mem_loc hout
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
      rcases hset with ⟨_, rfl⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨le_rfl, le_rfl⟩

private theorem pqxdh1KeyHndl_preserves_setupBounded {S : Setup} {P : Primitives}
    (kq : KeyIndQuery S) {st : KeyIndState S} (h : KeyIndSetupBounded S st)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run st)) :
    KeyIndSetupBounded S out.2 := by
  cases kq with
  | revealDhSecrets =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl at hout
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, Bool.false_eq_true,
        ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
      subst hout; exact h
  | _ => exact (pqxdhKeyIndImpl1KeyReal_preserves_setupBounded (P := P) _ h hout).1

private theorem pqxdh1KeyHndl_genSPK_succ {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (st : KeyIndState S)
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P (.genSPK u j)).run st))
    (hresp : out.1 matches .bundleResp ..) :
    out.2.spkBundles.length = st.spkBundles.length + 1 := by
  unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; dsimp only at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; nomatch hresp
  rcases hp : st.principals.find? _ with _ | ⟨_, _⟩
  · rw [hp] at hmem; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; nomatch hresp
  rw [hp] at hmem; dsimp only at hmem
  obtain ⟨⟨_, _⟩, h0, hmem⟩ := stateT_bind_mem_loc hmem; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
  obtain ⟨⟨_, _⟩, h1, hmem⟩ := stateT_bind_mem_loc hmem; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h1
  obtain ⟨⟨_, _⟩, h2, hmem⟩ := stateT_bind_mem_loc hmem; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h2
  obtain ⟨⟨_, _⟩, h3, hmem⟩ := stateT_bind_mem_loc hmem; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h3
  obtain ⟨⟨_, _⟩, hset, hmem⟩ := stateT_bind_mem_loc hmem
  simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
  rcases hset with ⟨_, rfl⟩
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; simp

private theorem pqxdh1KeyHndl_genOPK_succ {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (st : KeyIndState S)
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P (.genOPK u j o)).run st))
    (hresp : out.1 matches .pkResp ..) :
    out.2.opkEntries.length = st.opkEntries.length + 1 := by
  unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; dsimp only at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; nomatch hresp
  obtain ⟨⟨_, _⟩, h0, hmem⟩ := stateT_bind_mem_loc hmem; obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc h0
  obtain ⟨⟨_, _⟩, hset, hmem⟩ := stateT_bind_mem_loc hmem
  simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
  rcases hset with ⟨_, rfl⟩
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; simp

private theorem simulateQ_kiHndl_bhFwdU {S : Setup} {P : Primitives}
    (n : unifSpec.Domain) (kiSt : KeyIndState S) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P)
      (bhFwdU (G := keyIndSpec S) n)).run kiSt =
      (fun u => (u, kiSt)) <$> ($ᵗ Fin (n + 1) : ProbComp (Fin (n + 1))) := by
  dsimp only [bhFwdU]
  change ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
    fun a => pure (a, kiSt)) = _
  rw [map_eq_bind_pure_comp]; rfl

private theorem simulateQ_kiHndl_bhLiftP {S : Setup} {P : Primitives} {α : Type}
    (p : ProbComp α) (kiSt : KeyIndState S) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P)
      (bhLiftP (G := keyIndSpec S) p)).run kiSt =
      (fun a => (a, kiSt)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [bhLiftP, simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      have h1 : bhLiftP (G := keyIndSpec S) (liftM (OracleSpec.query q) >>= mx) =
          (bhFwdU q >>= fun u => bhLiftP (mx u)) := by simp [bhLiftP, simulateQ_bind]
      rw [h1]
      simp only [simulateQ_bind, StateT.run_bind]
      rw [simulateQ_kiHndl_bhFwdU q kiSt, bind_map_left, map_bind]
      exact bind_congr ih

set_option maxHeartbeats 1200000 in
/-- Step-2 exact `ProbComp` equivalence under `pqxdhKeyIndImpl1KeyHndl` between
`bhHndlKindRedWithHaltedClamped` and `bhHndlKindRedWithSessionTracked`. -/
private theorem simulateQ_kiHndl_clamped_eq_tracked {Pt : Type} {S : Setup} {ℓ : ℕ}
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b0 : QueryBudget) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let stepSm := bhE2EStepLocalSmSessionTracked T C K qep decT encT
    let nSpk := min b0.q_total S.N_spk_tot
    let nOpk := min b0.q_total S.N_opk_tot
    let kiImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndState S) ProbComp) + pqxdhKeyIndImpl1KeyHndl S P
    let implC := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithHaltedClamped nSpk nOpk T.init stepSm P C K)
    let implU := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)
    ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (qKiDone qKiRem : ℕ)
      (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))
      (kiSt : KeyIndState S),
      oa.IsQueryBoundP isOnlineKiQ_loc qKiRem →
      qKiDone + qKiRem ≤ b0.q_total →
      KeyIndSetupBounded S kiSt →
      σH.1.bundles.length ≤ qKiDone →
      σH.1.bundles.length ≤ kiSt.spkBundles.length →
      σH.1.opks.length ≤ qKiDone →
      σH.1.opks.length ≤ kiSt.opkEntries.length →
      (simulateQ kiImpl ((simulateQ implC oa).run σH)).run kiSt =
        (simulateQ kiImpl ((simulateQ implU oa).run σH)).run kiSt := by
  intro T stepSm nSpk nOpk kiImpl implC implU α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro _ _ _ _ _ _ _ _ _ _ _
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      intro qKiDone qKiRem σH kiSt hQb hqKi hSetup hBundQ hBundSt hOpkQ hOpkSt
      rw [isQueryBoundP_query_bind_iff] at hQb
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases q with u | t
      · have hC : (implC (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
        have hU : (implU (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
        rw [hC, hU]
        simp only [bind_assoc, simulateQ_bind, StateT.run_bind]
        rw [simulateQ_kiHndl_bhFwdU u kiSt, bind_map_left, bind_map_left]
        refine bind_congr fun v => ih v qKiDone qKiRem σH kiSt
          (by simpa [isOnlineKiQ_loc] using hQb.2 v) hqKi hSetup hBundQ hBundSt hOpkQ hOpkSt
      · rcases t with (kq | ctl) | ⟨i, sq⟩
        · by_cases hrev : kq = .revealDhSecrets
          · subst hrev
            have hpos : 0 < qKiRem := hQb.1.resolve_left (by simp [isOnlineKiQ_loc])
            have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc (qKiRem - 1) := by
              intro v; simpa [isOnlineKiQ_loc] using hQb.2 v
            have hC : (implC (.inr (.inl (.inl .revealDhSecrets)))).run σH =
                ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                  OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
              change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                    fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ), σH)) >>=
                  fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
              simp [bhTargetRdec]
            have hU : (implU (.inr (.inl (.inl .revealDhSecrets)))).run σH =
                ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                  OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
              change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                    fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ),
                      (bhE2EMirror σH.1 .revealDhSecrets kr, σH.2))) >>=
                  fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
              have hMir : ∀ kr, bhE2EMirror σH.1 .revealDhSecrets kr = σH.1 := fun kr => by
                cases kr <;> rfl
              simp [bhTargetRdec, hMir]
            rw [hC, hU]
            simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
            change ((pqxdhKeyIndImpl1KeyHndl S P .revealDhSecrets).run kiSt >>= _) = _
            refine bind_congr_of_forall_mem_support _ fun ⟨kr, kiSt'⟩ hmem => ?_
            have hSetup' := pqxdh1KeyHndl_preserves_setupBounded .revealDhSecrets hSetup hmem
            obtain ⟨hSpkLe, hOpkLe⟩ := pqxdh1KeyHndl_stMono P .revealDhSecrets kiSt (kr, kiSt') hmem
            exact ih kr (qKiDone + 1) (qKiRem - 1) σH kiSt' (hNextQb kr) (by omega) hSetup'
              (hBundQ.trans (Nat.le_succ _)) (hBundSt.trans hSpkLe)
              (hOpkQ.trans (Nat.le_succ _)) (hOpkSt.trans hOpkLe)
          · have hOkEq : bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq =
                bhDrvKiQueryOk P σH.1.toModelDriverBase kq := by
              cases kq with
              | revealDhSecrets => exact absurd rfl hrev
              | _ => rfl
            have hC : (implC (.inr (.inl (.inl kq)))).run σH =
                if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                    !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
                  let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
                  pure (kr, (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                    nSpk nOpk σH.1 kq kr, σH.2))
                else pure (.noneResp, σH) := by
              cases kq with
              | revealDhSecrets => exact absurd rfl hrev
              | _ =>
                  change (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) = _
                  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
                  split_ifs <;> simp [bhTargetRdec]
            have hU : (implU (.inr (.inl (.inl kq)))).run σH =
                if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                    !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
                  let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
                  pure (kr, (bhE2EMirror σH.1 kq kr, σH.2))
                else pure (.noneResp, σH) := by
              change (bhHndlKindHandleWithSessionTracked _ _ _ _ _ _ _ _ _ >>= _) = _
              dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]
              rw [hOkEq]
              cases h1 : bhDrvKiQueryOk P σH.1.toModelDriverBase kq <;>
                cases h2 : CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq <;>
                simp [bhTargetRdec]
            rw [hC, hU]
            by_cases hro : ∃ sec, kq = .roQuery sec
            · rcases hro with ⟨sec, rfl⟩
              have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := by
                intro v; simpa [isOnlineKiQ_loc] using hQb.2 v
              by_cases hok : (bhDrvKiQueryOk P σH.1.toModelDriverBase (.roQuery sec) &&
                  !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta (.roQuery sec)) = true
              · simp only [hok, ↓reduceIte, bind_assoc, simulateQ_bind,
                  simulateQ_spec_query, StateT.run_bind]
                change ((pqxdhKeyIndImpl1KeyHndl S P (.roQuery sec)).run kiSt >>= _) = _
                refine bind_congr_of_forall_mem_support _ fun ⟨kr, kiSt'⟩ hmem => ?_
                have hSetup' := pqxdh1KeyHndl_preserves_setupBounded (.roQuery sec) hSetup hmem
                obtain ⟨hSpkLe, hOpkLe⟩ := pqxdh1KeyHndl_stMono P (.roQuery sec) kiSt (kr, kiSt') hmem
                have hMirC : Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                    nSpk nOpk σH.1 (.roQuery sec) kr = σH.1 :=
                  (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped_eq_of_lt
                    σH.1 (.roQuery sec) kr (fun h _ => nomatch h) (fun h _ => nomatch h)).trans
                    (by cases kr <;> rfl)
                have hMirU : bhE2EMirror σH.1 (.roQuery sec) kr = σH.1 := by cases kr <;> rfl
                rw [hMirC, hMirU]
                exact ih kr qKiDone qKiRem σH kiSt' (hNextQb kr) hqKi hSetup'
                  hBundQ (hBundSt.trans hSpkLe) hOpkQ (hOpkSt.trans hOpkLe)
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                exact ih .noneResp qKiDone qKiRem σH kiSt (hNextQb .noneResp) hqKi hSetup
                  hBundQ hBundSt hOpkQ hOpkSt
            · have hp : isOnlineKiQ_loc (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) := by
                cases kq with | roQuery sec => exact absurd ⟨sec, rfl⟩ hro | _ => trivial
              have hpos : 0 < qKiRem := hQb.1.resolve_left (fun h => h hp)
              have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc (qKiRem - 1) := by
                intro v; simpa [hp] using hQb.2 v
              by_cases hok : (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                  !CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq) = true
              · simp only [hok, ↓reduceIte, bind_assoc, simulateQ_bind,
                  simulateQ_spec_query, StateT.run_bind]
                change ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt >>= _) = _
                refine bind_congr_of_forall_mem_support _ fun ⟨kr, kiSt'⟩ hmem => ?_
                have hSetup' := pqxdh1KeyHndl_preserves_setupBounded kq hSetup hmem
                obtain ⟨hSpkLe, hOpkLe⟩ := pqxdh1KeyHndl_stMono P kq kiSt (kr, kiSt') hmem
                have hMirEq : Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped
                    nSpk nOpk σH.1 kq kr = bhE2EMirror σH.1 kq kr :=
                  Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.bhE2EMirrorClamped_eq_of_lt
                    σH.1 kq kr
                    (fun hg hb => by
                      cases kq with
                      | genSPK u j =>
                          cases kr with
                          | bundleResp _ =>
                              have h1 := pqxdh1KeyHndl_genSPK_succ P u j kiSt hmem rfl
                              have h2 := hSetup'.spkBundles_le; dsimp only [nSpk] at *; omega
                          | _ => cases hb
                      | _ => cases hg)
                    (fun hg hpk => by
                      cases kq with
                      | genOPK u j o =>
                          cases kr with
                          | pkResp _ =>
                              have h1 := pqxdh1KeyHndl_genOPK_succ P u j o kiSt hmem rfl
                              have h2 := hSetup'.opkEntries_le; dsimp only [nOpk] at *; omega
                          | _ => cases hpk
                      | _ => cases hg)
                rw [hMirEq]
                have hBundNext : (bhE2EMirror σH.1 kq kr).bundles.length ≤ qKiDone + 1 ∧
                    (bhE2EMirror σH.1 kq kr).bundles.length ≤ kiSt'.spkBundles.length := by
                  cases kq with
                  | genSPK u j =>
                      cases kr with
                      | bundleResp bnd =>
                          have h1 := pqxdh1KeyHndl_genSPK_succ P u j kiSt hmem rfl
                          simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror, List.length_cons]
                          dsimp only at h1; omega
                      | _ =>
                          simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror]
                          exact ⟨hBundQ.trans (Nat.le_succ _), hBundSt.trans hSpkLe⟩
                  | _ =>
                      cases kr <;>
                        (simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror];
                         exact ⟨hBundQ.trans (Nat.le_succ _), hBundSt.trans hSpkLe⟩)
                have hOpkNext : (bhE2EMirror σH.1 kq kr).opks.length ≤ qKiDone + 1 ∧
                    (bhE2EMirror σH.1 kq kr).opks.length ≤ kiSt'.opkEntries.length := by
                  cases kq with
                  | genOPK u j o =>
                      cases kr with
                      | pkResp pk =>
                          have h1 := pqxdh1KeyHndl_genOPK_succ P u j o kiSt hmem rfl
                          simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror, List.length_cons]
                          dsimp only at h1; omega
                      | _ =>
                          simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror]
                          exact ⟨hOpkQ.trans (Nat.le_succ _), hOpkSt.trans hOpkLe⟩
                  | _ =>
                      cases kr <;>
                        (simp only [bhE2EMirror, CryptoVerification.E2E.bhBaseMirror];
                         exact ⟨hOpkQ.trans (Nat.le_succ _), hOpkSt.trans hOpkLe⟩)
                exact ih kr (qKiDone + 1) (qKiRem - 1) (bhE2EMirror σH.1 kq kr, σH.2) kiSt'
                  (hNextQb kr) (by omega) hSetup' hBundNext.1 hBundNext.2 hOpkNext.1 hOpkNext.2
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                exact ih .noneResp (qKiDone + 1) (qKiRem - 1) σH kiSt (hNextQb .noneResp)
                  (by omega) hSetup (hBundQ.trans (Nat.le_succ _)) hBundSt
                  (hOpkQ.trans (Nat.le_succ _)) hOpkSt
        · cases ctl with
          | startDR sid =>
              have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := by
                intro v; simpa [isOnlineKiQ_loc] using hQb.2 v
              have hC : (implC (.inr (.inl (.inr (.startDR sid))))).run σH =
                  (bhHndlKindHandleWithHaltedClamped nSpk nOpk T.init stepSm P C K σH
                      (bhTargetQenc (.inl (.inr (.startDR sid)))) >>=
                    fun rs => pure (bhTargetRdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) := rfl
              have hU : (implU (.inr (.inl (.inr (.startDR sid))))).run σH =
                  (bhHndlKindHandleWithSessionTracked T P C K qep decT encT σH
                      (bhTargetQenc (.inl (.inr (.startDR sid)))) >>=
                    fun rs => pure (bhTargetRdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) := rfl
              rw [hC, hU]
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhHndlKindHandleWithSessionTracked,
                bhTargetQenc]
              rcases hguard : bhE2EGuard σH.1 sid with _ | ⟨_, _, u, j⟩
              · simp only [Option.map, pure_bind, bhTargetRdec]
                exact ih none qKiDone qKiRem σH kiSt (hNextQb none) hqKi hSetup
                  hBundQ hBundSt hOpkQ hOpkSt
              · simp only [Option.map, bind_assoc, simulateQ_bind, simulateQ_spec_query,
                  StateT.run_bind, bhTargetRdec]
                change ((pqxdhKeyIndImpl1KeyHndl S P (.testSession sid)).run kiSt >>= _) = _
                refine bind_congr_of_forall_mem_support _ fun ⟨ts, kiSt1⟩ hmem1 => ?_
                have hSetup1 := pqxdh1KeyHndl_preserves_setupBounded (.testSession sid) hSetup hmem1
                obtain ⟨hSpk1, hOpk1⟩ := pqxdh1KeyHndl_stMono P (.testSession sid) kiSt (ts, kiSt1) hmem1
                cases ts with
                | drKeyResp dk =>
                    simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
                    change ((pqxdhKeyIndImpl1KeyHndl S P (.revealSpkSk u j)).run kiSt1 >>= _) = _
                    refine bind_congr_of_forall_mem_support _ fun ⟨sk, kiSt2⟩ hmem2 => ?_
                    have hSetup2 := pqxdh1KeyHndl_preserves_setupBounded (.revealSpkSk u j) hSetup1 hmem2
                    obtain ⟨hSpk2, hOpk2⟩ := pqxdh1KeyHndl_stMono P (.revealSpkSk u j) kiSt1 (sk, kiSt2) hmem2
                    rw [simulateQ_kiHndl_bhLiftP ($ᵗ BitVec 256 : ProbComp (BitVec 256)) kiSt2,
                      bind_map_left, bind_map_left]
                    refine bind_congr fun bv => ?_
                    obtain ⟨hbEq, hoEq⟩ := finishStartSpkTracked_bundles_opks_eq_loc T.init C K
                      (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                    let pFin := Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked
                      T.init C K (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                    have hFin := ih pFin.1 qKiDone qKiRem pFin.2 kiSt2 (hNextQb pFin.1) hqKi hSetup2
                      (hbEq ▸ hBundQ) (hbEq ▸ (hBundSt.trans (hSpk1.trans hSpk2)))
                      (hoEq ▸ hOpkQ) (hoEq ▸ (hOpkSt.trans (hOpk1.trans hOpk2)))
                    dsimp only [pFin, Computational.Proofs.E2E.Dsl.KindRedHalted.bhE2EFinishStartSpkTracked] at hFin ⊢
                    cases hres : (bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) sk bv).1 <;>
                      simp only [hres] at hFin ⊢ <;> exact hFin
                | _ =>
                    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                    exact ih none qKiDone qKiRem σH kiSt1 (hNextQb none) hqKi hSetup1
                      hBundQ (hBundSt.trans hSpk1) hOpkQ (hOpkSt.trans hOpk1)
        · have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := by
            intro v; simpa [isOnlineKiQ_loc] using hQb.2 v
          have hC : (implC (.inr (.inr ⟨i, sq⟩))).run σH =
              (bhHndlKindHandleWithHaltedClamped nSpk nOpk T.init stepSm P C K σH
                  (bhTargetQenc (.inr ⟨i, sq⟩)) >>=
                fun rs => pure (bhTargetRdec (.inr ⟨i, sq⟩) rs.1, rs.2)) := rfl
          have hU : (implU (.inr (.inr ⟨i, sq⟩))).run σH =
              (bhHndlKindHandleWithSessionTracked T P C K qep decT encT σH
                  (bhTargetQenc (.inr ⟨i, sq⟩)) >>=
                fun rs => pure (bhTargetRdec (.inr ⟨i, sq⟩) rs.1, rs.2)) := rfl
          rw [hC, hU]
          dsimp only [bhHndlKindHandleWithHaltedClamped, bhHndlKindHandleWithSessionTracked,
            bhTargetQenc]
          simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
          rw [simulateQ_kiHndl_bhLiftP (stepSm σH i sq) kiSt, bind_map_left, bind_map_left]
          refine bind_congr_of_forall_mem_support _ fun res hres => ?_
          obtain ⟨hbEq, hoEq⟩ := stepLocalSmSessionTracked_bundles_opks_eq_loc T C K qep decT
            encT σH i sq hres
          exact ih _ qKiDone qKiRem res.2 kiSt (hNextQb _) hqKi hSetup
            (hbEq ▸ hBundQ) (hbEq ▸ hBundSt) (hoEq ▸ hOpkQ) (hoEq ▸ hOpkSt)

/-- **Exact `pqxdhKeyInd1KeyHndlExp` and `KeyInd1KeyHndlAdvantage` equality between
`hndlWrapKindRed (redsHalted ...).kindRed B_A` and `bhHndlKindRedWithSessionTracked`!** -/
theorem hndlWrapKindRed_redsHalted_exp_eq_tracked {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    pqxdhKeyInd1KeyHndlExp S P ⟨hndlWrapKindRed R_orig B_A⟩ =
      pqxdhKeyInd1KeyHndlExp S P
        ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B_A) ()⟩ := by
  intro qDR qInst T R_orig
  set b0 := onlineClampedBudget b
  have hStep1 := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only at hStep1
  rw [hStep1]
  unfold pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  refine bind_congr fun secb => ?_
  have hRunEq :
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          pqxdhKeyIndImpl1KeyHndl S P)
        ((bhHndlKindRedWithHaltedClamped (min b0.q_total S.N_spk_tot) (min b0.q_total S.N_opk_tot)
            T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K).eval
          (fun _ => B_A) ())).run (KeyIndState.empty S secb) =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          pqxdhKeyIndImpl1KeyHndl S P)
        ((bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval
          (fun _ => B_A) ())).run (KeyIndState.empty S secb) := by
    unfold BhShallowRed.eval
    dsimp only [bhHndlKindRedWithHaltedClamped, bhHndlKindRedWithSessionTracked]
    simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
    rw [simulateQ_kiHndl_bhLiftP
      (do let b1 ← ($ᵗ Bool : ProbComp Bool)
          return (({ b := b1 } : BHE2EDrvState S ℓ), ([] : List (KemFailSessionTrack C.F Bytes))))
      (KeyIndState.empty S secb), bind_map_left, bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun drv0 hx => ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨b1, -, rfl⟩
    have hSim2 := simulateQ_kiHndl_clamped_eq_tracked (Pt := Pt) P C K qep decT encT b0
      B_A 0 b0.q_total ({ b := b1 }, []) (KeyIndState.empty S secb)
      (isQueryBoundP_isOnlineKiQ_loc hB) (by omega) (KeyIndSetupBounded.empty S secb)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [T] at hSim2 ⊢
    exact congrArg (fun m => m >>= fun x =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P)
        (pure (x.1.1 == x.1.2.1.b || bhE2EDrvWon x.1.2.1 x.1.2.1.b))).run x.2) hSim2
  have hTeq : kemFailSessionTracker (ℓ := ℓ) C.F K = T := by
    show Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker.mk _ _ _ =
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.SessionHaltTracker.mk _ _ _
    congr 1
    funext _ Q w res st
    have hEqFn : (fun wp : Bytes × CryptoGames.Party => (wp.1 == w) && (wp.2 == Q.other)) =
        (fun wp : Bytes × CryptoGames.Party =>
          (@BEq.beq Bytes instBEqOfDecidableEq wp.1 w) && (wp.2 == Q.other)) := by
      funext wp
      congr 1
      by_cases h : wp.1 = w
      · simp [h]
      · simp [h]
    rw [hEqFn]
    cases res with
    | none => rfl
    | some r =>
      cases r with
      | rejected => rfl
      | accepted _ _ _ =>
        cases st.2.reverse.findIdx? (fun wp =>
            (@BEq.beq Bytes instBEqOfDecidableEq wp.1 w) && (wp.2 == Q.other)) <;> rfl
  rw [hTeq]
  exact congrArg (fun m => m >>= fun __x =>
    if (!allTestedSessionsFreshHndl P __x.2) = true then $ᵗ Bool else pure (__x.1 == secb)) hRunEq

theorem hndlWrapKindRed_redsHalted_adv_eq_tracked {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    KeyInd1KeyHndlAdvantage S P ⟨hndlWrapKindRed R_orig B_A⟩ =
      KeyInd1KeyHndlAdvantage S P
        ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B_A) ()⟩ := by
  intro qDR qInst T R_orig
  unfold KeyInd1KeyHndlAdvantage
  rw [hndlWrapKindRed_redsHalted_exp_eq_tracked S ℓ P C K qep decT encT hP b qStart qs B_A hB]

private def kiWrapPred {S : Setup} {ℓ : ℕ} (P_ki : KeyIndQuery S → Prop) :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop
  | .inr (.inl (.inl kq)) => P_ki kq
  | _ => False

private instance instDecidablePredKiWrapPred {S : Setup} {ℓ : ℕ}
    (P_ki : KeyIndQuery S → Prop) [DecidablePred P_ki] :
    DecidablePred (kiWrapPred (S := S) (ℓ := ℓ) P_ki) := fun q => by
  rcases q with _ | ((kq | _) | _)
  · exact isFalse id
  · dsimp only [kiWrapPred]; infer_instance
  · exact isFalse id
  · exact isFalse id

set_option maxHeartbeats 600000 in
/-- `QueryBounded` on `hndlWrapKindRed (redsHalted ...).kindRed B_A` at
`keyIndReductionBudget S qStart b` (directly via `hndlWrapKindRed_redsHalted_eq_clamped`). -/
theorem hndlWrapKindRed_redsHalted_queryBounded {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    QueryBounded (⟨hndlWrapKindRed R_orig B_A⟩ : KeyIndAdversary S)
      (keyIndReductionBudget S qStart b) := by
  intro qDR qInst R_orig
  set b0 := onlineClampedBudget b
  set T := kemFailSessionTracker (ℓ := ℓ) C.F K
  have hEq := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only [qDR, qInst, R_orig] at hEq
  rw [hEq]
  let impl := (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
    (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
    P C K).impl
  have hZeroLiftP : ∀ {α : Type} {Pred : (unifSpec + keyIndSpec S).Domain → Prop}
      [DecidablePred Pred] (hInl : ∀ u, ¬ Pred (.inl u)) (p : ProbComp α),
      (bhLiftP (G := keyIndSpec S) p).IsQueryBoundP Pred 0 := by
    intro α Pred _ hInl p
    induction p using OracleComp.inductionOn with
    | pure _ => simp [bhLiftP]
    | query_bind u mx ih =>
        have h1 : bhLiftP (G := keyIndSpec S) (liftM (OracleSpec.query u) >>= mx) =
            (bhFwdU u >>= fun v => bhLiftP (mx v)) := by simp [bhLiftP, simulateQ_bind]
        rw [h1]
        change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= fun v => bhLiftP (mx v)).IsQueryBoundP Pred 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (hInl u), fun v => by simpa [hInl u] using ih v⟩
  have hQBind : ∀ {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
      (hInl : ∀ u, ¬ Pred (.inl u))
      (P_ki : KeyIndQuery S → Prop) [DecidablePred P_ki]
      (hKi : ∀ kq, Pred (.inr kq) → P_ki kq)
      (cStart : ℕ) (hStart : ∀ sid u j,
        (if Pred (.inr (.testSession sid)) then 1 else 0) +
        (if Pred (.inr (.revealSpkSk u j)) then 1 else 0) ≤ cStart)
      {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (nKi nSt : ℕ) (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
      oa.IsQueryBoundP (kiWrapPred P_ki) nKi →
      oa.IsQueryBoundP isStartQ nSt →
      ((simulateQ impl oa).run σH).IsQueryBoundP Pred (nKi + cStart * nSt) := by
    intro Pred _ hInl P_ki _ hKi cStart hStart α oa
    induction oa using OracleComp.inductionOn with
    | pure x => intro _ _ _ _ _; simp [simulateQ_pure, StateT.run_pure]
    | query_bind q mx ih =>
        intro nKi nSt σH hQKi hQSt
        rw [isQueryBoundP_query_bind_iff] at hQKi hQSt
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | ((kq | ctl) | ⟨i, sq⟩)
        · change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
              OracleComp (unifSpec + keyIndSpec S) _) >>=
            fun v => (simulateQ impl (mx v)).run σH).IsQueryBoundP Pred _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (hInl u), fun v => by
            simpa [hInl u] using ih v nKi nSt σH (by simpa [kiWrapPred] using hQKi.2 v)
              (by simpa [isStartQ, bhClassifyTarget] using hQSt.2 v)⟩
        · by_cases hp : P_ki kq
          · have hPos : 0 < nKi := hQKi.1.resolve_left (by simp [kiWrapPred, hp])
            have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) (nKi - 1) := by
              intro v; simpa [kiWrapPred, hp] using hQKi.2 v
            have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ nSt := by
              intro v; simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
            have hSub : ∀ (σ' : KeyIndResponse → _),
                ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                  OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                  fun kr => (simulateQ impl (mx kr)).run (σ' kr)).IsQueryBoundP Pred (nKi + cStart * nSt) := by
              intro σ'
              rw [isQueryBoundP_query_bind_iff]
              refine ⟨Or.inr (by omega), fun kr => ?_⟩
              split_ifs
              · exact (ih kr (nKi - 1) nSt (σ' kr) (hNextKi kr) (hNextSt kr)).mono (by omega)
              · exact (ih kr (nKi - 1) nSt (σ' kr) (hNextKi kr) (hNextSt kr)).mono (by omega)
            cases kq with
            | revealDhSecrets =>
                have hRev : (impl (.inr (.inl (.inl .revealDhSecrets)))).run σH =
                    ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                      OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
                  change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                        fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ), σH)) >>=
                      fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
                  simp [bhTargetRdec]
                rw [hRev]
                simpa [bind_assoc, pure_bind] using hSub (fun _ => σH)
            | _ =>
                change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
                dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
                split_ifs
                · simpa [bind_assoc, pure_bind, bhTargetRdec] using hSub _
                · simp only [pure_bind, bhTargetRdec]
                  exact (ih .noneResp (nKi - 1) nSt σH (hNextKi .noneResp) (hNextSt .noneResp)).mono (by omega)
          · have hNotP : ¬ Pred (.inr kq) := fun h => hp (hKi kq h)
            have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := by
              intro v; simpa [kiWrapPred, hp] using hQKi.2 v
            have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ nSt := by
              intro v; simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
            have hSub : ∀ (σ' : KeyIndResponse → _),
                ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                  OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                  fun kr => (simulateQ impl (mx kr)).run (σ' kr)).IsQueryBoundP Pred (nKi + cStart * nSt) := by
              intro σ'
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inl hNotP, fun kr => by
                simpa [hNotP] using ih kr nKi nSt (σ' kr) (hNextKi kr) (hNextSt kr)⟩
            cases kq with
            | revealDhSecrets =>
                have hRev : (impl (.inr (.inl (.inl .revealDhSecrets)))).run σH =
                    ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                      OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
                  change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                        OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                        fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ), σH)) >>=
                      fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
                  simp [bhTargetRdec]
                rw [hRev]
                simpa [bind_assoc, pure_bind] using hSub (fun _ => σH)
            | _ =>
                change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
                dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
                split_ifs
                · simpa [bind_assoc, pure_bind, bhTargetRdec] using hSub _
                · simp only [pure_bind, bhTargetRdec]
                  exact ih .noneResp nKi nSt σH (hNextKi .noneResp) (hNextSt .noneResp)
        · cases ctl with
          | startDR sid =>
              have hPos : 0 < nSt := hQSt.1.resolve_left (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly])
              have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := by
                intro v; simpa [kiWrapPred] using hQKi.2 v
              have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ (nSt - 1) := by
                intro v; simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
              change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              rcases hguard : (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with _ | ⟨u, j⟩
              · rw [hguard]; simp only [pure_bind, bhTargetRdec]
                exact (ih none nKi (nSt - 1) σH (hNextKi none) (hNextSt none)).mono
                  (Nat.add_le_add_left (Nat.mul_le_mul_left cStart (Nat.sub_le _ _)) _)
              · rw [hguard]; simp only [bind_assoc, pure_bind, bhTargetRdec]
                have hCS := hStart sid u j
                rw [isQueryBoundP_query_bind_iff]
                refine ⟨by by_cases h1 : Pred (.inr (.testSession sid))
                           · right; have : 1 ≤ cStart := by simp [h1] at hCS; omega
                             have : cStart ≤ cStart * nSt := Nat.le_mul_of_pos_right cStart hPos
                             omega
                           · exact Or.inl h1, fun ts => ?_⟩
                cases ts with
                | drKeyResp dk =>
                    simp only [bind_assoc, pure_bind]
                    rw [isQueryBoundP_query_bind_iff]
                    refine ⟨by by_cases h2 : Pred (.inr (.revealSpkSk u j))
                               · right
                                 have h12 : (if Pred (.inr (.testSession sid)) then 1 else 0) + 1 ≤ cStart := by
                                   simpa [h2] using hCS
                                 have hMul : cStart ≤ cStart * nSt := Nat.le_mul_of_pos_right cStart hPos
                                 split_ifs at h12 ⊢ <;> omega
                               · exact Or.inl h2, fun sk => ?_⟩
                    refine isQueryBoundP_bind_of_zero_left_loc (hZeroLiftP hInl _) fun bv _ => ?_
                    refine (ih _ nKi (nSt - 1) _ (hNextKi _) (hNextSt _)).mono ?_
                    have hMul : cStart * (nSt - 1) + cStart = cStart * nSt := by
                      rw [← Nat.mul_add_one, Nat.sub_add_cancel hPos]
                    split_ifs at hCS ⊢ <;> omega
                | _ =>
                    simp only [pure_bind]
                    refine (ih none nKi (nSt - 1) σH (hNextKi none) (hNextSt none)).mono ?_
                    have hMul : cStart * (nSt - 1) + cStart = cStart * nSt := by
                      rw [← Nat.mul_add_one, Nat.sub_add_cancel hPos]
                    split_ifs at hCS ⊢ <;> omega
        · have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := by
            intro v; simpa [kiWrapPred] using hQKi.2 v
          have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ nSt := by
            intro v; simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
          change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
          dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
          simp only [bind_assoc, pure_bind]
          refine isQueryBoundP_bind_of_zero_left_loc (hZeroLiftP hInl _) fun res _ => ?_
          exact ih _ nKi nSt res.2 (hNextKi _) (hNextSt _)
  have hEvalBound : ∀ {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
      (hInl : ∀ u, ¬ Pred (.inl u))
      (P_ki : KeyIndQuery S → Prop) [DecidablePred P_ki]
      (hKi : ∀ kq, Pred (.inr kq) → P_ki kq)
      (cStart : ℕ) (hStart : ∀ sid u j,
        (if Pred (.inr (.testSession sid)) then 1 else 0) +
        (if Pred (.inr (.revealSpkSk u j)) then 1 else 0) ≤ cStart)
      (nKi nSt : ℕ),
      B_A.IsQueryBoundP (kiWrapPred P_ki) nKi →
      B_A.IsQueryBoundP isStartQ nSt →
      ((bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
          (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
          P C K).eval (fun _ => B_A) ()).IsQueryBoundP Pred (nKi + cStart * nSt) := by
    intro Pred _ hInl P_ki _ hKi cStart hStart nKi nSt hQKi hQSt
    unfold BhShallowRed.eval
    dsimp only [bhHndlKindRedWithHaltedClamped]
    simp only [bind_assoc, pure_bind]
    refine isQueryBoundP_bind_of_zero_left_loc (hZeroLiftP hInl _) fun drvH _ => ?_
    exact isQueryBoundP_bind_of_zero_right_loc
      (hQBind hInl P_ki hKi cStart hStart B_A nKi nSt drvH hQKi hQSt)
      fun _ _ => by simp
  rcases hB with ⟨hRo, hSend, hRecv, hTot, hOn, hStSend, hStQ, _, _⟩
  have hStMin := isQueryBoundP_min B_A isStartQ hStQ hStSend
  have hRoB := hEvalBound (Pred := SignalPqxdh.isKeyIndRoQuery)
    (fun _ => by simp [SignalPqxdh.isKeyIndRoQuery]) (fun kq => kq matches .roQuery _)
    (fun kq h => by cases kq <;> simp [SignalPqxdh.isKeyIndRoQuery] at h ⊢) 0
    (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRoQuery]) b.q_ro (min qStart S.N_send_tot)
    (isQueryBoundP_mono_pred_loc (fun q hq => by
      rcases q with _ | ((kq | _) | _)
      · cases hq
      · cases kq <;> simp [kiWrapPred, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
      · cases hq
      · cases hq) hRo) hStMin
  have hSendB := hEvalBound (Pred := SignalPqxdh.isKeyIndSendQuery)
    (fun _ => by simp [SignalPqxdh.isKeyIndSendQuery]) (fun kq => isSendKiQuery kq = true)
    (fun kq h => by cases kq <;> simp [SignalPqxdh.isKeyIndSendQuery, isSendKiQuery] at h ⊢) 0
    (fun _ _ _ => by simp [SignalPqxdh.isKeyIndSendQuery]) S.N_send_tot (min qStart S.N_send_tot)
    (isQueryBoundP_mono_pred_loc (fun q hq => by
      rcases q with _ | ((kq | _) | _)
      · cases hq
      · cases kq <;> simp [kiWrapPred, isSendKiQuery, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
      · cases hq
      · cases hq) hSend) hStMin
  have hRecvB := hEvalBound (Pred := SignalPqxdh.isKeyIndRecvQuery)
    (fun _ => by simp [SignalPqxdh.isKeyIndRecvQuery])
    (fun kq => (match kq with | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => true | _ => false) = true)
    (fun kq h => by cases kq <;> simp [SignalPqxdh.isKeyIndRecvQuery] at h ⊢) 0
    (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRecvQuery]) S.N_recv_tot (min qStart S.N_send_tot)
    (isQueryBoundP_mono_pred_loc (fun q hq => by
      rcases q with _ | ((kq | _) | _)
      · cases hq
      · cases kq <;> simp [kiWrapPred, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
      · cases hq
      · cases hq) hRecv) hStMin
  have hTotB := hEvalBound (Pred := fun q => isGameQuery q = true)
    (fun _ => by simp [isGameQuery]) (fun _ => True) (fun _ _ => trivial) 2
    (fun _ _ _ => by simp [isGameQuery]) b.q_total (min qStart S.N_send_tot)
    (isQueryBoundP_mono_pred_loc (fun q hq => by
      rcases q with _ | ((kq | _) | _)
      · cases hq
      · trivial
      · cases hq
      · cases hq) hTot) hStMin
  have hOnB := hEvalBound (Pred := isKeyIndOnlineQuery)
    (fun _ => by simp [isKeyIndOnlineQuery])
    (fun kq => (match kq with | .roQuery _ => false | _ => true) = true)
    (fun kq h => by cases kq <;> simp [isKeyIndOnlineQuery] at h ⊢) 2
    (fun _ _ _ => by simp [isKeyIndOnlineQuery]) b.q_on (min qStart S.N_send_tot)
    (isQueryBoundP_mono_pred_loc (fun q hq => by
      rcases q with _ | ((kq | _) | _)
      · cases hq
      · cases kq <;> simp [kiWrapPred, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
      · cases hq
      · cases hq) hOn) hStMin
  refine ⟨hRoB.mono (by simp [keyIndReductionBudget]),
    hSendB.mono (by simp), hRecvB.mono (by simp),
    hTotB.mono (by dsimp [keyIndReductionBudget]; omega),
    hOnB.mono (by dsimp [keyIndReductionBudget]; omega)⟩

private theorem natToBits_len_le_loc : ∀ (k v : ℕ), v < 2 ^ k →
    (_root_.MainSecurity.natToBits v).length ≤ k
  | 0, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | 0, _ + 1, h => by simp at h
  | k + 1, 0, _ => by simp [_root_.MainSecurity.natToBits]
  | k + 1, n + 1, h => by
      rw [_root_.MainSecurity.natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      have ih := natToBits_len_le_loc k ((n + 1) / 2) hdiv
      omega

private theorem flatMap_pair_len_loc : ∀ (bs : List Bool),
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    have ih := flatMap_pair_len_loc bs
    omega

private theorem encode_nat_len_loc (v : ℕ) :
    (BitCodec.encode v).length = 2 * (_root_.MainSecurity.natToBits v).length + 2 := by
  change (((_root_.MainSecurity.natToBits v).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_len_loc]
  rfl

private theorem encode_nat_lt16_le_10_loc {v : ℕ} (hv : v < 16) :
    (BitCodec.encode v).length ≤ 10 := by
  rw [encode_nat_len_loc]
  have h := natToBits_len_le_loc 4 v (by omega)
  omega

private theorem encode_fin_le_66_loc {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    (BitCodec.encode i).length ≤ 66 := by
  have hlt : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt hM
  have hbits := natToBits_len_le_loc 32 i.val hlt
  change (BitCodec.encode i.val).length ≤ 66
  rw [encode_nat_len_loc]
  omega

private theorem encode_sessionId_le_loc {S : Setup} (hS : _root_.SignalPqxdh.Security.Abstract.SetupFits32 S)
    (sid : SignalPqxdh.SessionId S) :
    (BitCodec.encode sid).length ≤ 208 := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  cases sid with
  | sendOPK u i =>
    have hu := encode_fin_le_66_loc hId u
    have hi := encode_fin_le_66_loc hSendOpk i
    have ht := encode_nat_lt16_le_10_loc (v := 0) (by omega)
    change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 208
    simp only [List.length_append]; omega
  | sendNoOPK u i =>
    have hu := encode_fin_le_66_loc hId u
    have hi := encode_fin_le_66_loc hSendNoOpk i
    have ht := encode_nat_lt16_le_10_loc (v := 1) (by omega)
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 208
    simp only [List.length_append]; omega
  | recvOPK k j o =>
    have hk := encode_fin_le_66_loc hId k
    have hj := encode_fin_le_66_loc hRecv j
    have ho := encode_fin_le_66_loc hOpk o
    have ht := encode_nat_lt16_le_10_loc (v := 2) (by omega)
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o).length ≤ 208
    simp only [List.length_append]; omega
  | recvNoOPK k j l =>
    have hk := encode_fin_le_66_loc hId k
    have hj := encode_fin_le_66_loc hRecv j
    have hl := encode_fin_le_66_loc hNoOpk l
    have ht := encode_nat_lt16_le_10_loc (v := 3) (by omega)
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l).length ≤ 208
    simp only [List.length_append]; omega

/-- `AllQueriesFit n` on `hndlWrapKindRed (redsHalted ...).kindRed B_A` whenever `B_A` satisfies
`AllBhKiQueriesFit S ℓ n B_A` and `ramWireMin ≤ n`. -/
theorem hndlWrapKindRed_redsHalted_allQueriesFit {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {n : ℕ}
    (hnMin : _root_.SignalPqxdh.Security.Abstract.ramWireMin ≤ n)
    (hS : _root_.SignalPqxdh.Security.Abstract.SetupFits32 S)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitKi : Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit S ℓ n B_A) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    AllQueriesFit n (hndlWrapKindRed R_orig B_A) := by
  intro qDR qInst R_orig
  set b0 := onlineClampedBudget b
  set T := kemFailSessionTracker (ℓ := ℓ) C.F K
  have hEq := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only [qDR, qInst, R_orig] at hEq
  rw [hEq, allQueriesFit_iff_isQueryBoundP_loc]
  let Bad := badSumPred (fun kq : KeyIndQuery S => ¬ (BitCodec.encode kq).length ≤ n)
  let impl := (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
    (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
    P C K).impl
  have hZeroLiftP : ∀ {α : Type} (p : ProbComp α),
      (bhLiftP (G := keyIndSpec S) p).IsQueryBoundP Bad 0 := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure _ => simp [bhLiftP]
    | query_bind u mx ih =>
        have h1 : bhLiftP (G := keyIndSpec S) (liftM (OracleSpec.query u) >>= mx) =
            (bhFwdU u >>= fun v => bhLiftP (mx v)) := by simp [bhLiftP, simulateQ_bind]
        rw [h1]
        change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= fun v => bhLiftP (mx v)).IsQueryBoundP Bad 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl id, fun v => by simpa [Bad, badSumPred] using ih v⟩
  have hTestFit : ∀ sid : SignalPqxdh.SessionId S,
      (BitCodec.encode (KeyIndQuery.testSession sid)).length ≤ n := fun sid => by
    have hsid := encode_sessionId_le_loc hS sid
    have ht := encode_nat_lt16_le_10_loc (v := 8) (by omega)
    have hmin : 218 ≤ _root_.SignalPqxdh.Security.Abstract.ramWireMin := by decide
    change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sid).length ≤ n
    rw [List.length_append]; omega
  have hRevSpkFit : ∀ (u : Fin S.N_id) (j : Fin S.N_recv),
      (BitCodec.encode (KeyIndQuery.revealSpkSk u j)).length ≤ n := fun u j => by
    have hu := encode_fin_le_66_loc hS.1 u
    have hj := encode_fin_le_66_loc hS.2.1 j
    have ht := encode_nat_lt16_le_10_loc (v := 13) (by omega)
    have hmin : 142 ≤ _root_.SignalPqxdh.Security.Abstract.ramWireMin := by decide
    change (BitCodec.encode (13 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ n
    simp only [List.length_append]; omega
  have hLoop : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)),
      Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit S ℓ n oa →
      ((simulateQ impl oa).run σH).IsQueryBoundP Bad 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [simulateQ_pure, StateT.run_pure]
    | query_bind q mx ih =>
        intro σH hFit
        simp only [Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit,
          OracleComp.construct_query_bind] at hFit
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | ((kq | ctl) | ⟨i, sq⟩)
        · change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
              OracleComp (unifSpec + keyIndSpec S) _) >>=
            fun v => (simulateQ impl (mx v)).run σH).IsQueryBoundP Bad 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl id, fun v => by simpa [Bad, badSumPred] using ih v σH (hFit v)⟩
        · have hNotBad : ¬ Bad (.inr kq) := by
            simp only [Bad, badSumPred, not_not]; exact hFit.1
          have hNext : ∀ v, Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit
              S ℓ n (mx v) := hFit.2
          have hStep : (impl (.inr (.inl (.inl kq)))).run σH =
              (bhHndlKindHandleWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
                (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
                P C K σH (bhTargetQenc (.inl (.inl kq))) >>=
                fun rs => pure (bhTargetRdec (.inl (.inl kq)) rs.1, rs.2)) := rfl
          rw [hStep]
          cases kq with
          | revealDhSecrets =>
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              simp only [bind_assoc, pure_bind, bhTargetRdec]
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inl hNotBad, fun kr => by simpa [hNotBad] using ih kr σH (hNext kr)⟩
          | _ =>
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              split_ifs
              · simp only [bind_assoc, pure_bind, bhTargetRdec]
                rw [isQueryBoundP_query_bind_iff]
                exact ⟨Or.inl hNotBad, fun kr => by simpa [hNotBad] using ih kr _ (hNext kr)⟩
              · simp only [pure_bind, bhTargetRdec]
                exact ih .noneResp σH (hNext .noneResp)
        · cases ctl with
          | startDR sid =>
              have hNext : ∀ v, Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit
                  S ℓ n (mx v) := hFit.2
              have hStep : (impl (.inr (.inl (.inr (.startDR sid))))).run σH =
                  (bhHndlKindHandleWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
                    (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
                    P C K σH (bhTargetQenc (.inl (.inr (.startDR sid)))) >>=
                    fun rs => pure (bhTargetRdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) := rfl
              rw [hStep]
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              rcases hguard : (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with _ | ⟨u, j⟩
              · rw [hguard]; simp only [pure_bind, bhTargetRdec]
                exact ih none σH (hNext none)
              · rw [hguard]; simp only [bind_assoc, pure_bind, bhTargetRdec]
                have hnb1 : ¬ Bad (.inr (.testSession sid)) := by
                  simp [Bad, badSumPred, hTestFit sid]
                have hnb2 : ¬ Bad (.inr (.revealSpkSk u j)) := by
                  simp [Bad, badSumPred, hRevSpkFit u j]
                rw [isQueryBoundP_query_bind_iff]
                refine ⟨Or.inl hnb1, fun ts => ?_⟩
                simp only [hnb1, ↓reduceIte]
                cases ts with
                | drKeyResp dk =>
                    simp only [bind_assoc, pure_bind]
                    rw [isQueryBoundP_query_bind_iff]
                    refine ⟨Or.inl hnb2, fun sk => ?_⟩
                    simp only [hnb2, ↓reduceIte]
                    exact isQueryBoundP_zero_bind_support (hZeroLiftP _) fun bv _ => ih _ _ (hNext _)
                | _ =>
                    simp only [pure_bind]
                    exact ih none σH (hNext none)
        · have hNext : ∀ v, Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit
              S ℓ n (mx v) := hFit.2
          have hStep : (impl (.inr (.inr ⟨i, sq⟩))).run σH =
              (bhHndlKindHandleWithHaltedClamped (S := S) (ℓ := ℓ) (min b0.q_total S.N_spk_tot)
                (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT)
                P C K σH (bhTargetQenc (.inr ⟨i, sq⟩)) >>=
                fun rs => pure (bhTargetRdec (.inr ⟨i, sq⟩) rs.1, rs.2)) := rfl
          rw [hStep]
          dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
          simp only [bind_assoc, pure_bind]
          exact isQueryBoundP_zero_bind_support (hZeroLiftP _) fun res _ => ih _ res.2 (hNext _)
  unfold BhShallowRed.eval
  dsimp only [bhHndlKindRedWithHaltedClamped]
  simp only [bind_assoc, pure_bind]
  refine isQueryBoundP_zero_bind_support (hZeroLiftP _) fun drvH _ => ?_
  exact isQueryBoundP_bind_of_zero_right_loc (hLoop B_A drvH hFitKi) fun _ _ => by simp

end HndlWrapKindRed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase
