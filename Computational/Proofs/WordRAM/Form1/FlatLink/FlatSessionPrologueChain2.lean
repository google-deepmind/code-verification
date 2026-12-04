/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import ambCoinEval1, ambCoinEval2, capInrChal appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, AmbEnvLiftSupp, PhaseQSpec, Step1Spec, Step2Spec, ambEval1, ambEval2Shared appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AmbEnv, StageInMode, PassAInMode appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, clsPredOne, clsPredTwoSum appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import simPrimAdv, simPrimCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAmbAdvSem, SessCoinTopSem appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim -- proof-setup: allow-public-import hybChainOfId, hybChainOfSum, hybToMPrimAdv, hybToMPrimCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbPrimWords, guardQWordsMax appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Prefix-Query Preservation & Joint-Coupling Leaf Closers (`FlatSessionPrologueChain2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 2 of the shared tight-relocation Session chain engine:
* `flatHybQWordsMax`, `flatHybPrefPredSum`, `flatHybPrefPredCoin`.
* `flatStep1_prefixQB`, `flatStep2Shared_prefixQB`, `flatCoin1_prefixQB`, `flatCoin2_prefixQB`.
* `flat_mprimOracleLeaf_close`, `flat_mprimCoinLeaf_close` (parameterized by an arbitrary joint
  coupling `J : ProbComp (Y × Ctx)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoVerification.E2E (prefixAdvAvg prefixPrgAvg)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessMPrimOracleAdvRAMWithin
  SessMPrimPrgAdvRAMWithin mprimAnsBudget sessionCostSum sessionIOBound simMPrimAdv simMPrimCoin)
open CryptoVerification.E2E.RAM (SessPrimArgs sessionWireMin)
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum eqOnAnsAt evalRAMPhase restrictAnsAt specAnsAt stepFuel)
open SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  deqOnAnsAt_prefixAdvAvg_of_joint simMPrimAdv_eq_simPrimAdv)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (deq_bind_of_joint)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop ambCoinStage1Loop capInrChal
  coinTopEnv_l3 isQueryBoundP_mono_pred isQueryBoundP_restrictAnsAt targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec Step1Spec
  Step2Spec ambEnvLiftSupp_l3Adv ambEnvLiftSupp_l3Coin ambEval1 ambEval2Shared ambHandleLoop
  ambPostCont ambStage1LoopShared ambStage2Cont shortAnsAt_of_pair_encode_append
  support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode ambEnv_l3Adv
  ambEnv_l3Coin)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode clsPredOne clsPredTwoSum)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv liftPrimInrCoin
  simPrimAdv simPrimCoin)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAmbAdvSem SessCoinTopSem
  sessAmbAdvSem_l3Adv sessCoinTopSem_l3)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybBase HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget shortAnsAt_hybBase_iff)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim (hybChainOfId hybChainOfSum
  hybToMPrimAdv hybToMPrimCoin
  simMPrimAdv_hybToMPrimAdv simMPrimCoin_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (isQueryBoundP_simPrimAdv_inr)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords guardQWordsMax)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget mprim_shortAnsAt_allCap sessPrimAllCapBudget
  sessPrimImpl_shortAnsAt_allCapBudget simMPrimAdv_eqOnAnsAt_of_allCap
  simMPrimCoin_eq_of_eqOnAnsAt_allCap)

/-! ## §2. Prefix-Query Preservation & Joint-Coupling Leaf Closers -/

section PrefixQBAndJointClosers

/-- Hybrid chain-only word cap `guardQWordsMax ℓ qep qInst n - 1`. -/
@[expose] def flatHybQWordsMax (ℓ qep qInst n : ℕ) : ℕ :=
  guardQWordsMax ℓ qep qInst n - 1

theorem flatHybQWordsMax_add_one (ℓ qep qInst n : ℕ) :
    flatHybQWordsMax ℓ qep qInst n + 1 = guardQWordsMax ℓ qep qInst n := by
  unfold flatHybQWordsMax guardQWordsMax
  omega

theorem flatHybQWordsMax_phase_le {ℓ qep q qInst n c_map qF n_red : ℕ}
    (hqInst : q ≤ qInst) (hc : c_map ≤ sessionCostSum ℓ qep qInst)
    (hqF : qF ≤ q + 2) (hnR : n_red ≤ sessionIOBound ℓ qep n) :
    258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ flatHybQWordsMax ℓ qep qInst n := by
  have hMul : (qF + 1) * (n_red + 1) ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hPos : 3 ≤ (qInst + 3) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul (by omega : 3 ≤ qInst + 3) (by omega : 1 ≤ sessionIOBound ℓ qep n + 1)
  unfold flatHybQWordsMax guardQWordsMax
  generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
  generalize (qF + 1) * (n_red + 1) = P1 at hMul ⊢
  generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = P2 at hMul hPos ⊢
  clear * - hc hMul hPos
  omega

theorem flatHybAdv_liftSupp {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftSupp (hybAmbEnv_adv w ℓ Pt W_leaf bChal) :=
  ambEnvLiftSupp_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal

theorem flatHybCoin_liftSupp {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) :
    AmbEnvLiftSupp (hybCoinTopEnv w ℓ Pt).AE :=
  ambEnvLiftSupp_l3Coin (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

private def flatHybBaseImpl {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybBase (w - 1) ℓ Pt) ProbComp
  | ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | ⟨.inr spq⟩ =>
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq

private theorem flatHybBaseImpl_short {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ∀ bq a, a ∈ support (flatHybBaseImpl (w := w) MP bq) →
      ShortAnsAt (HybBase (w - 1) ℓ Pt) (hybBaseBudget ℓ) bq a := by
  intro ⟨mpq⟩ a ha
  have hMp := mprim_shortAnsAt_allCap hPt MP hP hSpqr mpq a (by
    rcases mpq with pq₀ | spq <;> exact ha)
  exact (shortAnsAt_hybBase_iff mpq a).2
    (le_trans hMp (Nat.add_le_add_left (mprimAllCapBudget_le_mprimAnsBudget ℓ mpq) _))

theorem flatHybAdv_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    SessAmbAdvSem (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessAmbAdvSem_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal
    (flatHybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)
  unfold hybAmbEnv_adv hybS0CapBudget
  convert h using 1
  funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl

theorem flatHybCoin_sem {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    SessCoinTopSem (hybCoinTopEnv w ℓ Pt)
      (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
      (hybImpl (w := w) MP) := by
  have h := sessCoinTopSem_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)
    (flatHybBaseImpl (w := w) MP)
    (SessPrimArgs.mk MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam).impl
    (flatHybBaseImpl_short hPt MP hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)
  unfold hybCoinTopEnv hybS0CapBudget
  convert h using 1
  funext q; rcases q with ⟨_ | _⟩ | _ <;> rfl

theorem isQueryBoundP_qbind_c {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : spec.Domain) (mx : spec.Range q → OracleComp spec α)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx) P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ a, IsQueryBoundP (mx a) P (if P q then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P q mx n

theorem isQueryBoundP_bind_zero_left_c {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Prop} [DecidablePred P]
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

private theorem isQueryBoundP_bind_pure_eq_c {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {n : ℕ} (f : α → β)
    (hm : IsQueryBoundP m P n) :
    IsQueryBoundP (m >>= fun a => pure (f a)) P n := by
  induction m using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hm
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨hm.1, fun r => ih r (hm.2 r)⟩

/-- Predicate matching prefix (`HybBase`) queries in `unifSpec + (HybS0 w ℓ Pt + G)`. -/
@[expose] def flatHybPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG) :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
    match d with | .inl (.inl _) => true | _ => false) q = true

/-- Predicate matching prefix (`HybBase`) queries in `unifSpec + HybS0 w ℓ Pt`. -/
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
    {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        (simulateQ (liftPrimInrAdv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W) X))
      (flatHybPrefPredSum w ℓ Pt W) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | (spq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun r => by
          simpa [flatHybPrefPredSum, liftPred] using ih r⟩
      all_goals
        simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_c]
        exact ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun a => by
          simpa [flatHybPrefPredSum, liftPred] using ih a.1⟩

theorem isQueryBoundP_flatHybLiftComp_adv_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW₀ ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW₀) (W : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bChal : W_leaf.Domain → ℕ) (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybAmbEnv_adv w ℓ Pt W_leaf bChal).liftComp W X))
      (flatHybPrefPredSum w ℓ Pt W) 0 :=
  isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X

theorem isQueryBoundP_flatHybLiftComp_coin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybCoinTopEnv w ℓ Pt).AE.liftComp W X))
      (flatHybPrefPredSum w ℓ Pt W) 0 :=
  isQueryBoundP_liftPrimInrAdv_pref_zero W ansW X

private theorem isQueryBoundP_flatHybLiftCoin_pref_zero {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X))
      (flatHybPrefPredCoin w ℓ Pt) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [hybCoinTopEnv, coinTopEnv_l3]
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt]
        rw [isQueryBoundP_qbind_c]
        refine ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]), fun r => ?_⟩
        simp only [flatHybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih r
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rw [isQueryBoundP_qbind_c]
        refine ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]), fun a => ?_⟩
        simp only [flatHybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih a.1

private theorem support_restrictAnsAt_liftCoin_hyb_c {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
      ((hybCoinTopEnv w ℓ Pt).liftCoin X))) :
    a ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure b => simpa [hybCoinTopEnv, coinTopEnv_l3] using ha
  | query_bind q mx ih =>
      rcases q with u | spq
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin,
          restrictAnsAt, mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨r, hr, hmx⟩
        exact ⟨r, hr, ih r hmx⟩
      · simp only [hybCoinTopEnv, coinTopEnv_l3, simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          mem_support_bind_iff] at ha ⊢
        rcases ha with ⟨sub, _, hmx⟩
        have hSh : ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) spq sub.1 :=
          (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
            (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) spq sub.1).1 sub.2
        exact ⟨⟨sub.1, hSh⟩, by simp, ih sub.1 hmx⟩

section LoopHelpers

variable {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}

private theorem prefixQB_gq_next {q_rem : ℕ} {gq : G_in.Domain}
    {mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool}
    (hP : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
        (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx))
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    {ans : G_in.Range gq} (hShAns : ShortAnsAt G_in ansG_in gq ans) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx ans))
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP
  rw [isQueryBoundP_qbind_c] at hP
  have hNext := hP.2 ⟨ans, (shortAnsAt_sum_inr_iff _ _ (hybS0CapBudget w ℓ) ansG_in gq _).2 hShAns⟩
  simpa only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] using hNext

private theorem prefixQB_advLoop {ιW : Type} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_out : G_out.Domain → ℕ} {St Out : Type}
    (P_st : St → Prop)
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) Out)
    (hPure : ∀ b st, P_st st →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F (pure b) st))
        (flatHybPrefPredSum w ℓ Pt G_out) 0)
    (hUnif : ∀ u mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inl u)) >>= mx) st =
        liftM ((unifSpec + (HybS0 w ℓ Pt + G_out)).query (.inl u)) >>= fun r => F (mx r) st)
    (hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inl hq))) >>= mx) st =
        liftM ((unifSpec + (HybS0 w ℓ Pt + G_out)).query (.inr (.inl hq))) >>= fun a => F (mx a) st)
    (hGame : ∀ (gq : G_in.Domain) mx (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn
        (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
          (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx))
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      (∀ a q' st', P_st st' →
        AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a) →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a))
          (flatHybPrefPredSum w ℓ Pt G_in) q' →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F (mx a) st'))
          (flatHybPrefPredSum w ℓ Pt G_out) q') →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
          (F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) st))
        (flatHybPrefPredSum w ℓ Pt G_out) q_rem) :
    ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F oa st))
        (flatHybPrefPredSum w ℓ Pt G_out) q_rem := by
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
        refine ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun r => ?_⟩
        simp only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]
        exact ih r q_rem st hSt (hSh r) (by simpa [flatHybPrefPredSum, liftPred] using hP.2 r)
      · rw [hHyb (.inl hmpq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inr (hP.1.resolve_left (by simp [flatHybPrefPredSum, liftPred])), fun a => ?_⟩
        simp only [flatHybPrefPredSum, liftPred, ↓reduceIte]
        have hS := (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2
        have hNext := hP.2 ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 hS⟩
        simp only [flatHybPrefPredSum, liftPred, ↓reduceIte] at hNext
        exact ih a.1 (q_rem - 1) st hSt (hSh a.1 hS) hNext
      · rw [hHyb (.inr spq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inl (by simp [flatHybPrefPredSum, liftPred]), fun a => ?_⟩
        simp only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte]
        have hS := (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2
        have hNext := hP.2 ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 hS⟩
        simp only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
        exact ih a.1 q_rem st hSt (hSh a.1 hS) hNext
      · exact hGame gq mx q_rem st hSt hSh hP ih

private theorem prefixQB_coinLoop {St Out : Type}
    (P_st : St → Prop)
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + HybS0 w ℓ Pt) Out)
    (hPure : ∀ b st, P_st st →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F (pure b) st))
        (flatHybPrefPredCoin w ℓ Pt) 0)
    (hUnif : ∀ u mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inl u)) >>= mx) st =
        liftM ((unifSpec + HybS0 w ℓ Pt).query (.inl u)) >>= fun r => F (mx r) st)
    (hHyb : ∀ (hq : (HybS0 w ℓ Pt).Domain) mx st,
      F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inl hq))) >>= mx) st =
        liftM ((unifSpec + HybS0 w ℓ Pt).query (.inr hq)) >>= fun a => F (mx a) st)
    (hGame : ∀ (gq : G_in.Domain) mx (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn
        (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in))
          (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx))
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      (∀ a q' st', P_st st' →
        AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a) →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a))
          (flatHybPrefPredSum w ℓ Pt G_in) q' →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F (mx a) st'))
          (flatHybPrefPredCoin w ℓ Pt) q') →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (F (liftM ((unifSpec + (HybS0 w ℓ Pt + G_in)).query (.inr (.inr gq))) >>= mx) st))
        (flatHybPrefPredCoin w ℓ Pt) q_rem) :
    ∀ (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem : ℕ) (st : St),
      P_st st →
      AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
        (flatHybPrefPredSum w ℓ Pt G_in) q_rem →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F oa st))
        (flatHybPrefPredCoin w ℓ Pt) q_rem := by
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
        refine ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]), fun r => ?_⟩
        simp only [flatHybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]
        exact ih r q_rem st hSt (hSh r) (by simpa [flatHybPrefPredSum, liftPred] using hP.2 r)
      · rw [hHyb (.inl hmpq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inr (hP.1.resolve_left (by simp [flatHybPrefPredSum, liftPred])), fun a => ?_⟩
        simp only [flatHybPrefPredCoin, liftPred, ↓reduceIte]
        have hNext := hP.2 ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 a.2⟩
        simp only [flatHybPrefPredSum, liftPred, ↓reduceIte] at hNext
        exact ih a.1 (q_rem - 1) st hSt (hSh a.1 a.2) hNext
      · rw [hHyb (.inr spq)]
        simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP ⊢
        rw [isQueryBoundP_qbind_c] at hP ⊢
        refine ⟨Or.inl (by simp [flatHybPrefPredCoin, liftPred]), fun a => ?_⟩
        simp only [flatHybPrefPredCoin, liftPred, Bool.false_eq_true, ↓reduceIte]
        have hNext := hP.2 ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 a.2⟩
        simp only [flatHybPrefPredSum, liftPred, Bool.false_eq_true, ↓reduceIte] at hNext
        exact ih a.1 q_rem st hSt (hSh a.1 a.2) hNext
      · exact hGame gq mx q_rem st hSt hSh hP ih

private theorem prefixQB_ambHandleLoop {ιW ιOut : Type}
    {G_out : OracleSpec.{0, 0} ιW} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW')
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (flatHybPrefPredSum w ℓ Pt W) 0)
    {ansG_out : G_out.Domain → ℕ} {r : ℕ}
    {handleP : _root_.MainSecurity.RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {Out : Type} {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) Out}
    {Inv : ℕ → RAMSnapshot r → Prop}
    (hFinP : ∀ snap b,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (cont (b, snap)))
        (flatHybPrefPredSum w ℓ Pt G_out) 0)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansG_out))
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
          handleP (tStep gq) snap (game.encQ gq))) →
      p.1.length ≤ ansG_in gq ∧
      BitCodec.encode (⟨gq, game.decR gq p.1⟩ : Σ q', G_in.Range q') =
        BitCodec.encode gq ++ p.1 ∧
      Inv fuel' p.2)
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
    (snap : RAMSnapshot r)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hP : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    (hInv : Inv fuel snap) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut oa fuel snap >>= cont))
      (flatHybPrefPredSum w ℓ Pt G_out) q_rem :=
  prefixQB_advLoop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) (ansG_out := ansG_out)
    (fun st : ℕ × RAMSnapshot r => Inv st.1 st.2)
    (fun oa' st => ambHandleLoop AE.liftComp w RAMMacros.none handleP tStep game cAOut oa' st.1 st.2 >>= cont)
    (fun b st _ => by simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinP st.2 b)
    (fun _ _ _ => by simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun hq _ _ => by rcases hq with _ | _ <;> simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q' st hSt hSh' hP' ih => by
      rcases st with ⟨fuel, snap⟩
      cases fuel with
      | zero =>
          simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
          exact isQueryBoundP_mono_nat (hFinP snap cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]
          rw [simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p hp => ?_
          obtain ⟨hLen, hSig, hInv'⟩ := hStep fuel' snap hSt gq hqP hgqFit p (hLiftSupp.1 _ hp)
          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
          exact ih _ q' (fuel', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns))
    oa q_rem (fuel, snap) hInv hSh hP

private theorem prefixQB_ambCoinHandleLoop {r : ℕ}
    {handleP : _root_.MainSecurity.RAMProgram r} {tStep : G_in.Domain → ℕ}
    {game : _root_.MainSecurity.GameWireCodec G_in} {cAOut : _root_.MainSecurity.WireCodec Bool}
    {Out : Type} {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + HybS0 w ℓ Pt) Out}
    {Inv : ℕ → RAMSnapshot r → Prop}
    (hFinP : ∀ snap b,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (cont (b, snap)))
        (flatHybPrefPredCoin w ℓ Pt) 0)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq : G_in.Domain, qPredIn gq →
      (BitCodec.encode gq).length ≤ n_in → ∀ p,
      p ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ))
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          handleP (tStep gq) snap (game.encQ gq))) →
      p.1.length ≤ ansG_in gq ∧
      BitCodec.encode (⟨gq, game.decR gq p.1⟩ : Σ q', G_in.Range q') =
        BitCodec.encode gq ++ p.1 ∧
      Inv fuel' p.2)
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem fuel : ℕ)
    (snap : RAMSnapshot r)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hP : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa)
      (flatHybPrefPredSum w ℓ Pt G_in) q_rem)
    (hInv : Inv fuel snap) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinHandleLoop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none handleP tStep game
          cAOut oa fuel snap >>= cont))
      (flatHybPrefPredCoin w ℓ Pt) q_rem :=
  prefixQB_coinLoop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn)
    (fun st : ℕ × RAMSnapshot r => Inv st.1 st.2)
    (fun oa' st => ambCoinHandleLoop (hybCoinTopEnv w ℓ Pt).liftCoin w RAMMacros.none handleP
      tStep game cAOut oa' st.1 st.2 >>= cont)
    (fun b st _ => by simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinP st.2 b)
    (fun _ _ _ => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun hq _ _ => by rcases hq with _ | _ <;> simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q' st hSt hSh' hP' ih => by
      rcases st with ⟨fuel, snap⟩
      cases fuel with
      | zero =>
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
          exact isQueryBoundP_mono_nat (hFinP snap cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]
          rw [simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p hp => ?_
          obtain ⟨hLen, hSig, hInv'⟩ := hStep fuel' snap hSt gq hqP hgqFit p (support_restrictAnsAt_liftCoin_hyb_c _ hp)
          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
          exact ih _ q' (fuel', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns))
    oa q_rem (fuel, snap) hInv hSh hP

end LoopHelpers

theorem flatStep1_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW')
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (flatHybPrefPredSum w ℓ Pt W) 0)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {q_sub : ℕ}
    (hSubPref : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a))
        (flatHybPrefPredSum w ℓ Pt G_in) q_sub)
    (x_out : outIn) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (flatHybPrefPredSum w ℓ Pt G_out) q_sub := by
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  dsimp only [ambEval1]; rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hLiftSupp.1 _ hp₀)
  exact prefixQB_ambHandleLoop hLiftSupp hLiftZero
    (fun snap b => by
      rw [simulateQ_bind]
      exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
        (hLiftZero G_out ansG_out _))
    (fun fuel' snap hInv gq hqP hgqFit p hp =>
      support_restrictAnsAt_evalRAMPhase_of_halts (S.hStep fuel' snap hInv gq hqP hgqFit).1 p hp)
    _ q_sub qFuel p₀.2 (sub.hShort _) (hSubPref _) hInv₀

theorem flatStep2Shared_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLiftZero : ∀ {ιW' : Type} (W : OracleSpec.{0, 0} ιW')
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X))
        (flatHybPrefPredSum w ℓ Pt W) 0)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt + G_out) (sessPrimSpec ℓ Pt + G_out)
      T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    {q_sub : ℕ}
    (hSubPref : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a))
        (flatHybPrefPredSum w ℓ Pt G_in) q_sub)
    (x_out : outIn) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (flatHybPrefPredSum w ℓ Pt G_out) q_sub := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)))
        (flatHybPrefPredSum w ℓ Pt G_out) 0 := fun snap b => by
    dsimp only [ambPostCont]; rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (hLiftZero G_out ansG_out _)
  have hCDP : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
              R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (fuel, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (flatHybPrefPredSum w ℓ Pt G_out) 0 := fun fuel snap b => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p _ => ?_
    simpa only [pure_bind, ambStage2Cont] using hFinP p.2 b
  let InvPost' (fuel : ℕ) (snap : RAMSnapshot R.r) : Prop := ∃ fi, fuel ≤ fi ∧ InvPost fi snap
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  dsimp only [ambEval2Shared]; rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hLiftSupp.1 _ hp₀)
  exact prefixQB_advLoop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn) (ansG_out := ansG_out)
    (fun st : ℕ × RAMSnapshot R.r => st.1 ≤ qFuel ∧ InvPre st.1 st.2)
    (fun oa' st => ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' st.1 st.2 >>=
      fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2)
    (fun b st _ => by simp only [ambStage1LoopShared, OracleComp.construct_pure]; exact hCDP st.1 st.2 b)
    (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun hq _ _ => by rcases hq with _ | _ <;> simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q' st hSt hSh' hP' ih => by
      rcases st with ⟨fuel, snap⟩; obtain ⟨hFuelLe, hInv⟩ := hSt
      cases fuel with
      | zero =>
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind]
          exact isQueryBoundP_mono_nat (hCDP 0 snap ws.cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          obtain ⟨hHPr, _, _⟩ := S.hPre fuel' snap hInv gq hqP hgqFit
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
          rw [simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p hp => ?_
          have hPPost := support_restrictAnsAt_evalRAMPhase_of_halts hHPr p (hLiftSupp.1 _ hp)
          cases hOut : p.1 with
          | nil =>
              simp only [hOut] at hPPost; obtain ⟨hLen, hSig, hInv'⟩ := hPPost
              have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
              exact ih _ q' (fuel', p.2) ⟨Nat.le_of_succ_le hFuelLe, hInv'⟩ (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
          | cons b rest =>
              simp only [hOut] at hPPost
              cases b with
              | false =>
                  obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  exact ih _ q' (fuel', p.2) ⟨Nat.le_of_succ_le hFuelLe, hInv'⟩ (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
              | true =>
                  obtain ⟨hHRes, _, _⟩ := hPPost
                  simp only [pure_bind, ambStage2Cont]; rw [simulateQ_bind]
                  refine isQueryBoundP_bind_zero_left_c (hLiftZero G_out ansG_out _) fun p₂ hp₂ => ?_
                  obtain ⟨hLen2, hSig2, hInvPost⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes p₂ (hLiftSupp.1 _ hp₂)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen2 hSig2
                  exact prefixQB_ambHandleLoop (Inv := InvPost') hLiftSupp hLiftZero hFinP
                    (fun f' s ⟨fi, hLe, hI⟩ gq' hqP' hgqFit' p₃ hp₃ => by
                      cases fi with
                      | zero => omega
                      | succ fi' =>
                          obtain ⟨h1, h2, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
                            (S.hPost fi' s hI gq' hqP' hgqFit').1 p₃ hp₃
                          exact ⟨h1, h2, fi', Nat.le_of_succ_le_succ hLe, h3⟩)
                    (mx _) q' fuel' p₂.2 (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
                    ⟨qFuel, Nat.le_of_succ_le hFuelLe, hInvPost⟩)
    _ q_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩ (sub.hShort _) (hSubPref _)

theorem flatCoin1_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (o : Ctx) {q_sub : ℕ}
    (hSubPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ()))
      (flatHybPrefPredSum w ℓ Pt G_in) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel))
      (flatHybPrefPredCoin w ℓ Pt) q_sub := by
  obtain ⟨hHI, _, _⟩ := S.hInit o rc
  dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p₀ hp₀ => ?_
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb_c _ hp₀)
  exact prefixQB_ambCoinHandleLoop
    (fun snap b => by
      rw [simulateQ_bind]
      exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
        (isQueryBoundP_flatHybLiftCoin_pref_zero _))
    (fun fuel' snap hInv gq hqP hgqFit p hp =>
      support_restrictAnsAt_evalRAMPhase_of_halts (S.hStep o fuel' snap hInv gq hgqFit hqP).1 p hp)
    _ q_sub qFuel p₀.2 ((sub o).hShort ()) hSubPref hInv₀

theorem flatCoin2_prefixQB {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (o : Ctx) {q_sub : ℕ}
    (hSubPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ()))
      (flatHybPrefPredSum w ℓ Pt G_in) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel₁ qFuel₂))
      (flatHybPrefPredCoin w ℓ Pt) q_sub := by
  let CE := hybCoinTopEnv w ℓ Pt
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            snap (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (flatHybPrefPredCoin w ℓ Pt) 0 := fun snap b => by
    rw [simulateQ_bind]
    exact isQueryBoundP_bind_pure_eq_c (fun p : List Bool × RAMSnapshot R.r => ws.cOut.decodeOut p.1)
      (isQueryBoundP_flatHybLiftCoin_pref_zero _)
  have hCDP : ∀ (snap : RAMSnapshot R.r) (b : Bool),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.chDoneP R.tCD
              snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (flatHybPrefPredCoin w ℓ Pt) 0 := fun snap b => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p _ => ?_
    simpa only [pure_bind, ambCoinEval2Cont] using hFinP p.2 b
  obtain ⟨hHI, _, _⟩ := S.hInit o rc
  dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p₀ hp₀ => ?_
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb_c _ hp₀)
  exact prefixQB_coinLoop (ansG_in := ansG_in) (n_in := n_in) (qPredIn := qPredIn)
    (fun st : ℕ × RAMSnapshot R.r => InvPre o st.1 st.2)
    (fun oa' st => ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' st.1 st.2 >>=
      ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂)
    (fun b st _ => by simp only [ambCoinStage1Loop, OracleComp.construct_pure]; exact hCDP st.2 b)
    (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun hq _ _ => by rcases hq with _ | _ <;> simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q' st hSt hSh' hP' ih => by
      rcases st with ⟨fuel₁, snap⟩
      cases fuel₁ with
      | zero =>
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]
          exact isQueryBoundP_mono_nat (hCDP snap ws.cAOut.defaultVal) (Nat.zero_le _)
      | succ fuel₁' =>
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh'
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh'
          obtain ⟨hHPr, _, _⟩ := S.hPre o fuel₁' snap hSt gq hgqFit hqP
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
          rw [simulateQ_bind]
          refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p hp => ?_
          have hPPost := support_restrictAnsAt_evalRAMPhase_of_halts hHPr p
            (support_restrictAnsAt_liftCoin_hyb_c _ hp)
          cases hOut : p.1 with
          | nil =>
              simp only [hOut] at hPPost; obtain ⟨hLen, hSig, hInv'⟩ := hPPost
              have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
              exact ih _ q' (fuel₁', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
          | cons b rest =>
              simp only [hOut] at hPPost
              cases b with
              | false =>
                  obtain ⟨hLen, hSig, hInv'⟩ := hPPost
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  exact ih _ q' (fuel₁', p.2) hInv' (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns)
              | true =>
                  obtain ⟨hHRes, _, _⟩ := hPPost
                  simp only [pure_bind, ambCoinEval2Cont]; rw [simulateQ_bind]
                  refine isQueryBoundP_bind_zero_left_c (isQueryBoundP_flatHybLiftCoin_pref_zero _) fun p₂ hp₂ => ?_
                  obtain ⟨hLen2, hSig2, hInvPost⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHRes p₂ (support_restrictAnsAt_liftCoin_hyb_c _ hp₂)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen2 hSig2
                  exact prefixQB_ambCoinHandleLoop hFinP
                    (fun fuel₂' snap₂ hInv₂ gq₂ hqP₂ hgqFit₂ p₃ hp₃ =>
                      support_restrictAnsAt_evalRAMPhase_of_halts (S.hPost o fuel₂' snap₂ hInv₂ gq₂ hgqFit₂ hqP₂).1 p₃ hp₃)
                    (mx _) q' qFuel₂ p₂.2 (hShNext _ hShAns) (prefixQB_gq_next hP' hShAns) hInvPost)
    _ q_sub (qFuel₁, p₀.2) hInv₀ ((sub o).hShort ()) hSubPref

theorem isQueryBoundP_cls0_of_pref_and_chain_adv_flat {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qPref qChain wEx : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) α}
    (hPref : IsQueryBoundP t (flatHybPrefPredSum w ℓ Pt W_leaf) qPref)
    (hChain : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred (clsPredTwoSum 0) q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      rcases q with u | ((hmpq | spq) | wq)
      · refine ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
        exact ih v (by simpa [flatHybPrefPredSum, liftPred] using hPref.2 v) (hChain v)
      · have hPos : 0 < qPref := hPref.1.resolve_left (by simp [flatHybPrefPredSum, liftPred])
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        simp only [liftPred, clsPredTwoSum]
        rw [show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
        exact ih a (by simpa [flatHybPrefPredSum, liftPred] using hPref.2 a) (hChain a)
      · obtain ⟨hq0, _, _, hCont⟩ := hChain
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        simp only [liftPred, clsPredTwoSum]
        rw [show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
        exact ih a (by simpa [flatHybPrefPredSum, liftPred] using hPref.2 a) (hCont a)
      · refine ⟨Or.inl (by simp [liftPred, clsPredTwoSum]), fun a => ?_⟩
        simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte]
        exact ih a (by simpa [flatHybPrefPredSum, liftPred] using hPref.2 a) (hChain a)

theorem isQueryBoundP_cls0_of_pref_and_chain_coin_flat {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qPref qChain wEx : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hPref : IsQueryBoundP t (flatHybPrefPredCoin w ℓ Pt) qPref)
    (hChain : AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t qChain wEx) :
    IsQueryBoundP t (fun q => liftPred (clsPredOne 0) q = true) (qPref + qChain) := by
  induction t using OracleComp.inductionOn generalizing qPref qChain wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hPref ⊢
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at hChain
      rcases q with u | (hmpq | spq)
      · refine ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
        exact ih v (by simpa [flatHybPrefPredCoin, liftPred] using hPref.2 v) (hChain v)
      · have hPos : 0 < qPref := hPref.1.resolve_left (by simp [flatHybPrefPredCoin, liftPred])
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        simp only [liftPred, clsPredOne]
        rw [show qPref + qChain - 1 = (qPref - 1) + qChain by omega]
        exact ih a (by simpa [flatHybPrefPredCoin, liftPred] using hPref.2 a) (hChain a)
      · obtain ⟨hq0, _, _, hCont⟩ := hChain
        refine ⟨Or.inr (by omega), fun a => ?_⟩
        simp only [liftPred, clsPredOne]
        rw [show qPref + qChain - 1 = qPref + (qChain - 1) by omega]
        exact ih a (by simpa [flatHybPrefPredCoin, liftPred] using hPref.2 a) (hCont a)

/-- Joint-coupling oracle-leaf closer: converts `hybGuardCloseAdvSub` output into
`SessMPrimOracleAdvRAMWithin` + `deqOnAnsAt bChal (prefixAdvAvg oa_ram D_ram) B_ram`. -/
theorem flat_mprimOracleLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_chal q_chal_max q_prim c_H : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type}
    {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx}
    (J : ProbComp (Y × Ctx)) (hJ1 : Prod.fst <$> J =ᵈ oa_ram) (hJ2 : Prod.snd <$> J =ᵈ oa_ctx)
    {prolComp : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Ctx}
    (hProlSim : simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) prolComp =
      (liftM oa_ctx : OracleComp (unifSpec + W_leaf) Ctx))
    {G_ctx : Ctx → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool}
    {D_ram : Y → OracleComp (unifSpec + W_leaf) Bool}
    (hLeafEq : ∀ p ∈ support J,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx p.2))
        (D_ram p.1))
    {g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool}
    (hQChal : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal)
    (hQPrim : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) T_linked (q_chal + q_prim) D_linked g')
    (hEqG : eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (g' ()) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (prolComp >>= G_ctx)))
    (hqChalMax : q_chal ≤ q_chal_max)
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram ∧
      deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram) B_ram := by
  let B_ram := simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (g' ())
  have hQChal' : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal_max :=
    isQueryBoundP_mono_nat hQChal hqChalMax
  have hQPrim' : IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) c_H :=
    isQueryBoundP_mono_nat hQPrim hQ
  have hQB_B : IsQueryBoundP B_ram (fun q => q matches .inr _) q_chal_max := by
    dsimp only [B_ram]
    rw [simMPrimAdv_eq_simPrimAdv]
    refine isQueryBoundP_mono_pred
      (isQueryBoundP_simPrimAdv_inr
        (fun q : (MPrimGA ℓ Pt).Domain =>
          match q with
          | .inl p => primImpl MP.P p
          | .inr p => sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
              MP.sP.decT MP.sP.lam p)
        (isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl))
      (by rintro (_ | _) h <;> simp at h ⊢) le_rfl
  have hWithin : SessMPrimOracleAdvRAMWithin ℓ Pt W_leaf bChal MP w T_H D_H q_chal_max c_H B_ram :=
    ⟨g',
      isQueryBoundP_mono_pred hQChal' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      isQueryBoundP_mono_pred hQPrim' (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
      targetRAMWithin_mono hTgt hT (Nat.add_le_add hqChalMax hQ) hD, rfl⟩
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal B_ram
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) := by
    have h1 := simMPrimAdv_eqOnAnsAt_of_allCap hPt MP hP hSpqr W_leaf bChal hEqG
    rw [simMPrimAdv_hybToMPrimAdv w ℓ MP W_leaf] at h1
    simpa only [B_ram, prefixAdvAvg, simulateQ_bind, hProlSim] using h1
  have hDeqAvg : deqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg oa_ram D_ram)
      (prefixAdvAvg oa_ctx fun o =>
        simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) (G_ctx o)) :=
    deqOnAnsAt_prefixAdvAvg_of_joint J hJ1 hJ2 D_ram _ fun p hp =>
      (deqOnAnsAt.of_eqOnAnsAt (hLeafEq p hp)).symm
  exact ⟨B_ram, hQB_B, hWithin, hDeqAvg.trans (deqOnAnsAt.of_eqOnAnsAt hEqB).symm⟩

/-- Joint-coupling PRG coin-leaf closer: converts `hybGuardCloseCoin{1,2}Tight` output into
`SessMPrimPrgAdvRAMWithin` + `prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc`. -/
theorem flat_mprimCoinLeaf_close {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w T_linked T_H D_linked D_H q_prim c_H : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {Y Ctx : Type}
    {oa_ram : ProbComp Y} {oa_ctx : ProbComp Ctx}
    (J : ProbComp (Y × Ctx)) (hJ1 : Prod.fst <$> J =ᵈ oa_ram) (hJ2 : Prod.snd <$> J =ᵈ oa_ctx)
    {prolComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Ctx}
    (hProlSim : ∀ rc, simulateQ (simPrimCoin (hybImpl (w := w) MP)) (prolComp rc) = oa_ctx)
    {G_coin : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool}
    {D_ram : Y → PRGAdversary (BitVec 256 × BitVec 256)}
    (hCoinEq : ∀ p ∈ support J, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin p.2 rc) = D_ram p.1 rc)
    {g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool}
    (hQPrim : ∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim)
    (hTgt : TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ)
      T_linked q_prim D_linked g')
    (hEqG : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)
        (g' rc) (simulateQ (hybToMPrimCoin w ℓ Pt) (prolComp rc >>= fun o => G_coin o rc)))
    (hT : T_linked ≤ T_H) (hQ : q_prim ≤ c_H) (hD : D_linked ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram D_ram rc =ᵈ B_ram rc := by
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simMPrimCoin ℓ Pt MP) (g' rc)
  have hWithin : SessMPrimPrgAdvRAMWithin ℓ Pt MP w T_H D_H c_H B_ram :=
    ⟨g', fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ,
      targetRAMWithin_mono hTgt hT hQ hD, fun _ _ => rfl⟩
  refine ⟨B_ram, hWithin, fun rc hrc => ?_⟩
  have hEqCoin : B_ram rc =
      (oa_ctx >>= fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) := by
    have h1 := simMPrimCoin_eq_of_eqOnAnsAt_allCap hPt MP hP hSpqr (hEqG rc hrc)
    rw [simMPrimCoin_hybToMPrimCoin w ℓ MP, simulateQ_bind, hProlSim rc] at h1
    exact h1
  rw [hEqCoin]
  exact deq_bind_of_joint J hJ1 hJ2 (fun y => D_ram y rc)
    (fun o => simulateQ (simPrimCoin (hybImpl (w := w) MP)) (G_coin o rc)) fun p hp =>
      by rw [hCoinEq p hp rc]

end PrefixQBAndJointClosers


end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2
