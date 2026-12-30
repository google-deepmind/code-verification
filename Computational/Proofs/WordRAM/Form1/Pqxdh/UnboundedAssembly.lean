/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind  -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Form-1 PQXDH transducer certificates & milestones for the abstract word-RAM headlines (`UnboundedAssembly`)

Untrusted, proofs only. Prepares the Form-1 PQXDH intermediate milestone consumed by
`Pqxdh/AbstractBridge.lean` (`pqxdhKeyIndAbstractδ_of_form1`, `pqxdhAuth1KeyAbstractδ_of_form1`,
`pqxdhCorrectAndSecureAbstractδ_of_form1`), strengthening the transducer certificate so every link
and compilation obligation is provably satisfiable against `HeadlineAbstract`:

1. **Parameterized advice cap (`256 * R.descBits ≤ D_red`) on `RAMWordWindow w` (`64 ≤ w ≤ 192`):**
   carries SC1's `256×` bank-relocation description factor so
   `pqxdhDescH D_red D_A = ramLinkFactor * D_A + D_red + ramComposeD` keeps coefficient `1` on
   `D_red` (`keyIndAdviceBudget = 2 ^ 35`, `authAdviceBudget = 2 ^ 38`).
2. **Decoupled `(n, nIO)` game vs. challenger I/O & per-query `supportAnsAt` / `restrictAnsAt`:**
   game queries from `A` stay bounded by `n` (`ShortAns G n` on `A`), challenger inputs, space
   `min T_unif T_split + nIO + 2`, and `pqxdhRAMTime{,Split} S b ... nIO` are evaluated at
   `keyIndNIO n = n + 2 ^ 18` (`KeyInd`) and `authNIO n = max (n + 2 ^ 18) (2 ^ 20)` (`Auth`),
   while `RAMPhaseHaltsContAt` and `queryCaps` restrict challenger answers directly via per-query
   `supportAnsAt ansW` / `restrictAnsAt ansW` (`specAnsAt W ansW`), matching
   `RAMAdversaryNative.ramRunHaltsAt` 1:1 with no uniform answer cap (so multi-query arms such as
   2-query `.sendOPK` chain `ShortAnsAt` responses cleanly without blowing any uniform `K * nIO`).
3. **Honest-challenger vs. worst-case game-response split (Proto audit 1b + SC1):**
   worst-case `RAMHandleLoopHaltsByKind` / `RAMStage1LoopHaltsByKind` keep clean halting,
   `∀ a ∈ snap'.touched, a < S`, and canonical `outBits = BitCodec.encode (w.game.decR t outBits)` /
   `respBits = BitCodec.encode (w.game.decR t respBits)` (true on all `ShortAnsAt` paths by `SerI` /
   `LawfulBitCodec`, needed when a medium dishonest answer fits in `≤ n` bits), while moving ONLY
   `outBits.length ≤ n` (`respBits.length ≤ n`) into `RAMHandleChainHonestResp` /
   `RAMStage1ChainHonestResp` along honest challenger runs (`CryptoWellFormedPrimitivesδ P ∧
   SpqrOutBoundedLinear P`), avoiding the false `≤ n` claim on dishonest 14KB `x25519Base` answers
   at `n = 2 ^ 16`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec CanonBitCodec GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMKindBudget RAMKindBudget2 RAMMacros RAMProgram RAMSnapshot
  RAMTransducerMid RAMTwoStageTotalTime RAMWidthOK RAMWordWindow TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec evalRAMPhase ramRunPhase ramTime ramWireMax restrictAnsAt
  specAnsAt stepFuel supportAnsAt)
open _root_.SignalPqxdh (AeadIndCpa Auth1KeyAdvantage AuthAdversary AuthQuery BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ GapDhWithSign GapSigEufCma KemDeltaCorrect KemShCr
  KeyInd1KeyRoAdvantage KeyIndAdversary KeyIndQuery PqxdhCorrect PrfChainKey PrfHmac PrfMsgKeys
  PrimQuery Primitives QueryBounded QueryBudget Setup SetupFits32 WellFormedPrimitivesδ authSpec
  gdhPrimQueryBudget gdhQueryBudget isAuthOnlineQuery isAuthRoQuery isAuthRoRootQuery isGameQuery
  isKeyIndOnlineQuery isKeyIndRoQuery keyIndSpec prfHmacSpec prfMsgKeysSpec primImpl
  primQueryBudget primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily KeyIndReductionFamily
  PqxdhAuth1KeyReductionBoundδ PqxdhKeyIndReductionBoundδ authGdhQueryBudget authKindCounts
  authQueryKind keyIndKindCounts keyIndQueryKind pqxdhAuthAdvantageBoundδ
  pqxdhKeyIndAdvantageBoundActiveδ stepCostBudgetRAM wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckAdvOf ckWire cpaAdvOf cpaWire
  gdhAdvOf gdhWire intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime pqxdhRAMTimeSplit
  ramWireMin shcrAdvOf shcrWire sigAdvOf sigWire)
open Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded (ckAdvOf_bounded cpaAdvOf_bounded
  gdhAdvOf_bounded intAdvOf_bounded mkAdvOf_bounded shcrAdvOf_bounded sigAdvOf_bounded)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain
  lawful_primPrfHmac_sigma lawful_primPrfMsgKeys_domain lawful_primPrfMsgKeys_sigma
  lawful_primSigDdh_domain lawful_primSigDdh_sigma lawful_prim_domain lawful_prim_sigma)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthAdvLink AuthM5Reds AuthReds KeyIndAdvLink
  KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind (auth1KeyKind_boundδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)

/-! ## 1. `nIO` allowances, `SpqrOutBoundedLinear`, answer-length restriction, and honest-answer specs -/

/-- Challenger I/O & answer-bit allowance for `KeyInd` (`n + 2 ^ 18`, matching `HeadlineAbstract`). -/
@[expose] def keyIndNIO (n : ℕ) : ℕ := n + 2 ^ 18

/-- Challenger I/O & time-budget bit allowance for `Auth` (`max (n + 2 ^ 18) (2 ^ 20)`, matching
`HeadlineAbstract`). -/
@[expose] def authNIO (n : ℕ) : ℕ := max (n + 2 ^ 18) (2 ^ 20)

/-- Unguarded linear SPQR initial-step output-length bound (identical body to
`SignalPqxdh.Security.Abstract.SpqrOutBounded`). -/
@[expose] def SpqrOutBoundedLinear (P : Primitives) : Prop :=
  (∀ k r stA salt? pqMsg,
    P.spqrInitSend k r = some (stA, salt?, pqMsg) →
    stA.length ≤ k.length + r.length + 8128 ∧ pqMsg.length ≤ k.length + r.length + 8128) ∧
  (∀ k m stB salt?,
    P.spqrInitRecv k m = some (stB, salt?) →
    stB.length ≤ k.length + m.length + 8160)

/-- Per-query answer-bit budget on `primSpec` (identical body to `HeadlineAbstract.primAnsBudget`). -/
@[expose] def pqPrimAnsBudget (q : PrimQuery) : ℕ :=
  match q with
  | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ =>
      2 * (BitCodec.encode q).length + 2 ^ 18
  | _ => 2 ^ 17

/-- Challenger answer-bit budget on `primSpec + X` (`pqPrimAnsBudget` on `.inl`, `2 ^ 17` on `.inr`,
matching `ansBudgetSum primAnsBudget (fun _ => 2 ^ 17)`). -/
@[expose] def pqChalAnsBudget {ιX : Type} {X : OracleSpec ιX} : (primSpec + X).Domain → ℕ
  | .inl q => pqPrimAnsBudget q
  | .inr _ => 2 ^ 17

/-- Per-query answer-bounded counterpart of `OracleWordRAM.RAMPhaseHalts` along
`MainSecurity.supportAnsAt ansW` (matching `RAMAdversaryNative.ramRunHaltsAt` 1:1 via
`NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt`). -/
@[expose] def RAMPhaseHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (T Q S : ℕ)
    (ansW : spec.Domain → ℕ)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ o ∈ supportAnsAt (spec := spec) ansW (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧
      post out ⟨c.data, c.touched⟩

/-- Continuation-form phase halting under per-query answer budget `ansW` (`Q = T`), replacing
uniform `RAMPhaseHaltsCont` + `AllChalAnsFit`. -/
abbrev RAMPhaseHaltsContAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (T S : ℕ)
    (ansW : spec.Domain → ℕ)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHaltsAt spec w M p T T S ansW post snap bs

/-- Honest-answer-restricted `OracleSpec` admitting only answers satisfying `honestW q`. -/
@[expose, reducible] def specHonest {ι : Type} (spec : OracleSpec ι)
    (honestW : (q : spec.Domain) → spec.Range q → Prop) : OracleSpec ι :=
  fun q => { a : spec.Range q // honestW q a }

/-- Reroute `unifSpec + spec` into `unifSpec + specHonest spec honestW`. -/
@[expose] def restrictHonest {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specHonest spec honestW)) where
  toFun
  | .inl u => (query (spec := unifSpec + specHonest spec honestW) (.inl u) :
      OracleComp (unifSpec + specHonest spec honestW) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specHonest spec honestW) (.inr q) :
      OracleComp (unifSpec + specHonest spec honestW) { a : spec.Range q // honestW q a })

/-- Support of `oa` along branches whose challenger answers satisfy `honestW`. -/
@[expose] def supportHonest {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Set α :=
  support (simulateQ (restrictHonest (spec := spec) honestW) oa)

/-- Honest `primSpec` answer predicate: realizable by some `P` satisfying
`CryptoWellFormedPrimitivesδ P ∧ SpqrOutBoundedLinear P`. -/
@[expose] def PrimAnsHonest (q : PrimQuery) (u : primSpec.Range q) : Prop :=
  ∃ P : Primitives, CryptoWellFormedPrimitivesδ P ∧ SpqrOutBoundedLinear P ∧
    u ∈ support (primImpl P q)

/-- Honest `primSpec + sigAndDdhSpec` answer predicate (`64`-byte signatures, `Bool` DDH). -/
@[expose] def SigDdhAnsHonest :
    (q : (primSpec + sigAndDdhSpec).Domain) → (primSpec + sigAndDdhSpec).Range q → Prop
  | .inl q, u => PrimAnsHonest q u
  | .inr (.inl _), sig => sig.length = 64
  | .inr (.inr _), _ => True

/-- Honest `primSpec + prfMsgKeysSpec` answer predicate (`(32, 32, 16)`-byte `MessageKeys`). -/
@[expose] def MkAnsHonest :
    (q : (primSpec + prfMsgKeysSpec).Domain) → (primSpec + prfMsgKeysSpec).Range q → Prop
  | .inl q, u => PrimAnsHonest q u
  | .inr _, mk => mk.cipherKey.length = 32 ∧ mk.macKey.length = 32 ∧ mk.iv.length = 16

/-- Honest `primSpec + prfHmacSpec` answer predicate (`32`-byte MAC tags). -/
@[expose] def IntAnsHonest :
    (q : (primSpec + prfHmacSpec).Domain) → (primSpec + prfHmacSpec).Range q → Prop
  | .inl q, u => PrimAnsHonest q u
  | .inr _, tag => tag.length = 32

/-- Honest challenge input predicates for the 7 PQXDH primitive games. -/
@[expose] def SigInHonest (pk : Bytes) : Prop := pk.length ≤ 32
@[expose] def GdhInHonest (uv : Bytes × Bytes) : Prop := uv.1.length ≤ 32 ∧ uv.2.length ≤ 32
@[expose] def CkInHonest (mc : Bytes × Bytes) : Prop := mc.1.length ≤ 32 ∧ mc.2.length ≤ 32
@[expose] def UnitInHonest (_ : Unit) : Prop := True
@[expose] def ShcrIn₁Honest (ps : Bytes × Bytes) : Prop := ps.1.length ≤ 1568 ∧ ps.2.length ≤ 3168
@[expose] def ShcrIn₂Honest (_ : Bytes) (sc : Bytes × Bytes) : Prop :=
  sc.1.length = 32 ∧ sc.2.length = 1568
@[expose] def CpaIn₂Honest (ch : Bytes × Bytes × Bytes) (c? : Option Bytes) : Prop :=
  ∀ ct, c? = some ct → ct.length ≤ max ch.2.1.length ch.2.2.length + 24

/-- AEAD Stage-1 challenge plaintext cap (`9 * |m_i| ≤ n`, matching `NativeCodecs` `9 * |bs| + 1`
from `(w.game.encQ t).length ≤ n` and matching `HeadlineAbstract.AeadCpaNativeRAMWithin` directly). -/
@[expose] def cpaChOK (n : ℕ) (ch : Bytes × Bytes × Bytes) : Prop :=
  9 * ch.2.1.length ≤ n ∧ 9 * ch.2.2.length ≤ n

/-- Helper Bool classifier for game queries of kind `k`. -/
@[expose] def isGameKind {ι : Type} {G : OracleSpec ι} (game : GameWireCodec G) (k : ℕ) :
    (unifSpec + G).Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t = k)

/-- Helper Bool classifier lifting a challenger query predicate `p : W.Domain → Bool` to `unifSpec + W`. -/
@[expose] def liftChalPred {ιW : Type} {W : OracleSpec ιW} (p : W.Domain → Bool) :
    (unifSpec + W).Domain → Bool
  | .inl _ => false
  | .inr y => p y

/-- `oa` makes at most `qFuel` game queries total, at most `counts k` game queries of kind `k`, and
every game query of `oa` encodes in at most `n` bits. -/
@[expose] def AdvGameBounded {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (game : GameWireCodec G) (qFuel : ℕ) (counts : Fin 2 → ℕ) (n : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  IsQueryBoundP oa (fun q => q.isRight = true) qFuel ∧
  (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind game k.val q = true) (counts k)) ∧
  AllGameQueriesFit n oa

theorem isQueryBoundP_mono_pred {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P₁ P₂ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂] {m : ℕ}
    (hp : ∀ q, P₁ q → P₂ q) (h : IsQueryBoundP oa P₂ m) :
    IsQueryBoundP oa P₁ m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    by_cases hq₁ : P₁ q
    · have hq₂ : P₂ q := hp q hq₁
      simp only [hq₁, hq₂, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    · simp only [hq₁, not_false_eq_true, true_or, ↓reduceIte, true_and]
      by_cases hq₂ : P₂ q
      · simp only [hq₂, not_true_eq_false, false_or, ↓reduceIte] at h
        exact fun u => IsQueryBoundP.mono (ih u (h.2 u)) (Nat.sub_le m 1)
      · simp only [hq₂, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
        exact fun u => ih u (h u)

theorem isQueryBoundP_add_of_or {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P P₁ P₂ : ι → Prop}
    [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂] {m₁ m₂ : ℕ}
    (hp : ∀ q, P q → P₁ q ∨ P₂ q)
    (h₁ : IsQueryBoundP oa P₁ m₁)
    (h₂ : IsQueryBoundP oa P₂ m₂) :
    IsQueryBoundP oa P (m₁ + m₂) := by
  induction oa using OracleComp.inductionOn generalizing m₁ m₂ with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    by_cases hq : P q
    · simp only [hq, not_true_eq_false, false_or, ↓reduceIte]
      rcases hp q hq with hq₁ | hq₂
      · simp only [hq₁, not_true_eq_false, false_or, ↓reduceIte] at h₁
        have hm : 0 < m₁ + m₂ := by have := h₁.1; omega
        refine ⟨hm, fun u => ?_⟩
        have h₂u : IsQueryBoundP (mx u) P₂ m₂ := by
          by_cases hq₂ : P₂ q
          · simp only [hq₂, not_true_eq_false, false_or, ↓reduceIte] at h₂
            exact IsQueryBoundP.mono (h₂.2 u) (Nat.sub_le m₂ 1)
          · simp only [hq₂, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₂
            exact h₂ u
        have heq : (m₁ - 1) + m₂ = m₁ + m₂ - 1 := by have := h₁.1; omega
        exact heq ▸ ih u (h₁.2 u) h₂u
      · simp only [hq₂, not_true_eq_false, false_or, ↓reduceIte] at h₂
        have hm : 0 < m₁ + m₂ := by have := h₂.1; omega
        refine ⟨hm, fun u => ?_⟩
        have h₁u : IsQueryBoundP (mx u) P₁ m₁ := by
          by_cases hq₁ : P₁ q
          · simp only [hq₁, not_true_eq_false, false_or, ↓reduceIte] at h₁
            exact IsQueryBoundP.mono (h₁.2 u) (Nat.sub_le m₁ 1)
          · simp only [hq₁, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₁
            exact h₁ u
        have heq : m₁ + (m₂ - 1) = m₁ + m₂ - 1 := by have := h₂.1; omega
        exact heq ▸ ih u h₁u (h₂.2 u)
    · simp only [hq, not_false_eq_true, true_or, ↓reduceIte, true_and]
      intro u
      have h₁u : IsQueryBoundP (mx u) P₁ m₁ := by
        by_cases hq₁ : P₁ q
        · simp only [hq₁, not_true_eq_false, false_or, ↓reduceIte] at h₁
          exact IsQueryBoundP.mono (h₁.2 u) (Nat.sub_le m₁ 1)
        · simp only [hq₁, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₁
          exact h₁ u
      have h₂u : IsQueryBoundP (mx u) P₂ m₂ := by
        by_cases hq₂ : P₂ q
        · simp only [hq₂, not_true_eq_false, false_or, ↓reduceIte] at h₂
          exact IsQueryBoundP.mono (h₂.2 u) (Nat.sub_le m₂ 1)
        · simp only [hq₂, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₂
          exact h₂ u
      exact ih u h₁u h₂u

theorem isQueryBoundP_min {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P : ι → Prop} [DecidablePred P] {a b : ℕ}
    (ha : IsQueryBoundP oa P a) (hb : IsQueryBoundP oa P b) :
    IsQueryBoundP oa P (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact ha
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hb

/-- Every `A : BoundedAdv (KeyIndAdversary S) b` whose queries fit in `n` bits satisfies
`AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run`. -/
theorem keyIndBoundedAdv_advGameBounded {S : Setup} {b : QueryBudget} {n : ℕ}
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n A.1.run := by
  have hTot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred A.1.run
      (fun q hq => by cases q <;> simp [isGameQuery] at hq ⊢) A.2.2.2.2.1
  refine ⟨hTot, fun k => ?_, hFit⟩
  fin_cases k
  · dsimp only [keyIndKindCounts]
    refine isQueryBoundP_min A.1.run ?_ ?_
    · refine isQueryBoundP_mono_pred A.1.run ?_ A.2.2.2.2.2
      intro q hq
      rcases q with _ | t
      · simp [isGameKind] at hq
      · cases t <;> simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, keyIndQueryKind] at hq <;> trivial
    · exact isQueryBoundP_mono_pred A.1.run (fun q hq => by
        cases q <;> simp [isGameKind] at hq ⊢) hTot
  · dsimp only [keyIndKindCounts]
    refine isQueryBoundP_min A.1.run ?_ ?_
    · refine isQueryBoundP_mono_pred A.1.run ?_ A.2.1
      intro q hq
      rcases q with _ | t
      · simp [isGameKind] at hq
      · cases t <;> simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, keyIndQueryKind] at hq
        trivial
    · exact isQueryBoundP_mono_pred A.1.run (fun q hq => by
        cases q <;> simp [isGameKind] at hq ⊢) hTot

/-- Every `A : BoundedAdv (AuthAdversary S) b` whose queries fit in `n` bits satisfies
`AdvGameBounded (authGame S) b.q_total (authKindCounts b) n A.1.run`. -/
theorem authBoundedAdv_advGameBounded {S : Setup} {b : QueryBudget} {n : ℕ}
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    AdvGameBounded (authGame S) b.q_total (authKindCounts b) n A.1.run := by
  have hTot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred A.1.run
      (fun q hq => by cases q <;> simp [isGameQuery] at hq ⊢) A.2.2.2.2.2.1
  refine ⟨hTot, fun k => ?_, hFit⟩
  fin_cases k
  · dsimp only [authKindCounts]
    refine isQueryBoundP_min A.1.run ?_ ?_
    · refine isQueryBoundP_mono_pred A.1.run ?_ A.2.2.2.2.2.2
      intro q hq
      rcases q with _ | t
      · simp [isGameKind] at hq
      · cases t <;> simp [isGameKind, authGame, MainSecurity.nativeGameCodec, authQueryKind] at hq <;> trivial
    · exact isQueryBoundP_mono_pred A.1.run (fun q hq => by
        cases q <;> simp [isGameKind] at hq ⊢) hTot
  · dsimp only [authKindCounts]
    refine isQueryBoundP_min A.1.run ?_ ?_
    · refine isQueryBoundP_add_of_or A.1.run (fun q hq => ?_) A.2.1 A.2.2.2.2.1
      rcases q with _ | t
      · simp [isGameKind] at hq
      · cases t <;> simp [isGameKind, authGame, MainSecurity.nativeGameCodec, authQueryKind] at hq
        · left; trivial
        · right; trivial
    · exact isQueryBoundP_mono_pred A.1.run (fun q hq => by
        cases q <;> simp [isGameKind] at hq ⊢) hTot

/-- Game-level `QueryBounded` adversary predicate for `KeyInd` (`oa = A.1.run` for `A : BoundedAdv`). -/
@[expose] def KeyIndAdvOK (S : Setup) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  QueryBounded (⟨oa⟩ : KeyIndAdversary S) b

/-- Game-level `QueryBounded` adversary predicate for `Auth` (`oa = A.1.run` for `A : BoundedAdv`). -/
@[expose] def AuthAdvOK (S : Setup) (b : QueryBudget)
    (oa : OracleComp (unifSpec + authSpec S) Bool) : Prop :=
  QueryBounded (⟨oa⟩ : AuthAdversary S) b

/-! ## 2. Side conditions (`UnboundedSide` / `UnboundedAuthSide`) -/

/-- Split-aware transducer step-budget minimum `min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO)`. -/
@[expose] def pqxdhRAMTimeMin (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) : ℕ :=
  min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO)

/-- Parameter side conditions for `KeyInd` matching `HeadlineAbstract` (`RAMWordWindow w`,
`ramWireMin ≤ n ≤ ramWireMax`, `SetupFits32 S`, and addressability at
`2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)`). -/
@[expose] def UnboundedSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ ramWireMin ≤ n ∧ n ≤ ramWireMax ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) (keyIndNIO n)

/-- Parameter side conditions for `Auth` matching `HeadlineAbstract` (`RAMWordWindow w`,
`authWireMin ≤ n ≤ ramWireMax`, `SetupFits32 S`, and addressability at
`2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)`). -/
@[expose] def UnboundedAuthSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ authWireMin ≤ n ∧ n ≤ ramWireMax ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem ramWidthOK_mono {w T₁ T₂ n₁ n₂ : ℕ} (hT : T₁ ≤ T₂) (hn : n₁ ≤ n₂)
    (hw : RAMWidthOK w T₂ n₂) :
    RAMWidthOK w T₁ n₁ := by
  unfold RAMWidthOK at hw ⊢
  have hle : (T₁ + n₁ + 1) * (w + 1) ≤ (T₂ + n₂ + 1) * (w + 1) :=
    Nat.mul_le_mul_right (w + 1) (by omega)
  exact le_trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1) hw

theorem ramWidthOK_mono_time {w T₁ T₂ n : ℕ} (h : T₁ ≤ T₂) (hw : RAMWidthOK w T₂ n) :
    RAMWidthOK w T₁ n :=
  ramWidthOK_mono h le_rfl hw

theorem ramTime_mono_n {c q n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    ramTime c q n₁ ≤ ramTime c q n₂ := by
  unfold ramTime
  have hmul : (q + 1) * (n₁ + 1) ≤ (q + 1) * (n₂ + 1) :=
    Nat.mul_le_mul_left (q + 1) (by omega)
  have hio : MainSecurity.ramQueryIOK * ((q + 1) * (n₁ + 1)) ≤
      MainSecurity.ramQueryIOK * ((q + 1) * (n₂ + 1)) :=
    Nat.mul_le_mul_left MainSecurity.ramQueryIOK hmul
  omega

/-! ## 3. Worst-case per-kind chain halting + honest-challenger game-response canonicality -/

/-- **Per-kind 1-stage worst-case halting certificate** within space `S` at `(n, ansW)` and
per-phase executed challenger-query caps `(qKind, qFin)`, keeping
`outBits = BitCodec.encode (w.game.decR t outBits)` (without claiming `outBits.length ≤ n` on
dishonest 14KB challenger answers). -/
@[expose] def RAMHandleLoopHaltsByKind {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)
    (qKind : Fin K → ℕ) (qFin n S : ℕ)
    (ansW : W_chal.Domain → ℕ) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal wd M R.finishP R.tFin qFin S ansW
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal wd M R.finishP R.tFin qFin S ansW
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t)
          (qKind k) S ansW
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            outBits = BitCodec.encode (w.game.decR t outBits) ∧
            RAMHandleLoopHaltsByKind w R wd M K qKind qFin n S ansW fuel
              (Function.update rem k (rem k - 1)) snap')
          snap (w.game.encQ t))

/-- End-to-end 1-stage worst-case per-kind chain halting certificate within space `S` and per-phase
executed challenger-query caps `(qInit, qKind, qFin)` (challenge input `≤ nIO`, game queries `≤ n`,
challenger answers `supportAnsAt ansW`). -/
@[expose] def RAMHandleChainHaltsByKind {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin n nIO S : ℕ) (ansW : W_chal.Domain → ℕ) : Prop :=
  ∀ x : In, (w.cIn.encode x).length ≤ nIO →
    RAMPhaseHaltsAt W_chal wd M R.initP R.tInit qInit S ansW
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < S) ∧
        (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
        RAMHandleLoopHaltsByKind w R wd M K qKind qFin n S ansW qFuel counts snap₀)
      (RAMSnapshot.empty R.r) (w.cIn.encode x)

/-- Honest-challenger 1-stage game-response canonicality & `≤ n` fit along `supportHonest honestW`. -/
@[expose] def RAMHandleLoopHonestResp {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW
            (evalRAMPhase (spec := W_chal) wd M R.handleP
              (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ n ∧
          RAMHandleLoopHonestResp w R wd M K n honestW fuel
            (Function.update rem k (rem k - 1)) p.2

/-- End-to-end honest-challenger 1-stage game-response canonicality & `≤ n` fit. -/
@[expose] def RAMHandleChainHonestResp {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (n : ℕ) (honestIn : In → Prop)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop) : Prop :=
  ∀ x : In, honestIn x →
    ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn.encode x)),
      RAMHandleLoopHonestResp w R wd M K n honestW qFuel counts p₀.2

/-- Address-bounded Stage-2 `finishP` halting obligation when `A` finished during Stage 1. -/
@[expose] def RAMStage2DoneHaltsByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (qFin nIO S : ℕ)
    (ansW₂ : W_chal₂.Domain → ℕ) (b : aOut) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < S) ∧
        (∃ out tail, w.cOut.decode outBits = some (out, tail)))
      snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)

/-- Stage-2 post-resume worst-case per-kind handle-and-finish halting certificate within space `S`. -/
@[expose] def RAMStage2PostLoopHaltsByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)
    (qPostK : Fin K → ℕ) (qFin n S : ℕ)
    (ansW₂ : W_chal₂.Domain → ℕ) (x₂ : In₂) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
          (qPostK k) S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            outBits = BitCodec.encode (w.game.decR t outBits) ∧
            RAMStage2PostLoopHaltsByKind w R wd M K qPostK qFin n S ansW₂ x₂ fuel
              (Function.update rem k (rem k - 1)) snap')
          snap (w.game.encQ t))

/-- Stage-2 worst-case `resumeP` + `RAMStage2PostLoopHaltsByKind` from a paused snapshot. -/
@[expose] def RAMStage2PausedHaltsByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (qRes : ℕ) (qPostK : Fin K → ℕ) (qFin n nIO S : ℕ)
    (ansW₂ : W_chal₂.Domain → ℕ) (t : G.Domain) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₂ wd M R.resumeP R.tRes qRes S ansW₂
      (fun respBits snap₁ =>
        (∀ a ∈ snap₁.touched, a < S) ∧
        respBits = BitCodec.encode (w.game.decR t respBits) ∧
        RAMStage2PostLoopHaltsByKind w R wd M K qPostK qFin n S ansW₂ x₂ qFuel₂ rem snap₁)
      snap (w.cIn₂.encode x₂)

/-- Coupled Stage-1 + Stage-2 worst-case per-kind halting certificate from Stage-1 snapshot `snap`
(`false :: respBits` strips the leading `false` tag bit before calling `w.game.decR t`, and
`chOK` constrains decoded Stage-1 challenges `ch`, e.g. `cpaChOK n` on `AeadIndCpa`). -/
@[expose] def RAMStage1LoopHaltsByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
          (qPreK k) S ansW₁
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            match outBits with
            | true :: chBits =>
                (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
                RAMStage2PausedHaltsByKind w R wd M K qFuel₂
                  (Function.update rem k (rem k - 1)) qRes qPostK qFin n nIO S ansW₂ t snap'
            | false :: respBits =>
                respBits = BitCodec.encode (w.game.decR t respBits) ∧
                RAMStage1LoopHaltsByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
                  n nIO S ansW₁ ansW₂ chOK fuel (Function.update rem k (rem k - 1)) snap'
            | [] => False)
          snap (w.game.encQ t))

/-- End-to-end 2-stage worst-case per-kind chain halting certificate within space `S` and per-phase
executed challenger-query caps `(qInit, qCD, qRes, qFin, qPreK, qPostK)`. -/
@[expose] def RAMStage1ChainHaltsByKind {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin K → ℕ)
    (n nIO S : ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₁ wd M R.initP R.tInit qInit S ansW₁
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < S) ∧
        (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
          n nIO S ansW₁ ansW₂ chOK qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)

/-- Honest-challenger Stage-2 post-resume game-response canonicality & `≤ n` fit. -/
@[expose] def RAMStage2PostLoopHonestResp {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₂
            (evalRAMPhase (spec := W_chal₂) wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ n ∧
          RAMStage2PostLoopHonestResp w R wd M K n honestW₂ fuel
            (Function.update rem k (rem k - 1)) p.2

/-- Honest-challenger Stage-2 `resumeP` + `handlePostP` game-response canonicality & `≤ n` fit. -/
@[expose] def RAMStage2PausedHonestResp {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ : ℕ) (rem : Fin K → ℕ)
    (n : ℕ) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (ch : Ch) (t : G.Domain) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, honestIn₂ ch x₂ →
    ∀ p₁ ∈ supportHonest honestW₂
        (evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
      p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧
      p₁.1.length ≤ n ∧
      RAMStage2PostLoopHonestResp w R wd M K n honestW₂ qFuel₂ rem p₁.2

/-- Honest-challenger Stage-1 + Stage-2 game-response canonicality & `≤ n` fit (`false :: respBits`
strips the leading `false` tag bit before calling `w.game.decR t`). -/
@[expose] def RAMStage1LoopHonestResp {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ n : ℕ)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.handlePreP
              (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
          match p.1 with
          | true :: chBits =>
              chOK (w.cCh.decodeOut chBits) ∧
              RAMStage2PausedHonestResp w R wd M K qFuel₂ (Function.update rem k (rem k - 1))
                n honestIn₂ honestW₂ (w.cCh.decodeOut chBits) t p.2
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              respBits.length ≤ n ∧
              RAMStage1LoopHonestResp w R wd M K qFuel₂ n honestIn₂ honestW₁ honestW₂ chOK fuel
                (Function.update rem k (rem k - 1)) p.2
          | [] => False)

/-- End-to-end honest-challenger 2-stage game-response canonicality & `≤ n` fit. -/
@[expose] def RAMStage1ChainHonestResp {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (n : ℕ) (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, honestIn₁ x₁ →
    ∀ p₀ ∈ supportHonest honestW₁
        (evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn₁.encode x₁)),
      RAMStage1LoopHonestResp w R wd M K qFuel₂ n honestIn₂ honestW₁ honestW₂ chOK qFuel₁ counts
        p₀.2

/-! ## 4. Challenger query-class predicates & resource certificates for abstract linking -/

/-- Challenger query classes `[sig, ddh, prim]` of `GapSigEufCma` on `primSpec + sigAndDdhSpec`. -/
@[expose] def sigChalPreds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool
  | 0, .inr (.inl _) => true
  | 1, .inr (.inr _) => true
  | 2, .inl _ => true
  | _, _ => false

/-- Challenger query classes `[ddh, sig, prim]` of `GapDhWithSign` on `primSpec + sigAndDdhSpec`. -/
@[expose] def gdhChalPreds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool
  | 0, .inr (.inr _) => true
  | 1, .inr (.inl _) => true
  | 2, .inl _ => true
  | _, _ => false

/-- Single primitive query class `[prim]` on `primSpec` (`KemShCr`, `PrfChainKey`, `AeadIndCpa`). -/
@[expose] def primChalPreds : Fin 1 → primSpec.Domain → Bool
  | 0, _ => true

/-- Challenger query classes `[prf, prim]` of `PrfMsgKeys` on `primSpec + prfMsgKeysSpec`. -/
@[expose] def mkChalPreds : Fin 2 → (primSpec + prfMsgKeysSpec).Domain → Bool
  | 0, .inr _ => true
  | 1, .inl _ => true
  | _, _ => false

/-- Challenger query classes `[prf, prim]` of `PrfHmac` on `primSpec + prfHmacSpec`. -/
@[expose] def intChalPreds : Fin 2 → (primSpec + prfHmacSpec).Domain → Bool
  | 0, .inr _ => true
  | 1, .inl _ => true
  | _, _ => false

section ResForAbstract

variable {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]

/-- **Named 1-stage transducer obligations for the abstract headline bridge** (`Res1ForAbstract`):
- `desc`: `256 * R.descBits ≤ D_red`;
- `r_le`: `R.r ≤ 256` (`compileRedB 35` sets `R.r = 35 ≤ 256`, preventing vacant register widening);
- `budgetAndChain`: uniform `T_unif` and per-kind `T_split` with per-phase executed challenger-query
  caps `(qInit, qKind, qFin)` satisfying `2 * T + 16 * Q_exec + 64 ≤ pqxdhRAMTime{,Split}`, per-kind
  `RAMKindBudget` on `n`-bit game queries, and worst-case `(n, nIO, ansW)` chain halting along
  `supportAnsAt ansW` (`RAMPhaseHaltsAt`) in space `min T_unif T_split + nIO + 2`;
- `honestResp`: canonical `respBits = BitCodec.encode (w.game.decR t respBits) ∧ respBits.length ≤ n`
  along honest challenger runs (`honestIn`, `honestW`);
- `queryCaps`: uncapped per-class `IsQueryBoundP` on `restrictAnsAt ansW` (`specAnsAt W ansW`). -/
structure Res1ForAbstract {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    (D_red : ℕ) (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    {numClasses : ℕ} (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  desc : 256 * R.descBits ≤ D_red
  r_le : R.r ≤ 256
  budgetAndChain :
    ∃ (T_unif T_split qInit qFin : ℕ) (qKind : Fin 2 → ℕ),
      2 * T_unif + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤
        pqxdhRAMTime S b nIO ∧
      2 * T_split + 16 * (qInit + counts 0 * qKind 0 + counts 1 * qKind 1 + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b q_off nIO ∧
      R.tStep ≤ T_unif ∧
      R.tInit + b.q_total * R.tStep + R.tFin ≤ T_unif ∧
      RAMKindBudget R w n 2 counts T_split ∧
      RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
        qInit qKind qFin n nIO (min T_unif T_split + nIO + 2) ansW
  honestResp :
    RAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW
  /-- Uncapped per-class `IsQueryBoundP` on `restrictAnsAt ansW` under `honestIn x` and `advOK oa`.
  Note (L1 counterexample to unguarded `AdvGameBounded`-only `queryCaps`):
  - Without `advOK oa`: in `Auth.int`, 1 send + 8 forged recvs give `9 > N_recv_tot + 1` HMAC
    queries; in `Auth.{sig,gdh}` at `N_dh = 10, q_ro = 0, q_roRoot = 100, q_on = 10, q_total = 110`,
    `AdvGameBounded` allows `100` `.roQuery` calls (`kind 1 ≤ 100`), issuing `4 * 100 * 10 = 4,000`
    DDH queries `> authGdhQueryBudget S b = 1,400`.
  - Without `honestIn x`: oversized `x` (`x.length > 32`) falls outside `SigInHonest` /
    `GdhInHonest` / `CkInHonest` on the `KernelSim1` simulation hole. -/
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- Complete 1-stage transducer certificate pairing `Res1ForAbstract` with lawful challenger codecs. -/
structure RAMRedForAbstract {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    (D_red : ℕ) (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    {numClasses : ℕ} (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  lawful_dom : LawfulBitCodec W.Domain
  canon_sig : CanonBitCodec (Σ q : W.Domain, W.Range q)
  res : Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK

theorem Res1ForAbstract.weaken_advOK {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer} {advOK advOK' : OracleComp (unifSpec + G) Bool → Prop}
    (hImp : ∀ oa, advOK' oa → advOK oa)
    (h : Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK) :
    Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK' :=
  ⟨h.desc, h.r_le, h.budgetAndChain, h.honestResp,
    fun x hHx hx oa hB hOK => h.queryCaps x hHx hx oa hB (hImp oa hOK)⟩

theorem RAMRedForAbstract.weaken_advOK {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer} {advOK advOK' : OracleComp (unifSpec + G) Bool → Prop}
    (hImp : ∀ oa, advOK' oa → advOK oa)
    (h : RAMRedForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R
      advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK' :=
  ⟨h.lawful_dom, h.canon_sig, h.res.weaken_advOK hImp⟩

theorem Res1ForAbstract.time_le {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer} {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK) :
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqxdhRAMTime S b nIO := by
  obtain ⟨Tu, _, _, _, _, hTu, _, _, hTime, _, _⟩ := h.budgetAndChain
  omega

theorem Res1ForAbstract.kindBudget {In Out : Type} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer} {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK) :
    RAMKindBudget R w n 2 counts (pqxdhRAMTimeSplit S b q_off nIO) := by
  obtain ⟨_, Ts, _, _, _, _, hTs, _, _, ⟨hLen, hSum⟩, _⟩ := h.budgetAndChain
  exact ⟨hLen, by omega⟩

/-- **Named 2-stage transducer obligations for the abstract headline bridge** (`Res2ForAbstract`):
mirrors `Res1ForAbstract` for `KemShCr` and `AeadIndCpa` (`W = primSpec`, `ansW = pqPrimAnsBudget`,
`supportAnsAt pqPrimAnsBudget` / `restrictAnsAt pqPrimAnsBudget`, `honestW = PrimAnsHonest`,
per-phase executed `primSpec` query caps `(qInit, qCD, qRes, qFin, qPreK, qPostK)` for `2 * T +
16 * Q_exec + 64 ≤ pqxdhRAMTime{,Split}`, and single cap `q_prim` shared across Stage 1 + Stage 2). -/
structure Res2ForAbstract {In₁ Ch In₂ Out : Type}
    (D_red : ℕ) (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (q_prim : ℕ) (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  desc : 256 * R.descBits ≤ D_red
  r_le : R.r ≤ 256
  budgetAndChain :
    ∃ (T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
      2 * T_unif +
        16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
          qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
        pqxdhRAMTime S b nIO ∧
      2 * T_split +
        16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b q_off nIO ∧
      R.tPre ≤ T_unif ∧
      R.tPost ≤ T_unif ∧
      RAMTwoStageTotalTime R b.q_total T_unif ∧
      RAMKindBudget2 R w n 2 counts T_split ∧
      RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 b.q_total b.q_total counts
        qInit qCD qRes qFin qPreK qPostK n nIO
        (min T_unif T_split + nIO + 2) pqPrimAnsBudget pqPrimAnsBudget chOK
  honestResp :
    RAMStage1ChainHonestResp wire R w RAMMacros.none 2 b.q_total b.q_total counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK
  /-- `honestIn₁`/`honestIn₂` are deliberately omitted here because `link12_haltsStepAt` and the
  Stage-1 dummy-`x₂` call site require arbitrary encoded-length-bounded inputs, and both 2-stage
  caps (`shcr`, `cpa`) are syntactic via `clampIn2`. -/
  queryCaps :
    ∀ (x₁ : In₁) (x₂ : In₂),
      (wire.cIn₁.encode x₁).length ≤ nIO → (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
        (fun q => q.isRight = true)
        q_prim

/-- Complete 2-stage transducer certificate pairing `Res2ForAbstract` with lawful `primSpec` codecs. -/
structure RAMRed2ForAbstract {In₁ Ch In₂ Out : Type}
    (D_red : ℕ) (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (q_prim : ℕ) (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  lawful_dom : LawfulBitCodec primSpec.Domain
  canon_sig : CanonBitCodec (Σ q : primSpec.Domain, primSpec.Range q)
  res : Res2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK advOK

theorem Res2ForAbstract.weaken_advOK {In₁ Ch In₂ Out : Type}
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK advOK' : OracleComp (unifSpec + G) Bool → Prop}
    (hImp : ∀ oa, advOK' oa → advOK oa)
    (h : Res2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK) :
    Res2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK advOK' :=
  ⟨h.desc, h.r_le, h.budgetAndChain, h.honestResp,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => h.queryCaps x₁ x₂ hx₁ hx₂ oa hB (hImp oa hOK)⟩

theorem RAMRed2ForAbstract.weaken_advOK {In₁ Ch In₂ Out : Type}
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK advOK' : OracleComp (unifSpec + G) Bool → Prop}
    (hImp : ∀ oa, advOK' oa → advOK oa)
    (h : RAMRed2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK) :
    RAMRed2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK' :=
  ⟨h.lawful_dom, h.canon_sig, h.res.weaken_advOK hImp⟩

theorem Res2ForAbstract.ok {In₁ Ch In₂ Out : Type}
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (h : Res2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK) :
    RAMRed2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK :=
  ⟨lawful_prim_domain, (lawful_prim_sigma).canon, h⟩

end ResForAbstract

section ResWiresForAbstract

variable {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  (g : GameWireCodec G) {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ}
  {counts : Fin 2 → ℕ} {advOK : OracleComp (unifSpec + G) Bool → Prop}

theorem Res1ForAbstract.ok_sig {caps : Fin 3 → ℕ} {R : OracleRAMTransducer}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds caps (sigWire g) R advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds caps (sigWire g) R advOK :=
  ⟨lawful_primSigDdh_domain, (lawful_primSigDdh_sigma).canon, h⟩

theorem Res1ForAbstract.ok_gdh {caps : Fin 3 → ℕ} {R : OracleRAMTransducer}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds caps (gdhWire g) R advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds caps (gdhWire g) R advOK :=
  ⟨lawful_primSigDdh_domain, (lawful_primSigDdh_sigma).canon, h⟩

theorem Res1ForAbstract.ok_ck {caps : Fin 1 → ℕ} {R : OracleRAMTransducer}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts pqPrimAnsBudget CkInHonest
      PrimAnsHonest primChalPreds caps (ckWire g) R advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts pqPrimAnsBudget CkInHonest
      PrimAnsHonest primChalPreds caps (ckWire g) R advOK :=
  ⟨lawful_prim_domain, (lawful_prim_sigma).canon, h⟩

theorem Res1ForAbstract.ok_mk {caps : Fin 2 → ℕ} {R : OracleRAMTransducer}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget UnitInHonest
      MkAnsHonest mkChalPreds caps (mkWire g) R advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget UnitInHonest
      MkAnsHonest mkChalPreds caps (mkWire g) R advOK :=
  ⟨lawful_primPrfMsgKeys_domain, (lawful_primPrfMsgKeys_sigma).canon, h⟩

theorem Res1ForAbstract.ok_int {caps : Fin 2 → ℕ} {R : OracleRAMTransducer}
    (h : Res1ForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget UnitInHonest
      IntAnsHonest intChalPreds caps (intWire g) R advOK) :
    RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget UnitInHonest
      IntAnsHonest intChalPreds caps (intWire g) R advOK :=
  ⟨lawful_primPrfHmac_domain, (lawful_primPrfHmac_sigma).canon, h⟩

end ResWiresForAbstract

/-! ## 5. Form-1 PQXDH milestones & conditional assemblies -/

/-- `KeyInd` RAM-to-DSL advantage link under `CryptoWellFormedPrimitivesδ P` and
`SpqrOutBoundedLinear P` (satisfied unconditionally by `KeyIndAdvLink`). -/
@[expose] def KeyIndAdvLinkSpqr (S : Setup) (RD : KeyIndReductionFamily S) (b : QueryBudget)
    (w : ℕ) (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop :=
  ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A)

/-- `Auth` RAM-to-DSL advantage link under `CryptoWellFormedPrimitivesδ P` and
`SpqrOutBoundedLinear P` (10 Audit-M5 arms, avoiding any unguarded SPQR quantifier over arbitrary `P`). -/
@[expose] def AuthAdvLinkSpqr (S : Setup) (RD : Auth1KeyReductionFamily S) (b : QueryBudget)
    (w : ℕ) (R : AuthM5Reds) (A : BoundedAdv (AuthAdversary S) b) : Prop :=
  ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSendAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdhSend b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecvAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdhRecv b A) ∧
      PrfChainKey P (R.ckSendAdv S b w A) = PrfChainKey P (RD.ckSend b A) ∧
      PrfChainKey P (R.ckRecvAdv S b w A) = PrfChainKey P (RD.ckRecv b A) ∧
      PrfMsgKeys P (R.mkSendAdv S b w A) = PrfMsgKeys P (RD.mkSend b A) ∧
      PrfMsgKeys P (R.mkRecvAdv S b w A) = PrfMsgKeys P (RD.mkRecv b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A)

/-- Form-1 `KeyInd` transducer existence at advice parameter `D_red` and I/O allowance
`keyIndNIO n = n + 2 ^ 18`. -/
@[expose] def Form1KeyIndForAbstract (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (b : QueryBudget) (w n : ℕ), UnboundedSide S b w n →
  let nIO := keyIndNIO n
  ∃ (Rsig Rgdh : OracleRAMTransducer) (Rshcr : TwoStageRAMTransducer),
    RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) Rsig (KeyIndAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) Rgdh (KeyIndAdvOK S b) ∧
    RAMRed2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (primQueryBudget S b) (shcrWire (keyIndGame S)) Rshcr (fun _ => True) (KeyIndAdvOK S b) ∧
    ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
      let sig := sigAdvOf w Rsig (keyIndGame S) A.1.run b.q_total
        (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
      let shcr := shcrAdvOf w Rshcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)
      let gdh := gdhAdvOf w Rgdh (keyIndGame S) A.1.run b.q_total
        (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
      sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
        KeyInd1KeyRoAdvantage S P A.1 ≤
          pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
            (GapSigEufCma P P.isValidDhTriple sig)
            (KemShCr P shcr)
            (GapDhWithSign P P.isValidDhTriple P.pow8 gdh)

/-- Form-1 `Auth` transducer existence at advice parameter `D_red` and I/O allowance
`authNIO n = max (n + 2 ^ 18) (2 ^ 20)` (10 Audit-M5 arms). -/
@[expose] def Form1Auth1KeyForAbstract (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (b : QueryBudget) (w n : ℕ), UnboundedAuthSide S b w n →
  let nIO := authNIO n
  ∃ (Rsig RgdhSend RgdhRecv RckSend RckRecv RmkSend RmkRecv Rint : OracleRAMTransducer)
    (Rshcr Rcpa : TwoStageRAMTransducer),
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) Rsig (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) RgdhSend (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) RgdhRecv (AuthAdvOK S b) ∧
    RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S)) Rshcr (fun _ => True)
      (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b] (ckWire (authGame S)) RckSend
      (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b] (ckWire (authGame S)) RckRecv
      (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest mkChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (mkWire (authGame S)) RmkSend (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest mkChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (mkWire (authGame S)) RmkRecv (AuthAdvOK S b) ∧
    RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) UnitInHonest
      CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) Rcpa (cpaChOK n)
      (AuthAdvOK S b) ∧
    RAMRedForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest IntAnsHonest intChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (intWire (authGame S)) Rint (AuthAdvOK S b) ∧
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
      let sig := sigAdvOf w Rsig (authGame S) A.1.run b.q_total
        (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)
      let shcr := shcrAdvOf w Rshcr (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let gdhSend := gdhAdvOf w RgdhSend (authGame S) A.1.run b.q_total
        (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
      let gdhRecv := gdhAdvOf w RgdhRecv (authGame S) A.1.run b.q_total
        (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
      let ckSend := ckAdvOf w RckSend (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let ckRecv := ckAdvOf w RckRecv (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let mkSend := mkAdvOf w RmkSend (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
        (primQueryBudget S b)
      let mkRecv := mkAdvOf w RmkRecv (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
        (primQueryBudget S b)
      let cpa := cpaAdvOf w Rcpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
      let int := intAdvOf w Rint (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
        (primQueryBudget S b)
      sig.Bounded ∧ shcr.Bounded ∧ gdhSend.Bounded ∧ gdhRecv.Bounded ∧
      ckSend.Bounded ∧ ckRecv.Bounded ∧ mkSend.Bounded ∧ mkRecv.Bounded ∧
      cpa.Bounded ∧ int.Bounded ∧
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
        Auth1KeyAdvantage S P A.1 ≤
          pqxdhAuthAdvantageBoundδ S b.q_roRoot δ
            (GapSigEufCma P P.isValidDhTriple sig)
            (KemShCr P shcr)
            (max (GapDhWithSign P P.isValidDhTriple P.pow8 gdhSend)
                 (GapDhWithSign P P.isValidDhTriple P.pow8 gdhRecv))
            (max (PrfChainKey P ckSend) (PrfChainKey P ckRecv))
            (max (PrfMsgKeys P mkSend) (PrfMsgKeys P mkRecv))
            (AeadIndCpa P cpa)
            (PrfHmac P int)

/-- **Named Form-1 hypotheses for `KeyInd`** relative to a DSL family `RD`. -/
structure KeyIndUnboundedRAMHyps (D_red : ℕ) (S : Setup) (RD : KeyIndReductionFamily S)
    (advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop :=
      fun _ _ => True) where
  reds : QueryBudget → ℕ → ℕ → KeyIndReds
  sigRes : ∀ b w n, UnboundedSide S b w n →
    Res1ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (reds b w n).sig (advOK b)
  gdhRes : ∀ b w n, UnboundedSide S b w n →
    Res1ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (reds b w n).gdh (advOK b)
  shcrRes : ∀ b w n, UnboundedSide S b w n →
    Res2ForAbstract D_red S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) (reds b w n).shcr
      (fun _ => True) (advOK b)
  link : ∀ b w n, UnboundedSide S b w n → ∀ A : BoundedAdv (KeyIndAdversary S) b,
    AllGameQueriesFit n A.1.run → KeyIndAdvLinkSpqr S RD b w (reds b w n) A

/-- **Named Form-1 hypotheses for `Auth`** relative to a DSL family `RD` (10 Audit-M5 arms). -/
structure Auth1KeyUnboundedRAMHyps (D_red : ℕ) (S : Setup) (RD : Auth1KeyReductionFamily S)
    (advOK : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop :=
      fun _ _ => True) where
  reds : QueryBudget → ℕ → ℕ → AuthM5Reds
  sigRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (reds b w n).sig (advOK b)
  gdhSendRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (reds b w n).gdhSend (advOK b)
  gdhRecvRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (reds b w n).gdhRecv (advOK b)
  shcrRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res2ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S)) (reds b w n).shcr
      (fun _ => True) (advOK b)
  ckSendRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (reds b w n).ckSend (advOK b)
  ckRecvRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (reds b w n).ckRecv (advOK b)
  mkSendRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) (reds b w n).mkSend (advOK b)
  mkRecvRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) (reds b w n).mkRecv (advOK b)
  cpaRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res2ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) (reds b w n).cpa
      (cpaChOK n) (advOK b)
  intRes : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) (reds b w n).int (advOK b)
  link : ∀ b w n, UnboundedAuthSide S b w n → ∀ A : BoundedAdv (AuthAdversary S) b,
    AllGameQueriesFit n A.1.run → AuthAdvLinkSpqr S RD b w (reds b w n) A

/-- Conditional `Form1KeyIndForAbstract` from `KeyIndUnboundedRAMHyps`. -/
theorem pqxdhKeyIndForAbstract_of_hyps {D_red : ℕ} {S : Setup} {RD : KeyIndReductionFamily S}
    {advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (H : KeyIndUnboundedRAMHyps D_red S RD advOK) (hB : PqxdhKeyIndReductionBoundδ S RD)
    (hAdv : ∀ b oa, KeyIndAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    Form1KeyIndForAbstract D_red S := by
  intro b w n hs
  refine ⟨(H.reds b w n).sig, (H.reds b w n).gdh, (H.reds b w n).shcr,
    ((H.sigRes b w n hs).weaken_advOK (hAdv b)).ok_sig _,
    ((H.gdhRes b w n hs).weaken_advOK (hAdv b)).ok_gdh _,
    ((H.shcrRes b w n hs).weaken_advOK (hAdv b)).ok,
    fun A hA => ?_⟩
  refine ⟨sigAdvOf_bounded _ _ _ _ _ _ _ _, shcrAdvOf_bounded _ _ _ _ _ _,
    gdhAdvOf_bounded _ _ _ _ _ _ _ _, fun P hP hSpqr δ hδ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H.link b w n hs A hA P hP hSpqr
  refine (hB P hP δ hδ b A).trans_eq ?_
  rw [← h1, ← h2, ← h3]
  rfl

/-- Conditional `Form1Auth1KeyForAbstract` from `Auth1KeyUnboundedRAMHyps`. -/
theorem pqxdhAuth1KeyForAbstract_of_hyps {D_red : ℕ} {S : Setup} {RD : Auth1KeyReductionFamily S}
    {advOK : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (H : Auth1KeyUnboundedRAMHyps D_red S RD advOK) (hB : PqxdhAuth1KeyReductionBoundδ S RD)
    (hAdv : ∀ b oa, AuthAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    Form1Auth1KeyForAbstract D_red S := by
  intro b w n hs
  refine ⟨(H.reds b w n).sig, (H.reds b w n).gdhSend, (H.reds b w n).gdhRecv,
    (H.reds b w n).ckSend, (H.reds b w n).ckRecv,
    (H.reds b w n).mkSend, (H.reds b w n).mkRecv,
    (H.reds b w n).int, (H.reds b w n).shcr, (H.reds b w n).cpa,
    ((H.sigRes b w n hs).weaken_advOK (hAdv b)).ok_sig _,
    ((H.gdhSendRes b w n hs).weaken_advOK (hAdv b)).ok_gdh _,
    ((H.gdhRecvRes b w n hs).weaken_advOK (hAdv b)).ok_gdh _,
    ((H.shcrRes b w n hs).weaken_advOK (hAdv b)).ok,
    ((H.ckSendRes b w n hs).weaken_advOK (hAdv b)).ok_ck _,
    ((H.ckRecvRes b w n hs).weaken_advOK (hAdv b)).ok_ck _,
    ((H.mkSendRes b w n hs).weaken_advOK (hAdv b)).ok_mk _,
    ((H.mkRecvRes b w n hs).weaken_advOK (hAdv b)).ok_mk _,
    ((H.cpaRes b w n hs).weaken_advOK (hAdv b)).ok,
    ((H.intRes b w n hs).weaken_advOK (hAdv b)).ok_int _, fun A hA => ?_⟩
  refine ⟨sigAdvOf_bounded _ _ _ _ _ _ _ _, shcrAdvOf_bounded _ _ _ _ _ _,
    gdhAdvOf_bounded _ _ _ _ _ _ _ _, gdhAdvOf_bounded _ _ _ _ _ _ _ _,
    ckAdvOf_bounded _ _ _ _ _ _, ckAdvOf_bounded _ _ _ _ _ _,
    mkAdvOf_bounded _ _ _ _ _ _ _, mkAdvOf_bounded _ _ _ _ _ _ _,
    cpaAdvOf_bounded _ _ _ _ _ _, intAdvOf_bounded _ _ _ _ _ _ _, fun P hP hSpqr δ hδ => ?_⟩
  obtain ⟨h1, h2, h3a, h3b, h4a, h4b, h5a, h5b, h6, h7⟩ := H.link b w n hs A hA P hP hSpqr
  refine (hB P hP δ hδ b A).trans_eq ?_
  rw [← h1, ← h2, ← h3a, ← h3b, ← h4a, ← h4b, ← h5a, ← h5b, ← h6, ← h7]
  rfl

/-- Kind-split instantiation of `Form1KeyIndForAbstract` via `pqxdhKeyInd1KeyKindCostedSims`. -/
theorem pqxdhKeyIndForAbstract_of_kindHyps (D_red : ℕ) (S : Setup)
    {advOK : QueryBudget → OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (H : KeyIndUnboundedRAMHyps D_red S (pqxdhKeyInd1KeyKindCostedSims S).eval advOK)
    (hAdv : ∀ b oa, KeyIndAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    Form1KeyIndForAbstract D_red S :=
  pqxdhKeyIndForAbstract_of_hyps H (pqxdhKeyInd1KeyKindCostedSims_securityδ S) hAdv

/-- Kind-split instantiation of `Form1Auth1KeyForAbstract` via `auth1KeyKindDslFamily`. -/
theorem pqxdhAuth1KeyForAbstract_of_kindHyps (D_red : ℕ) (S : Setup)
    {advOK : QueryBudget → OracleComp (unifSpec + authSpec S) Bool → Prop}
    (H : Auth1KeyUnboundedRAMHyps D_red S (auth1KeyKindDslFamily S).R.eval advOK)
    (hAdv : ∀ b oa, AuthAdvOK S b oa → advOK b oa :=
      by intro _ _ h; first | exact h | trivial) :
    Form1Auth1KeyForAbstract D_red S :=
  pqxdhAuth1KeyForAbstract_of_hyps H (auth1KeyKind_boundδ S) hAdv

end Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
