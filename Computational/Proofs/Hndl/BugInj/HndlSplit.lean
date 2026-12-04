/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Specifications.Pqxdh.Game
public import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Post-Quantum HNDL Conditional-Disproof Split & Spec Bridge (`HndlSplit`)

**Checked by Lean.** Binary- and model-independent conditional-disproof infrastructure for
post-quantum Harvest-Now-Decrypt-Later (HNDL) key indistinguishability of PQXDH handshakes
(`useRo = false`, `.revealDhSecrets` enabled):

1. **HNDL key-indistinguishability game (`pqxdhHndlKeyIndExpForHandshake`,
   `HndlKeyIndAdvantageFor`):** wraps any candidate handshake oracle `ki` with the post-quantum
   freshness predicate (`isKeyIndInitStillFresh P false`, `isKeyIndRespStillFresh P false`,
   requiring an honestly generated Kyber-1024 PQSPK while permitting `.revealDhSecrets`).
2. **Post-quantum primitive assumptions (`KemIndCca`, `HkdfPrf`, `KemDeltaCorrect`,
   `HndlCollisionBound`):** standard-model post-quantum assumptions with **no classical X25519
   Diffie-Hellman (Gap-DH / CDH / DDH) assumption** and no random-oracle HKDF assumption.
3. **Minimal HNDL attack profile `piMinHndl`:** 2 principals (Alice, Bob), 1 responder SPK+PQSPK
   bundle, 0 OPKs, 1 honest initiator session, 1 `.revealDhSecrets` query, 1 `.testSession` query,
   total budget `6` online queries (`0` RO queries), and distinguishing threshold `1 / 4`.
4. **Conservative `StandardHndlHard` bounds:** `≤ 2^-40` for `KemIndCca` and `HkdfPrf`, `≤ 2^-20`
   for `δ_kem` and public-key collisions.
5. **One-time quantitative bridge `hndlSpecBridge` and generic conditional-disproof combinator
   `cond_disproof_hndl_piMin`:** proves the exact concrete arithmetic bound
   `42 / 2^20 + 12 / 2^40 < 1 / 2^14 < 1 / 4` (serving as a quantitative non-vacuity audit) and
   combines any `piMinHndl`-bounded attack achieving advantage `> 1 / 4` with `StandardHndlHard` to
   refute `HndlSecure` for the candidate/mutant handshake.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.BugInj.HndlSplit

open OracleComp OracleSpec
open scoped ENNReal
open SignalPqxdh (
  Bytes DRKey Primitives Setup QueryBudget KeyIndQuery KeyIndResponse keyIndSpec KeyIndState
  KeyIndAdversary PrincipalEntry QueryBounded PrimBaseSpec isPrimQuery primBaseImpl
  pqxdhKeyIndImpl isKeyIndInitStillFresh isKeyIndRespStillFresh isKeyIndSendQuery
  sampleScalar32 sampleCoins32 sampleBytes32 sampleDRKey96 sampleKemKeyGen kyberCtLen
  KemDeltaCorrect CryptoWellFormedPrimitivesδ
)

/-! ## 1. Post-quantum HNDL key-indistinguishability experiment -/

/-- Honest one-key standard-model HNDL oracle (`useRo = false`, `.revealDhSecrets` enabled):
    single-scalar X25519/XEdDSA identities as in `pqxdhKeyIndImpl1KeyReal`, `.roQuery` disabled,
    and `.revealDhSecrets` returning all honestly generated X25519 secret scalars. -/
@[expose] def pqxdhHndlKeyIndImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .initPrin u => do
    let st ← get
    if st.principals.any (fun (idx, _) => idx == u.val) then
      return .noneResp
    let secIKA0 ← liftM sampleScalar32
    let ikAPk := P.x25519Base secIKA0
    let entry : PrincipalEntry :=
      { secIKA0 := secIKA0, ikAPk := ikAPk,
        secIKAsign := secIKA0, ikSignPk := ikAPk, corrupted := false }
    set { st with principals := (u.val, entry) :: st.principals }
    return .initPrinResp ikAPk ikAPk
  | q => pqxdhKeyIndImpl false S P q

/-- Post-quantum HNDL key-indistinguishability experiment over an arbitrary candidate handshake
    oracle `ki`: starts from `KeyIndState.empty S secb` and evaluates post-quantum freshness
    (`useRo = false`: tested initiator sessions require `s.fresh && s.pqspkHonest`, while
    `.revealDhSecrets` does not invalidate freshness). -/
@[expose] def pqxdhHndlKeyIndExpForHandshake (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  let allTestedClean :=
    finalSt.sessions.all (fun s =>
      !s.tested ||
        isKeyIndInitStillFresh P false finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
    finalSt.respSessions.all (fun r =>
      !r.tested ||
        isKeyIndRespStillFresh P false finalSt.principals finalSt.spkBundles finalSt.sessions r)
  if !allTestedClean then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- Distinguishing advantage (`boolBias`) of `A` against candidate handshake oracle `ki` in the
    post-quantum HNDL game. -/
@[expose] noncomputable def HndlKeyIndAdvantageFor (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhHndlKeyIndExpForHandshake S P ki A].boolBias

/-- Distinguishing advantage of `A` against the honest one-key PQXDH HNDL oracle. -/
@[expose] noncomputable def HndlKeyIndAdvantage (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  HndlKeyIndAdvantageFor S P (pqxdhHndlKeyIndImpl1Key S P) A

/-! ## 2. Post-quantum primitive assumptions (`KemIndCca`, `HkdfPrf`, `HndlCollisionBound`) -/

/-- Decapsulation oracle query in the Kyber-1024 IND-CCA2 game. -/
inductive KemCcaQuery where
  | decaps (ct : Bytes)
  deriving DecidableEq, Repr

/-- VCVio `OracleSpec` for the Kyber-1024 IND-CCA2 decapsulation oracle. -/
@[expose, reducible] def kemCcaSpec : OracleSpec KemCcaQuery := fun _ => Option Bytes

/-- Predicate selecting decapsulation queries on `PrimBaseSpec + kemCcaSpec`. -/
@[expose] def isKemDecQuery : ((ℕ ⊕ SignalPqxdh.PrimQuery) ⊕ KemCcaQuery) → Bool
  | .inr _ => true
  | .inl _ => false

/-- Adversary against Kyber-1024 IND-CCA2 carrying decapsulation and primitive-oracle budgets. -/
structure KemIndCcaAdv where
  run    : Bytes → Bytes → Bytes → OracleComp (PrimBaseSpec + kemCcaSpec) Bool
  q_dec  : Nat
  q_prim : Nat

/-- Query-budget compliance predicate for a `KemIndCcaAdv`. -/
@[expose] def KemIndCcaAdv.Bounded (A : KemIndCcaAdv) : Prop :=
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => isKemDecQuery q = true) A.q_dec) ∧
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => isPrimQuery q = true) A.q_prim)

/-- Kyber-1024 IND-CCA2 experiment: encapsulates to a fresh key pair, gives `A` the challenge
    ciphertext with either the real shared secret (`b = true`) or a uniform 32-byte key
    (`b = false`), answers decapsulation queries for `kyberCtLen`-byte ciphertexts other than
    `ctStar`, and checks whether `A`'s guess equals `b` (flipping a fair coin on encapsulation
    failure). -/
@[expose] noncomputable def kemIndCcaExp (P : Primitives) (A : KemIndCcaAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (pk, sk) ← sampleKemKeyGen P
  let r ← sampleCoins32
  let some (ss0, ctStar) := P.kemEncaps pk r | do let coin ← $ᵗ Bool; return coin
  let ss1 ← sampleBytes32
  let ssStar := if b then ss0 else ss1
  let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
    if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
  let b' ← simulateQ (primBaseImpl P + decImpl) (A.run pk ctStar ssStar)
  return (b' == b)

/-- IND-CCA2 distinguishing advantage (`boolBias`) of `A` against `P`'s KEM. -/
@[expose] noncomputable def KemIndCca (P : Primitives) (A : KemIndCcaAdv) : ℝ≥0∞ :=
  𝒟[kemIndCcaExp P A].boolBias

/-- Worst-case KEM IND-CCA2 insecurity over an adversary class `C_kem`. -/
@[expose] noncomputable def InSecKemIndCca (P : Primitives)
    (C_kem : KemIndCcaAdv → Prop) : ℝ≥0∞ :=
  ⨆ (A : KemIndCcaAdv) (_ : C_kem A), KemIndCca P A

/-- Query to the standard-model `HkdfPrf` oracle: supply the X25519-derived IKM prefix
    (`F_X25519 ‖ dh1 ‖ dh2 ‖ dh3 [‖ dh4]`) and receive either `P.hkdfDerive96 (ikmPrefix ++ ss)`
    (real world) or a lazily-cached uniform 96-byte `DRKey` (ideal world). -/
inductive HkdfPrfQuery where
  | eval (ikmPrefix : Bytes)
  deriving DecidableEq, Repr

/-- VCVio `OracleSpec` for the standard-model `HkdfPrf` oracle. -/
@[expose, reducible] def hkdfPrfSpec : OracleSpec HkdfPrfQuery := fun _ => DRKey

/-- Predicate selecting PRF oracle queries on `PrimBaseSpec + hkdfPrfSpec`. -/
@[expose] def isHkdfPrfQuery : ((ℕ ⊕ SignalPqxdh.PrimQuery) ⊕ HkdfPrfQuery) → Bool
  | .inr _ => true
  | .inl _ => false

/-- Adversary against standard-model PRF security of `P.hkdfDerive96` keyed by a uniform 32-byte
    KEM shared secret `ss`. -/
structure HkdfPrfAdv where
  run    : OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance predicate for an `HkdfPrfAdv`. -/
@[expose] def HkdfPrfAdv.Bounded (A : HkdfPrfAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => isHkdfPrfQuery q = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Standard-model PRF experiment for `P.hkdfDerive96 (· ++ ss)` keyed by a uniform 32-byte
    shared secret `ss`. -/
@[expose] noncomputable def hkdfPrfExp (P : Primitives) (A : HkdfPrfAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ss ← sampleBytes32
  let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (Bytes × DRKey)) ProbComp) := fun (.eval pfx) => do
    if b then
      return P.hkdfDerive96 (pfx ++ ss)
    else
      let cache ← get
      match cache.find? (fun (x, _) => x == pfx) with
      | some (_, dk) => return dk
      | none =>
        let dk ← liftM sampleDRKey96
        set ((pfx, dk) :: cache)
        return dk
  let fullImpl := (primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + prfImpl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- Standard-model PRF distinguishing advantage (`boolBias`) of `A` against `P.hkdfDerive96`. -/
@[expose] noncomputable def HkdfPrf (P : Primitives) (A : HkdfPrfAdv) : ℝ≥0∞ :=
  𝒟[hkdfPrfExp P A].boolBias

/-- Worst-case `HkdfPrf` insecurity over an adversary class `C_hkdf`. -/
@[expose] noncomputable def InSecHkdfPrf (P : Primitives)
    (C_hkdf : HkdfPrfAdv → Prop) : ℝ≥0∞ :=
  ⨆ (A : HkdfPrfAdv) (_ : C_hkdf A), HkdfPrf P A

/-- Public-key collision bound `ε_coll` covering both X25519 keys (modulo `pow8`) and Kyber-1024
    PQSPK public keys. -/
@[expose] def HndlCollisionBound (P : Primitives) (ε_coll : ℝ≥0∞) : Prop :=
  (∀ targetPk : Bytes,
    𝒟[do
      let sk ← sampleScalar32
      pure (P.pow8 (P.x25519Base sk) == P.pow8 targetPk)] {true} ≤ ε_coll) ∧
  (∀ targetPk : Bytes,
    𝒟[do
      let (pk, _) ← sampleKemKeyGen P
      pure (pk == targetPk)] {true} ≤ ε_coll)

theorem hndlCollisionBound_mono {P : Primitives} {ε₁ ε₂ : ℝ≥0∞}
    (h : HndlCollisionBound P ε₁) (hle : ε₁ ≤ ε₂) : HndlCollisionBound P ε₂ :=
  ⟨fun t => (h.1 t).trans hle, fun t => (h.2 t).trans hle⟩

theorem hndlCollisionBound_of_cwf {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) :
    HndlCollisionBound P (1 / (2 : ℝ≥0∞) ^ 250) := by
  refine ⟨hP.ec_coll_bound, fun targetPk => (hP.kem_coll_bound targetPk).trans ?_⟩
  have hpow : (2 : ℝ≥0∞) ^ 250 ≤ (2 : ℝ≥0∞) ^ 255 := by
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact ENNReal.div_le_div_left hpow 1

theorem hndlCollisionBound_standard_of_cwf {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) :
    HndlCollisionBound P (1 / (2 : ℝ≥0∞) ^ 20) := by
  refine hndlCollisionBound_mono (hndlCollisionBound_of_cwf hP) ?_
  have hpow : (2 : ℝ≥0∞) ^ 20 ≤ (2 : ℝ≥0∞) ^ 250 := by
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact ENNReal.div_le_div_left hpow 1

/-! ## 3. Closed-form post-quantum HNDL bound and `HndlSecure` -/

/-- Closed-form post-quantum HNDL key-indistinguishability upper bound from KEM δ-correctness
    (`kemDecapsFailureTerm`), pairwise public-key / session collisions (`ε_coll`), Kyber-1024
    IND-CCA2 (`ε_kem_cca`), and standard-model HKDF-PRF (`ε_hkdf_prf`) — **with zero classical
    X25519 DH or XEdDSA terms**. -/
@[expose] noncomputable def pqxdhHndlBound
    (S : Setup)
    (δ_kem ε_coll ε_kem_cca ε_hkdf_prf : ℝ≥0∞) : ℝ≥0∞ :=
  SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
  ((S.N_dh * (S.N_dh - 1) + S.N_spk_tot * (S.N_spk_tot - 1) +
    S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) * ε_coll +
  2 * (S.N_spk_tot : ℝ≥0∞) * (S.N_send_tot : ℝ≥0∞) * ε_kem_cca +
  2 * (S.N_send_tot : ℝ≥0∞) * ε_hkdf_prf

theorem pqxdhHndlBound_mono {S : Setup}
    {δ₁ δ₂ c₁ c₂ k₁ k₂ h₁ h₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) (hc : c₁ ≤ c₂) (hk : k₁ ≤ k₂) (hh : h₁ ≤ h₂) :
    pqxdhHndlBound S δ₁ c₁ k₁ h₁ ≤ pqxdhHndlBound S δ₂ c₂ k₂ h₂ := by
  unfold pqxdhHndlBound SignalPqxdh.Security.kemDecapsFailureTerm
  gcongr

/-- Post-quantum HNDL security claim for a candidate handshake oracle `ki` against all
    `b`-bounded adversaries in game class `C_game`, relative to post-quantum primitive adversary
    classes `(C_kem, C_hkdf)` (model-independent: instantiable by Word-RAM, ReductionDsl, or
    arbitrary concrete cost classes). -/
@[expose] def HndlSecureInClass (S : Setup) (b : QueryBudget) (P : Primitives)
    (C_game : KeyIndAdversary S → Prop)
    (C_kem : KemIndCcaAdv → Prop)
    (C_hkdf : HkdfPrfAdv → Prop)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)) : Prop :=
  ∀ (δ_kem ε_coll : ℝ≥0∞),
    KemDeltaCorrect P δ_kem →
    HndlCollisionBound P ε_coll →
    ∀ (A : KeyIndAdversary S),
      QueryBounded A b →
      C_game A →
      HndlKeyIndAdvantageFor S P ki A ≤
        pqxdhHndlBound S δ_kem ε_coll (InSecKemIndCca P C_kem) (InSecHkdfPrf P C_hkdf)

/-- Unrestricted-class post-quantum HNDL security claim for candidate handshake oracle `ki`
    against every `b`-bounded `KeyIndAdversary S`. -/
@[expose] def HndlSecure (S : Setup) (b : QueryBudget) (P : Primitives)
    (C_kem : KemIndCcaAdv → Prop)
    (C_hkdf : HkdfPrfAdv → Prop)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)) : Prop :=
  HndlSecureInClass S b P (fun _ => True) C_kem C_hkdf ki

theorem hndlSecure_imp_inClass {S : Setup} {b : QueryBudget} {P : Primitives}
    {C_game : KeyIndAdversary S → Prop}
    {C_kem : KemIndCcaAdv → Prop} {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (h : HndlSecure S b P C_kem C_hkdf ki) :
    HndlSecureInClass S b P C_game C_kem C_hkdf ki :=
  fun δ_kem ε_coll hδ hc A hB _ => h δ_kem ε_coll hδ hc A hB trivial

/-- Any reduction-witnessed HNDL security proof (producing concrete `R_kem ∈ C_kem` and
    `R_hkdf ∈ C_hkdf` per adversary) immediately satisfies `HndlSecureInClass`. -/
theorem hndlSecureInClass_of_reductions {S : Setup} {b : QueryBudget} {P : Primitives}
    {C_game : KeyIndAdversary S → Prop}
    {C_kem : KemIndCcaAdv → Prop} {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hRed : ∀ (δ_kem ε_coll : ℝ≥0∞),
      KemDeltaCorrect P δ_kem →
      HndlCollisionBound P ε_coll →
      ∀ (A : KeyIndAdversary S),
        QueryBounded A b →
        C_game A →
        ∃ (R_kem : KemIndCcaAdv) (R_hkdf : HkdfPrfAdv),
          C_kem R_kem ∧ C_hkdf R_hkdf ∧
          HndlKeyIndAdvantageFor S P ki A ≤
            pqxdhHndlBound S δ_kem ε_coll (KemIndCca P R_kem) (HkdfPrf P R_hkdf)) :
    HndlSecureInClass S b P C_game C_kem C_hkdf ki := by
  intro δ_kem ε_coll hδ hc A hB hG
  obtain ⟨R_kem, R_hkdf, hCk, hCh, hAdv⟩ := hRed δ_kem ε_coll hδ hc A hB hG
  refine hAdv.trans (pqxdhHndlBound_mono le_rfl le_rfl ?_ ?_)
  · exact le_iSup₂_of_le R_kem hCk le_rfl
  · exact le_iSup₂_of_le R_hkdf hCh le_rfl

/-! ## 4. Minimal post-quantum HNDL attack profile `piMinHndl` & `StandardHndlHard` -/

/-- Query predicate selecting `.genSPK` queries on `unifSpec + keyIndSpec S`. -/
@[expose] def isKeyIndGenSpkQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.genSPK _ _) => True
  | _                  => False

instance {S : Setup} : DecidablePred (@isKeyIndGenSpkQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndGenSpkQuery]; infer_instance
  · cases q <;> simp only [isKeyIndGenSpkQuery] <;> infer_instance

/-- Query predicate selecting `.revealDhSecrets` queries on `unifSpec + keyIndSpec S`. -/
@[expose] def isKeyIndRevealDhQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr .revealDhSecrets => True
  | _                     => False

instance {S : Setup} : DecidablePred (@isKeyIndRevealDhQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndRevealDhQuery]; infer_instance
  · cases q <;> simp only [isKeyIndRevealDhQuery] <;> infer_instance

/-- Query predicate selecting `.testSession` queries on `unifSpec + keyIndSpec S`. -/
@[expose] def isKeyIndTestQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.testSession _) => True
  | _                     => False

instance {S : Setup} : DecidablePred (@isKeyIndTestQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndTestQuery]; infer_instance
  · cases q <;> simp only [isKeyIndTestQuery] <;> infer_instance

/-- Parameter profile for a post-quantum HNDL conditional-disproof attack. -/
structure HndlAttackProfile where
  setup      : Setup
  budget     : QueryBudget
  q_spk      : Nat
  q_send     : Nat
  q_revealDh : Nat
  q_test     : Nat
  threshold  : ℝ≥0∞

/-- An adversary `A` respects profile `π` when it satisfies `QueryBounded A π.budget` together with
    explicit per-oracle bounds on `.genSPK`, initiate/send, `.revealDhSecrets`, and
    `.testSession`. -/
@[expose] def HndlProfileBounded (π : HndlAttackProfile) (A : KeyIndAdversary π.setup) : Prop :=
  QueryBounded A π.budget ∧
  OracleComp.IsQueryBoundP A.run isKeyIndGenSpkQuery π.q_spk ∧
  OracleComp.IsQueryBoundP A.run isKeyIndSendQuery π.q_send ∧
  OracleComp.IsQueryBoundP A.run isKeyIndRevealDhQuery π.q_revealDh ∧
  OracleComp.IsQueryBoundP A.run isKeyIndTestQuery π.q_test

/-- Minimal setup for `piMinHndl`: 2 honest principals, 1 SPK+PQSPK bundle per principal,
    0 OPKs, 0 responder sessions, 1 No-OPK initiator session slot per principal. -/
@[expose] def piMinHndlSetup : Setup :=
  { N_id          := 2
    N_recv        := 1
    N_opk         := 0
    N_no_opk      := 0
    N_send_opk    := 0
    N_send_no_opk := 1 }

/-- Minimal query budget for `piMinHndl`: 0 RO queries, 6 total online queries
    (`2 × initPrin + 1 × genSPK + 1 × initiateNoOPK + 1 × revealDhSecrets + 1 × testSession`). -/
@[expose] def piMinHndlBudget : QueryBudget :=
  { q_ro     := 0
    q_roRoot := 0
    q_total  := 6
    q_on     := 6 }

/-- Minimal post-quantum HNDL attack profile `piMinHndl`:
    2 principals, 1 responder SPK+PQSPK, 0 OPKs, 1 honest session, 1 `.revealDhSecrets` query,
    1 `.testSession` query, and distinguishing advantage threshold `1 / 4`. -/
@[expose] noncomputable def piMinHndl : HndlAttackProfile :=
  { setup      := piMinHndlSetup
    budget     := piMinHndlBudget
    q_spk      := 1
    q_send     := 1
    q_revealDh := 1
    q_test     := 1
    threshold  := (1 : ℝ≥0∞) / 4 }

/-- Conservative post-quantum HNDL hardness assumptions (`StandardHndlHard`):
    - `KemIndCca ≤ 2^-40` over `C_kem`,
    - `HkdfPrf ≤ 2^-40` over `C_hkdf`,
    - `KemDeltaCorrect P (2^-20)` (`δ_kem ≤ 2^-20`),
    - `HndlCollisionBound P (2^-20)` (`ε_coll ≤ 2^-20`).
    Contains **no classical X25519 Diffie-Hellman assumption**. -/
@[expose] def StandardHndlHard (P : Primitives)
    (C_kem : KemIndCcaAdv → Prop)
    (C_hkdf : HkdfPrfAdv → Prop) : Prop :=
  (∀ A, C_kem A → KemIndCca P A ≤ 1 / (2 : ℝ≥0∞) ^ 40) ∧
  (∀ A, C_hkdf A → HkdfPrf P A ≤ 1 / (2 : ℝ≥0∞) ^ 40) ∧
  KemDeltaCorrect P (1 / (2 : ℝ≥0∞) ^ 20) ∧
  HndlCollisionBound P (1 / (2 : ℝ≥0∞) ^ 20)

theorem inSecKemIndCca_le_of_standardHndlHard {P : Primitives}
    {C_kem : KemIndCcaAdv → Prop} {C_hkdf : HkdfPrfAdv → Prop}
    (hHard : StandardHndlHard P C_kem C_hkdf) :
    InSecKemIndCca P C_kem ≤ 1 / (2 : ℝ≥0∞) ^ 40 :=
  iSup₂_le hHard.1

theorem inSecHkdfPrf_le_of_standardHndlHard {P : Primitives}
    {C_kem : KemIndCcaAdv → Prop} {C_hkdf : HkdfPrfAdv → Prop}
    (hHard : StandardHndlHard P C_kem C_hkdf) :
    InSecHkdfPrf P C_hkdf ≤ 1 / (2 : ℝ≥0∞) ^ 40 :=
  iSup₂_le hHard.2.1

/-! ## 5. Quantitative non-vacuity audit, `hndlSpecBridge`, and `cond_disproof_hndl_piMin` -/

theorem piMinHndl_setup_counts :
    piMinHndlSetup.N_spk_tot = 2 ∧
    piMinHndlSetup.N_opk_tot = 0 ∧
    piMinHndlSetup.N_recv_tot = 0 ∧
    piMinHndlSetup.N_send_tot = 2 ∧
    piMinHndlSetup.N_sess_tot = 2 ∧
    piMinHndlSetup.N_dh = 6 := by
  decide

/-- Exact concrete value of `pqxdhHndlBound` at `piMinHndl` under `StandardHndlHard`:
    `8 / 2^20 (δ_kem) + 34 / 2^20 (collisions) + 8 / 2^40 (KemIndCca) + 4 / 2^40 (HkdfPrf)
     = 42 / 2^20 + 12 / 2^40`. -/
theorem pqxdhHndlBound_piMinHndl_exact :
    pqxdhHndlBound piMinHndl.setup
      (1 / (2 : ℝ≥0∞) ^ 20) (1 / (2 : ℝ≥0∞) ^ 20)
      (1 / (2 : ℝ≥0∞) ^ 40) (1 / (2 : ℝ≥0∞) ^ 40) =
    (42 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 + (12 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 40 := by
  unfold pqxdhHndlBound SignalPqxdh.Security.kemDecapsFailureTerm piMinHndl
  have hc := piMinHndl_setup_counts
  simp only [hc.1, hc.2.2.2.1, hc.2.2.2.2.2, Nat.cast_ofNat]
  have h1 : (2 : ℝ≥0∞) * 2 * 2 * (1 / (2 : ℝ≥0∞) ^ 20) = (8 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 := by
    rw [mul_one_div]; norm_num
  have h2 : (((6 * (6 - 1) + 2 * (2 - 1) + 2 * (2 - 1) : ℕ) : ℝ≥0∞)) * (1 / (2 : ℝ≥0∞) ^ 20) =
      (34 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 := by
    rw [mul_one_div]; norm_num
  have h3 : (2 : ℝ≥0∞) * 2 * 2 * (1 / (2 : ℝ≥0∞) ^ 40) = (8 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 40 := by
    rw [mul_one_div]; norm_num
  have h4 : (2 : ℝ≥0∞) * 2 * (1 / (2 : ℝ≥0∞) ^ 40) = (4 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 40 := by
    rw [mul_one_div]; norm_num
  rw [h1, h2, h3, h4, ← ENNReal.add_div, add_assoc, ← ENNReal.add_div]
  norm_num

/-- Quantitative non-vacuity audit: the `piMinHndl` HNDL bound under `StandardHndlHard` is
    strictly below `2^-14` (`≈ 6.1 × 10^-5`), over `4000×` smaller than `1 / 4`. -/
theorem pqxdhHndlBound_piMinHndl_lt_two_pow_neg14 :
    pqxdhHndlBound piMinHndl.setup
      (1 / (2 : ℝ≥0∞) ^ 20) (1 / (2 : ℝ≥0∞) ^ 20)
      (1 / (2 : ℝ≥0∞) ^ 40) (1 / (2 : ℝ≥0∞) ^ 40) <
    (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 14 := by
  rw [pqxdhHndlBound_piMinHndl_exact]
  have h20_ne0 : (2 : ℝ≥0∞) ^ 20 ≠ 0 := by positivity
  have h20_top : (2 : ℝ≥0∞) ^ 20 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h14_ne0 : (2 : ℝ≥0∞) ^ 14 ≠ 0 := by positivity
  have h14_top : (2 : ℝ≥0∞) ^ 14 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h40_ne0 : (2 : ℝ≥0∞) ^ 40 ≠ 0 := by positivity
  have h40_top : (2 : ℝ≥0∞) ^ 40 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have h12 : (12 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 40 ≤ (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl h40_ne0) (Or.inl h40_top)]
    have hsplit : (2 : ℝ≥0∞) ^ 40 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 20 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc, ENNReal.div_mul_cancel h20_ne0 h20_top, one_mul]
    norm_num
  calc (42 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 + (12 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 40
      ≤ (42 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 + (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 := by gcongr
    _ = (43 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 := by rw [← ENNReal.add_div]; norm_num
    _ < (64 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 :=
        ENNReal.div_lt_div_right h20_ne0 h20_top (by norm_num)
    _ = (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 14 := by
        rw [show (64 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 20 = (64 * 1) / (64 * (2 : ℝ≥0∞) ^ 14) by norm_num,
          ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]

/-- Quantitative audit: the `piMinHndl` HNDL bound under `StandardHndlHard` is strictly less than
    `piMinHndl.threshold = 1 / 4`. -/
theorem pqxdhHndlBound_piMinHndl_lt_quarter :
    pqxdhHndlBound piMinHndl.setup
      (1 / (2 : ℝ≥0∞) ^ 20) (1 / (2 : ℝ≥0∞) ^ 20)
      (1 / (2 : ℝ≥0∞) ^ 40) (1 / (2 : ℝ≥0∞) ^ 40) <
    piMinHndl.threshold := by
  refine pqxdhHndlBound_piMinHndl_lt_two_pow_neg14.trans ?_
  change (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 14 < (1 : ℝ≥0∞) / 4
  rw [one_div, one_div]
  exact ENNReal.inv_lt_inv.mpr (by norm_num)

/-- **One-time, model-independent post-quantum HNDL spec bridge (`hndlSpecBridge_inClass`):**
    any handshake `ki` satisfying `HndlSecureInClass` together with `StandardHndlHard` bounds
    every `piMinHndl`-bounded adversary `A ∈ C_game` to distinguishing advantage `≤ 1 / 4`. -/
theorem hndlSpecBridge_inClass
    {P : Primitives}
    {C_game : KeyIndAdversary piMinHndl.setup → Prop}
    {C_kem : KemIndCcaAdv → Prop}
    {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec piMinHndl.setup) (StateT (KeyIndState piMinHndl.setup) ProbComp)}
    (hSec : HndlSecureInClass piMinHndl.setup piMinHndl.budget P C_game C_kem C_hkdf ki)
    (hHard : StandardHndlHard P C_kem C_hkdf)
    {A : KeyIndAdversary piMinHndl.setup}
    (hA : HndlProfileBounded piMinHndl A)
    (hAGame : C_game A) :
    HndlKeyIndAdvantageFor piMinHndl.setup P ki A ≤ piMinHndl.threshold := by
  have h1 := hSec (1 / (2 : ℝ≥0∞) ^ 20) (1 / (2 : ℝ≥0∞) ^ 20) hHard.2.2.1 hHard.2.2.2 A hA.1 hAGame
  refine (h1.trans ?_).trans pqxdhHndlBound_piMinHndl_lt_quarter.le
  exact pqxdhHndlBound_mono le_rfl le_rfl
    (inSecKemIndCca_le_of_standardHndlHard hHard)
    (inSecHkdfPrf_le_of_standardHndlHard hHard)

/-- **One-time, binary/model-independent post-quantum HNDL spec bridge (`hndlSpecBridge`):**
    any scheme satisfying `HndlSecure` + `StandardHndlHard` limits every `piMinHndl`-bounded
    attacker to distinguishing advantage `≤ 1 / 4`. -/
theorem hndlSpecBridge
    {P : Primitives}
    {C_kem : KemIndCcaAdv → Prop}
    {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec piMinHndl.setup) (StateT (KeyIndState piMinHndl.setup) ProbComp)}
    (hSec : HndlSecure piMinHndl.setup piMinHndl.budget P C_kem C_hkdf ki)
    (hHard : StandardHndlHard P C_kem C_hkdf)
    {A : KeyIndAdversary piMinHndl.setup}
    (hA : HndlProfileBounded piMinHndl A) :
    HndlKeyIndAdvantageFor piMinHndl.setup P ki A ≤ piMinHndl.threshold :=
  hndlSpecBridge_inClass hSec hHard hA trivial

/-- **Generic post-quantum HNDL conditional-disproof combinator (class-parameterized):**
    if a `piMinHndl`-bounded attacker `Astar ∈ C_game` achieves distinguishing advantage `> 1 / 4`
    against candidate/mutant handshake `ki`, then `StandardHndlHard` implies
    `¬ HndlSecureInClass ... ki`. -/
theorem cond_disproof_hndl_piMin_inClass
    {P : Primitives}
    {C_game : KeyIndAdversary piMinHndl.setup → Prop}
    {C_kem : KemIndCcaAdv → Prop}
    {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec piMinHndl.setup) (StateT (KeyIndState piMinHndl.setup) ProbComp)}
    (Astar : KeyIndAdversary piMinHndl.setup)
    (hAstar : HndlProfileBounded piMinHndl Astar)
    (hAstarGame : C_game Astar)
    (hAdv : piMinHndl.threshold < HndlKeyIndAdvantageFor piMinHndl.setup P ki Astar) :
    StandardHndlHard P C_kem C_hkdf →
      ¬ HndlSecureInClass piMinHndl.setup piMinHndl.budget P C_game C_kem C_hkdf ki := by
  intro hHard hSec
  exact not_lt_of_ge (hndlSpecBridge_inClass hSec hHard hAstar hAstarGame) hAdv

/-- **Generic post-quantum HNDL conditional-disproof combinator (`cond_disproof_hndl_piMin`):**
    `(1/4 < Adv(mutant, A*)) → StandardHndlHard → ¬ HndlSecure(mutant)`. -/
theorem cond_disproof_hndl_piMin
    {P : Primitives}
    {C_kem : KemIndCcaAdv → Prop}
    {C_hkdf : HkdfPrfAdv → Prop}
    {ki : QueryImpl (keyIndSpec piMinHndl.setup) (StateT (KeyIndState piMinHndl.setup) ProbComp)}
    (Astar : KeyIndAdversary piMinHndl.setup)
    (hAstar : HndlProfileBounded piMinHndl Astar)
    (hAdv : piMinHndl.threshold < HndlKeyIndAdvantageFor piMinHndl.setup P ki Astar) :
    StandardHndlHard P C_kem C_hkdf →
      ¬ HndlSecure piMinHndl.setup piMinHndl.budget P C_kem C_hkdf ki :=
  cond_disproof_hndl_piMin_inClass Astar hAstar trivial hAdv

/-! ## 6. Non-vacuity witness for `StandardHndlHard` -/

/-- Query-free constant `KemIndCcaAdv` returning `b₀`. -/
@[expose] def constKemIndCcaAdv (b₀ : Bool) : KemIndCcaAdv where
  run    := fun _ _ _ => pure b₀
  q_dec  := 0
  q_prim := 0

/-- Query-free constant `HkdfPrfAdv` returning `b₀`. -/
@[expose] def constHkdfPrfAdv (b₀ : Bool) : HkdfPrfAdv where
  run    := pure b₀
  q_prf  := 0
  q_prim := 0

private theorem boolBias_eq_zero_of_prob_true_half (E : ProbComp Bool)
    (h : 𝒟[E] {true} = 1 / 2) : 𝒟[E].boolBias = 0 := by
  rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure, h,
    ENNReal.absDiff_self, mul_zero]

theorem kemIndCca_const_eq_zero (P : Primitives) (b₀ : Bool) :
    KemIndCca P (constKemIndCcaAdv b₀) = 0 := by
  unfold KemIndCca kemIndCcaExp constKemIndCcaAdv
  apply boolBias_eq_zero_of_prob_true_half
  let _ : MeasurableSpace (Bytes × Bytes) := ⊤
  have _ : DiscreteMeasurableSpace (Bytes × Bytes) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace Bytes := ⊤
  have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  let body : Bool → ProbComp Bool := fun b => do
    let (pk, sk) ← sampleKemKeyGen P
    let r ← sampleCoins32
    let some (ss0, ctStar) := P.kemEncaps pk r | do let coin ← $ᵗ Bool; return coin
    let ss1 ← sampleBytes32
    let ssStar := if b then ss0 else ss1
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
    let b' ← simulateQ (primBaseImpl P + decImpl) (pure b₀)
    return (b' == b)
  change 𝒟[($ᵗ Bool : ProbComp Bool) >>= body] {true} = 1 / 2
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype, Fintype.sum_bool]
  have hhalfT : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
  have hhalfF : 𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by simp
  simp only [hhalfT, hhalfF, ← add_mul]
  have hsum : 𝒟[body true] {true} + 𝒟[body false] {true} = 1 := by
    let inner : Bool → (Bytes × Bytes) → Bytes → ProbComp Bool := fun b p r =>
      match P.kemEncaps p.1 r with
      | none => ($ᵗ Bool : ProbComp Bool)
      | some _ => do let _ ← sampleBytes32; pure (b₀ == b)
    have hbody : ∀ b, body b = (sampleKemKeyGen P >>= fun p => sampleCoins32 >>= fun r => inner b p r) := by
      intro b
      unfold body inner
      congr 1; funext ⟨pk, sk⟩; dsimp only; congr 1; funext r
      cases P.kemEncaps pk r with
      | none => simp
      | some sc => simp [simulateQ_pure]
    rw [hbody true, hbody false]
    simp only [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
        Measurable.of_discrete.aemeasurable]
    rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
    have hpt : ∀ p : Bytes × Bytes,
        (∫⁻ r, 𝒟[inner true p r] {true} ∂𝒟[sampleCoins32]) +
        (∫⁻ r, 𝒟[inner false p r] {true} ∂𝒟[sampleCoins32]) = 1 := by
      intro p
      rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
      have hpt2 : ∀ r : Bytes, 𝒟[inner true p r] {true} + 𝒟[inner false p r] {true} = 1 := by
        intro r
        unfold inner
        cases P.kemEncaps p.1 r with
        | none =>
          simp only [hhalfT, ENNReal.add_halves]
        | some _ =>
          simp only [evalDist_bind_of_discrete,
            MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
              Measurable.of_discrete.aemeasurable,
            MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
          cases b₀ <;> simp
      simp only [hpt2, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    simp only [hpt, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  rw [hsum, one_mul]

theorem hkdfPrf_const_eq_zero (P : Primitives) (b₀ : Bool) :
    HkdfPrf P (constHkdfPrfAdv b₀) = 0 := by
  unfold HkdfPrf hkdfPrfExp constHkdfPrfAdv
  have hEq :
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ss ← sampleBytes32
        let prfImpl : QueryImpl hkdfPrfSpec (StateT (List (Bytes × DRKey)) ProbComp) :=
          fun (.eval pfx) => do
            if b then
              return P.hkdfDerive96 (pfx ++ ss)
            else
              let cache ← get
              match cache.find? (fun (x, _) => x == pfx) with
              | some (_, dk) => return dk
              | none =>
                let dk ← liftM sampleDRKey96
                set ((pfx, dk) :: cache)
                return dk
        let fullImpl := (primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + prfImpl
        let (b', _) ← (simulateQ fullImpl (pure b₀)).run []
        return (b' == b)) =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let _ ← sampleBytes32
        pure (b₀ == b)) := by
    simp [simulateQ_pure, StateT.run_pure]
  rw [hEq]
  apply boolBias_eq_zero_of_prob_true_half
  let _ : MeasurableSpace Bytes := ⊤
  have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype, Fintype.sum_bool]
  have hhalfT : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
  have hhalfF : 𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by simp
  simp only [hhalfT, hhalfF, ← add_mul, evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  cases b₀ <;> simp

/-- **Non-vacuity of `StandardHndlHard`:** for every `CryptoWellFormedPrimitivesδ P` with
    `KemDeltaCorrect P (2^-20)`, `StandardHndlHard` is inhabited (satisfied at the query-free
    constant adversary classes), confirming that `cond_disproof_hndl_piMin` is non-vacuous. -/
theorem standardHndlHard_nonvacuous (P : Primitives)
    (hCwf : CryptoWellFormedPrimitivesδ P)
    (hDelta : KemDeltaCorrect P (1 / (2 : ℝ≥0∞) ^ 20)) :
    StandardHndlHard P
      (fun A => ∃ b₀, A = constKemIndCcaAdv b₀)
      (fun A => ∃ b₀, A = constHkdfPrfAdv b₀) := by
  refine ⟨?_, ?_, hDelta, hndlCollisionBound_standard_of_cwf hCwf⟩
  · rintro _ ⟨b₀, rfl⟩
    rw [kemIndCca_const_eq_zero]
    exact zero_le
  · rintro _ ⟨b₀, rfl⟩
    rw [hkdfPrf_const_eq_zero]
    exact zero_le

end Computational.Proofs.Hndl.BugInj.HndlSplit
