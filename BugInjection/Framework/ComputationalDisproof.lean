/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ConcreteProfilesPreKeygen

/-!
# Computational Bug-Injection Disproof Predicates & One-Time Soundness Bridge

**Checked by Lean.** Binary-bytes (`List (BitVec 8) → Prop`) disproof predicates and one-time
soundness bridge lemmas for computational bug injection on `libsignal-cli`, matching the signature
of `DY.Libsignal.Composed.Security.SignalSessionSecure : List (BitVec 8) → Prop`
(`Symbolic/Specifications/Security/Binary.lean`).

## Design (Two Complementary `List (BitVec 8) → Prop` Targets + Unified Predicate)

The promoted computational Main Theorem (`CliBinaryCorrectAndSecure`,
`Computational/Specifications/LibsignalCli/HeadlineClean.lean`) is a conjunction of two guarantees
on the AArch64 ELF `bytes`:

1. **Byte-exact binary refinement (`CliPqxdhElfCorrect elf`):** catches any mutant that diverges in
   stdout, persisted session directory state, or exit code on an in-scope CLI call — refuted
   **unconditionally** with zero cryptographic hardness assumptions via
   `ComputationalMainRefuted bytes := ¬ CliBinaryCorrectAndSecure bytes` (and single-call helper
   `computationalMainRefuted_of_not_correct`).
2. **Concrete multi-session security reduction (`CliRunnerSecure` over `cliPqExp`):** cannot be
   negated unconditionally without proving complexity-theoretic lower bounds on Curve25519,
   AES-256, HMAC-SHA256, Kyber-1024, and ML-KEM-768. Instead, a game-level disproof exhibits an
   explicit, query-bounded, Word-RAM-admissible attacker winning `cliPqExp` above a concrete
   advantage threshold (`≥ 1 / 4`) under conservative primitive budgets (`IsConservative`: primitive
   floors `≥ 2 ^ -40`, word size `w ≤ 96`, reduction steps `T_ki, T_sess ≤ 2 ^ 64`, flat-linked
   advice `D_B, D_sessH ≤ 2 ^ 40`), captured by `ComputationalGameBroken : List (BitVec 8) → Prop`.

`ComputationalDisproof : List (BitVec 8) → Prop` is the unified "mutant caught computationally"
predicate (`ComputationalMainRefuted bytes ∨ ComputationalGameBroken bytes`) designed for per-bug
`BugInjection/<Suite>/<Bug>/DisproofComputational.lean` files sitting alongside
`DisproofSymbolic.lean`:

```lean
theorem disproof : BugInjection.Computational.ComputationalDisproof mutantCliElfBytes := ...
```

## One-Time Soundness Bridge (`0 sorry`, Standard Axioms Only)

Using standard-model Clause 1 (zero random-oracle soundness caveat `DEV-CLI16`):

* `not_cliBinaryCorrectAndSecure_of_gameAttack`: any `CompGameAttackFor P bytes` plus
  `P.PrimitivesHard` yields a machine-checked **conditional disproof**
  `¬ CliBinaryCorrectAndSecure bytes`.
* `gameAttack_breaks_primitive_of_secure`: contrapositively, if `CliBinaryCorrectAndSecure bytes`
  and `CompGameAttackFor P bytes` both hold, an explicit admissible Word-RAM adversary breaks
  either the Clause-1 real-HKDF `KeyInd` assumption or one of the 8 Session primitives beyond its
  claimed threshold (`P.AnyPrimitiveBroken`).
* `computationalDisproof_sound`: if `CliBinaryCorrectAndSecure bytes` and
  `ComputationalDisproof bytes` both hold, then some conservative profile `P` (`P.IsConservative`)
  has an explicit admissible Word-RAM adversary (`T ≤ 2 ^ 64`, `D ≤ 2 ^ 40`, `w ≤ 96`) breaking a
  standard-model primitive above `2 ^ -40`. Under standard cryptographic assumptions, the verified
  clean binary `cliElfBytes` therefore cannot satisfy `ComputationalDisproof cliElfBytes`.

## Module Isolation

Imports only `Computational.Specifications.LibsignalCli.{HeadlineClean,ConcreteProfiles}` — zero
`Computational.Proofs.*`, zero `Computational.Theorems.*`, zero `Symbolic.*`, and zero
`GeneratedLean.CliElf` — so it stays out of every trusted specification closure and every
`CliElfLib` dependency chain.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace BugInjection.Computational

open Arm64.Process (ElfImage)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramLinkFactor)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice HardnessClaim inSecOf inSecOf_sigma)
open MainSecurity.Complexity.HeadlineConcrete (modelCkaMPrimClaim modelChainPrgMPrimClaim)
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
open CryptoVerification.SignalSession (CliPqxdhElfCorrect CliReachesSampleNttStuck cliRun
  realPEParams)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.E2E (CliGameAdversary cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhCliGA CkaGA CliScenario KemChoice MultiSessionQueryProfile
  SessInSecValues SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin ckaAnsBudget
  evalSessMPrimInSecs fig8AuthScalarBound fig8PrivScalarBound fsAuthSlotScalarBound
  fsPrivScalarBound fsQA hiddenSaltScalarBound sessionAbstractBound)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecure)
open CryptoVerification.LibsignalCli.Concrete (SessionMPrimConcreteAssumptions ckaMPrimClaim
  chainPrgMPrimClaim keyIndRealMPrimClaim)

/-! ## 1. Concrete standard-model game-attack profile & conservative regime -/

/-- Concrete parameter profile, admissible Word-RAM resource budget, and standard-model (Clause 1,
zero ROM) primitive hardness thresholds for an explicit attack inside `cliPqExp`. -/
structure CompGameAttackProfile where
  /-- PQXDH replication setup (`N_id`, bundles, OPKs, send slots). -/
  S : SignalPqxdh.Setup
  /-- Fixed message plaintext length (`ℓ < 10 ^ 6`). -/
  ℓ : ℕ
  /-- Valid Round-3 CRYSTALS-Kyber-1024 CLI scenario (`SetupFits32 S`, `ℓ < 10 ^ 6`, `qep`,
  KEM public-key collision bound, `KyberNoiseGap` `δ_kem`). -/
  sc : CliScenario .kyber1024 S ℓ
  /-- Multi-session per-instance query profile (`b`, `qStart`, `qs`). -/
  qp : MultiSessionQueryProfile
  /-- Word-RAM word width `w` (`64 ≤ w ≤ 192`). -/
  w : ℕ
  /-- Query wire-bit bound `n` (`cliWireMin ≤ n`). -/
  n : ℕ
  /-- Adversary step budget `T_A`. -/
  steps : ℕ
  /-- Adversary non-uniform advice / description length `D_A`. -/
  advice : ℕ
  /-- Word-width window `RAMWordWindow w`. -/
  hWindow : RAMWordWindow w
  /-- Wire floor `cliWireMin ≤ n`. -/
  hWireMin : (sc.machineReq CliAdvice.default qp).minWire ≤ n
  /-- Transdichotomous addressability across all 16 banks. -/
  hWidthOK : RAMWidthOK w (16 * (sc.machineReq CliAdvice.default qp).addrBudget steps n)
    ((sc.machineReq CliAdvice.default qp).ioBound n)
  /-- Flat-linked description fit `Fits w (ramLinkFactor * advice + CliAdvice.default.cli)`. -/
  hAdviceFits : Fits w (ramLinkFactor * advice +
    (sc.machineReq CliAdvice.default qp).reductionAdvice)
  /-- Concrete Clause-1 real-HKDF `KeyInd` primitive hardness threshold `ε_ki`. -/
  epsKeyIndReal : ℝ≥0∞
  /-- Concrete per-session 8-primitive hardness thresholds `ε_{k,j}` for `k < qp.qStart`. -/
  sessAssump : SessionMPrimConcreteAssumptions
  /-- Target game distinguishing advantage strictly exceeded by the attacker (e.g. `1 / 4`). -/
  epsTarget : ℝ≥0∞

namespace CompGameAttackProfile

/-- View the Word-RAM resource fields of `P` as an `AdmissibleBudget`. -/
def res (P : CompGameAttackProfile) : AdmissibleBudget (P.sc.machineReq CliAdvice.default P.qp) :=
  ⟨P.w, P.n, P.steps, P.advice, P.hWindow, P.hWireMin, P.hWidthOK, P.hAdviceFits⟩

/-- Construct a `CompGameAttackProfile` directly from an existing `AdmissibleBudget`. -/
def ofBudget {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
    (epsKeyIndReal : ℝ≥0∞) (sessAssump : SessionMPrimConcreteAssumptions)
    (epsTarget : ℝ≥0∞) : CompGameAttackProfile where
  S := S
  ℓ := ℓ
  sc := sc
  qp := qp
  w := res.w
  n := res.n
  steps := res.steps
  advice := res.advice
  hWindow := res.hWindow
  hWireMin := res.hWireMin
  hWidthOK := res.hWidthOK
  hAdviceFits := res.hAdviceFits
  epsKeyIndReal := epsKeyIndReal
  sessAssump := sessAssump
  epsTarget := epsTarget

/-- Standard-model (Clause 1, zero ROM) primitive hardness hypothesis at profile `P`:
the real-HKDF `KeyInd` `MPrim` claim and all `qStart` 8-primitive Session claims hold at the
derived reduction budgets `P.sc.overhead CliAdvice.default P.qp P.res`. -/
def PrimitivesHard (P : CompGameAttackProfile) : Prop :=
  let ov := P.sc.overhead CliAdvice.default P.qp P.res
  (keyIndRealMPrimClaim P.ℓ X25519Pt P.S (KemChoice.kyber1024.modelPrimsBundle P.ℓ)
    P.res.w P.res.n ov.T_ki ov.D_B (P.qp.b_ki P.S) ov.cAdvK P.epsKeyIndReal).Holds ∧
  P.sessAssump.Holds P.sc P.qp P.res.w ov

/-- Contrapositive primitive-break conclusion at profile `P`: an explicit admissible Word-RAM
adversary breaks either the Clause-1 real-HKDF `KeyInd` `MPrim` claim or one of the 8 Session
primitive claims for some promoted session `k < P.qp.qStart` beyond its claimed threshold. -/
def AnyPrimitiveBroken (P : CompGameAttackProfile) : Prop :=
  let ov := P.sc.overhead CliAdvice.default P.qp P.res
  (keyIndRealMPrimClaim P.ℓ X25519Pt P.S (KemChoice.kyber1024.modelPrimsBundle P.ℓ)
    P.res.w P.res.n ov.T_ki ov.D_B (P.qp.b_ki P.S) ov.cAdvK P.epsKeyIndReal).Broken ∨
  P.sessAssump.AnyBroken P.sc P.qp P.res.w ov

/-- Conservative standard-model attack regime preventing vacuous thresholds or brute-force budgets:
* Game win threshold `1 / 4 ≤ P.epsTarget`;
* Primitive hardness floors `2 ^ -40 ≤ ε` for `KeyInd` and every Session primitive across all
  `k < P.qp.qStart`;
* Concrete Word-RAM reduction caps: word width `w ≤ 96`, reduction steps `T_ki, T_sess ≤ 2 ^ 64`,
  and flat-linked advice `D_B, D_sessH ≤ 2 ^ 40` (comfortably below realistic cryptanalysis of
  Curve25519, AES-256, HMAC-SHA256, Kyber-1024, and ML-KEM-768, while accommodating both 4-query
  minimal attacks and 29-query / 2-corruption post-compromise attacks). -/
def IsConservative (P : CompGameAttackProfile) : Prop :=
  let ov := P.sc.overhead CliAdvice.default P.qp P.res
  (1 / 4 : ℝ≥0∞) ≤ P.epsTarget ∧
  (1 / (2 : ℝ≥0∞) ^ 40) ≤ P.epsKeyIndReal ∧
  (∀ k < P.qp.qStart,
    let e := P.sessAssump.sessEps k
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.cka ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.prng ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.chainPrg ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.saltPrf ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.multiWireOtcca ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.rootPrg ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.extractPrf ∧
    (1 / (2 : ℝ≥0∞) ^ 40) ≤ e.expandPrg) ∧
  P.res.w ≤ 96 ∧
  ov.T_ki ≤ 2 ^ 64 ∧
  ov.T_sess ≤ 2 ^ 64 ∧
  ov.D_B ≤ 2 ^ 40 ∧
  ov.D_sessH ≤ 2 ^ 40

/-- Equivalence between `¬ P.PrimitivesHard` and `P.AnyPrimitiveBroken`. -/
theorem not_primitivesHard_iff_anyPrimitiveBroken (P : CompGameAttackProfile) :
    ¬ P.PrimitivesHard ↔ P.AnyPrimitiveBroken := by
  let ov := P.sc.overhead CliAdvice.default P.qp P.res
  have hSess : ¬ P.sessAssump.Holds P.sc P.qp P.res.w ov ↔
      P.sessAssump.AnyBroken P.sc P.qp P.res.w ov := by
    constructor
    · intro hNotH
      by_contra hNoB
      apply hNotH
      intro k hk
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [HardnessClaim.holds_iff_not_broken] <;>
        intro hB
      · exact hNoB ⟨k, hk, Or.inl hB⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inl hB)⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inl hB))⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inl hB)))⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))))⟩
      · exact hNoB ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))))⟩
    · rintro ⟨k, hk, hBrk⟩ hHolds
      rcases hHolds k hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rcases hBrk with hB | hB | hB | hB | hB | hB | hB | hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h1 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h2 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h3 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h4 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h5 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h6 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h7 hB
      · exact (HardnessClaim.holds_iff_not_broken _).mp h8 hB
  constructor
  · intro hNot
    by_contra hNoB
    apply hNot
    refine ⟨(HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoB (Or.inl hB), ?_⟩
    by_contra hNotS
    exact hNoB (Or.inr (hSess.mp hNotS))
  · rintro (hKi | hS) ⟨hKiH, hSH⟩
    · exact (HardnessClaim.holds_iff_not_broken _).mp hKiH hKi
    · exact hSess.mpr hS hSH

end CompGameAttackProfile

/-! ## 2. Binary-bytes (`List (BitVec 8) → Prop`) computational disproof predicates -/

/-- **Unconditional computational Main Theorem refutation (`List (BitVec 8) → Prop`):**
`bytes` fails the promoted computational Main Theorem `CliBinaryCorrectAndSecure`. Matches
`¬ SignalSessionSecure bytes` directly and requires zero cryptographic hardness assumptions
(discharged on any single-call behavioral or refinement divergence via
`computationalMainRefuted_of_not_correct`). -/
abbrev ComputationalMainRefuted (bytes : List (BitVec 8)) : Prop :=
  ¬ CliBinaryCorrectAndSecure bytes

/-- **Explicit in-game computational attack at profile `P` (`List (BitVec 8) → Prop`):**
`bytes` parses as an AArch64 ELF `elf` against which an explicit, query-bounded,
Word-RAM-admissible adversary `A` achieves distinguishing advantage strictly above `P.epsTarget` in
the unmodified `cliPqExp` game while all concrete Clause-1 primitive, statistical, KEM-failure, and
excused-abort terms sum to at most `P.epsTarget`. -/
def CompGameAttackFor (P : CompGameAttackProfile) (bytes : List (BitVec 8)) : Prop :=
  ∃ elf : ElfImage, ElfImage.parse bytes = .ok elf ∧
    ∃ A : CliGameAdversary P.S P.ℓ (BitVec 512),
      P.qp.BoundsCli A ∧
      P.res.RealizesBudget (BhCliGA P.S P.ℓ) P.sc.gameAnsBudget P.qp.qTot
        (cliGameAdversaryReassoc A) ∧
      2 * P.epsKeyIndReal +
        (P.sessAssump.boundSum P.sc P.qp +
          P.sc.kemFailureTerms (cliRun elf) A +
          P.sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
        P.epsTarget ∧
      P.epsTarget < P.sc.advantage (cliRun elf) A

/-- **Conservative in-game computational attack (`List (BitVec 8) → Prop`):**
there exists a concrete conservative standard-model profile `P` (`P.IsConservative`: advantage
threshold `≥ 1 / 4`, primitive floors `≥ 2 ^ -40`, `w ≤ 96`, `T_ki, T_sess ≤ 2 ^ 64`,
`D_B, D_sessH ≤ 2 ^ 40`) with an explicit winning Word-RAM attack against `bytes` inside the
unmodified `cliPqExp` game. -/
def ComputationalGameBroken (bytes : List (BitVec 8)) : Prop :=
  ∃ P : CompGameAttackProfile, P.IsConservative ∧ CompGameAttackFor P bytes

/-- **Unified computational mutant-caught predicate (`List (BitVec 8) → Prop`):**
matches the type of `DY.Libsignal.Composed.Security.SignalSessionSecure` and holds iff `bytes` is
caught by the computational Main Theorem — either unconditionally (`ComputationalMainRefuted bytes`,
e.g. via a binary-refinement counterexample) or via an explicit conservative security-game attack
(`ComputationalGameBroken bytes`). -/
def ComputationalDisproof (bytes : List (BitVec 8)) : Prop :=
  ComputationalMainRefuted bytes ∨ ComputationalGameBroken bytes

/-! ## 3. One-time soundness & conditional-disproof bridge lemmas -/

/-- Self-contained monotonicity of `sessionAbstractBound` in all 8 components of `SessInSecValues`.
Kept local here (rather than calling the proof lemmas currently in `ConcreteProfiles.lean`) because
the companion Tier-1 specification-thinning PR moves non-statement proofs out of
`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean` into `Computational/Proofs/`,
which `BugInjection/Framework/` intentionally never imports. -/
private theorem sessionAbstractBound_mono_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    {E₁ E₂ : SessInSecValues}
    (hCka : E₁.cka ≤ E₂.cka) (hPrng : E₁.prng ≤ E₂.prng)
    (hChain : E₁.chainPrg ≤ E₂.chainPrg) (hSalt : E₁.saltPrf ≤ E₂.saltPrf)
    (hWire : E₁.multiWireOtcca ≤ E₂.multiWireOtcca) (hRoot : E₁.rootPrg ≤ E₂.rootPrg)
    (hExt : E₁.extractPrf ≤ E₂.extractPrf) (hExp : E₁.expandPrg ≤ E₂.expandPrg) :
    sessionAbstractBound C Dh encPt qep q δ E₁ ≤ sessionAbstractBound C Dh encPt qep q δ E₂ := by
  have hSlot : ∀ qR, fsAuthSlotScalarBound qR E₁ ≤ fsAuthSlotScalarBound qR E₂ := fun qR => by
    unfold fsAuthSlotScalarBound
    exact add_le_add
      (Finset.sum_le_sum fun _ _ => add_le_add hChain (mul_le_mul_right hSalt 2))
      (mul_le_mul_right hWire 2)
  have hPriv : ∀ qR qd, fsPrivScalarBound C qR qd E₁ ≤ fsPrivScalarBound C qR qd E₂ :=
    fun qR qd => add_le_add_left (mul_le_mul_right (hSlot qR) 2) _
  have hHidden : hiddenSaltScalarBound C Dh encPt qep q δ E₁ ≤
      hiddenSaltScalarBound C Dh encPt qep q δ E₂ := by
    unfold hiddenSaltScalarBound
    dsimp only
    refine add_le_add_left (add_le_add_left (add_le_add (add_le_add ?_ ?_) ?_) _) _
    · exact Finset.sum_le_sum fun _ _ =>
        add_le_add_left (add_le_add (add_le_add hCka hPrng) (Finset.sum_le_sum fun _ _ => hSlot _)) _
    · exact Finset.sum_le_sum fun _ _ =>
        add_le_add_left (add_le_add (add_le_add hCka hPrng) (Finset.sum_le_sum fun _ _ => hSlot _)) _
    · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        add_le_add_left
          (add_le_add hCka (Finset.sum_le_sum fun _ _ =>
            add_le_add hPrng (Finset.sum_le_sum fun _ _ => mul_le_mul_right (hSlot _) 2))) _
  have hAuth : fig8AuthScalarBound C qep q E₁ ≤ fig8AuthScalarBound C qep q E₂ := by
    unfold fig8AuthScalarBound
    dsimp only
    exact mul_le_mul_right
      (Finset.sum_le_sum fun _ _ =>
        add_le_add_left
          (add_le_add hCka
            (Finset.sum_le_sum fun _ _ =>
              add_le_add (mul_le_mul_right hPrng 2) (Finset.sum_le_sum fun _ _ => hSlot _))) _) 2
  have hFigPriv : fig8PrivScalarBound C qep q E₁ ≤ fig8PrivScalarBound C qep q E₂ := by
    unfold fig8PrivScalarBound
    dsimp only
    exact mul_le_mul_right
      (Finset.sum_le_sum fun _ _ =>
        add_le_add
          (add_le_add
            (Finset.sum_le_sum fun _ _ =>
              add_le_add (add_le_add (mul_le_mul_right hCka 2) (mul_le_mul_right hCka 2))
                (mul_le_mul_right hPrng 2))
            (hPriv _ _))
          (mul_le_mul_right (hPriv _ _) 2)) 2
  unfold sessionAbstractBound
  refine add_le_add (add_le_add (add_le_add ?_ (mul_le_mul_right hExt 2)) (mul_le_mul_right hExt 2))
    (mul_le_mul_right ?_ 2)
  · exact add_le_add
      (add_le_add
        (add_le_add
          (add_le_add_left (add_le_add (mul_le_mul_right hAuth 2) hFigPriv) _)
          (mul_le_mul_right (add_le_add_left hRoot _) 2))
        (mul_le_mul_right hHidden 2))
      (mul_le_mul_right hRoot 2)
  · exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_right (Finset.sum_le_sum fun _ _ => add_le_add hExp hExt) _) _) _) _) _

private theorem sessionBoundSum_le_of_holds_local (P : CompGameAttackProfile)
    (hHolds : P.sessAssump.Holds P.sc P.qp P.res.w (P.sc.overhead CliAdvice.default P.qp P.res)) :
    (P.sc.overhead CliAdvice.default P.qp P.res).sessionBoundSum ≤
      P.sessAssump.boundSum P.sc P.qp := by
  dsimp only [CliScenario.overhead, SessionMPrimConcreteAssumptions.boundSum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkLt : k < P.qp.qStart := Finset.mem_range.mp hk
  rcases hHolds k hkLt with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h1' :
      (evalSessMPrimInSecs P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
        (P.qp.qs k) P.res.w
        (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
        (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
        (P.sc.overhead CliAdvice.default P.qp P.res).cSess).cka ≤
      (P.sessAssump.sessEps k).cka := by
    have hEq :
        inSecOf
          (ckaMPrimClaim P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
            (P.qp.qs k) P.res.w
            (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
            (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
            (P.sc.overhead CliAdvice.default P.qp P.res).cSess
            (P.sessAssump.sessEps k).cka).admissible
          (ckaMPrimClaim P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
            (P.qp.qs k) P.res.w
            (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
            (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
            (P.sc.overhead CliAdvice.default P.qp P.res).cSess
            (P.sessAssump.sessEps k).cka).advantage =
        (evalSessMPrimInSecs P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
          (P.qp.qs k) P.res.w
          (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
          (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
          (P.sc.overhead CliAdvice.default P.qp P.res).cSess).cka := by
      dsimp only [ckaMPrimClaim, modelCkaMPrimClaim, evalSessMPrimInSecs]
      exact inSecOf_sigma
        (fun h_ep => h_ep ≤ P.sc.qep + 2)
        (fun _ B => CKA.MakesAtMostQueries B (2 + 2 * P.qp.qs k) ∧
          SessMPrimOracleAdvRAMWithin P.ℓ X25519Pt (CkaGA X25519Pt) ckaAnsBudget
            (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.res.w
            (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
            (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
            (2 + 2 * P.qp.qs k) (P.sc.overhead CliAdvice.default P.qp P.res).cSess B)
        (fun h_ep B => CKA.advantage (dhScheme (KemChoice.kyber1024.modelPrimsBundle P.ℓ).sP.Dh)
          1 h_ep B)
    rw [HardnessClaim.Holds, hEq] at h1
    exact h1
  have h3' :
      (evalSessMPrimInSecs P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
        (P.qp.qs k) P.res.w
        (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
        (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
        (P.sc.overhead CliAdvice.default P.qp P.res).cSess).chainPrg ≤
      (P.sessAssump.sessEps k).chainPrg := by
    have hEq :
        inSecOf
          (chainPrgMPrimClaim P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ)
            (P.qp.qs k) P.res.w
            (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
            (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
            (P.sc.overhead CliAdvice.default P.qp P.res).cSess
            (P.sessAssump.sessEps k).chainPrg).admissible
          (chainPrgMPrimClaim P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ)
            (P.qp.qs k) P.res.w
            (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
            (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
            (P.sc.overhead CliAdvice.default P.qp P.res).cSess
            (P.sessAssump.sessEps k).chainPrg).advantage =
        (evalSessMPrimInSecs P.ℓ X25519Pt (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.sc.qep
          (P.qp.qs k) P.res.w
          (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
          (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
          (P.sc.overhead CliAdvice.default P.qp P.res).cSess).chainPrg := by
      dsimp only [chainPrgMPrimClaim, modelChainPrgMPrimClaim, evalSessMPrimInSecs]
      exact inSecOf_sigma
        (fun idx => idx < fsSlotCount (fsQA (P.qp.qs k)))
        (fun _ B => SessMPrimPrgAdvRAMWithin P.ℓ X25519Pt
          (KemChoice.kyber1024.modelPrimsBundle P.ℓ) P.res.w
          (P.sc.overhead CliAdvice.default P.qp P.res).T_sess
          (P.sc.overhead CliAdvice.default P.qp P.res).D_sessH
          (P.sc.overhead CliAdvice.default P.qp P.res).cSess B)
        (fun idx B => (lChainPRG (KemChoice.kyber1024.modelPrimsBundle P.ℓ).sP.C.F idx).prgAdvantage
          B)
    rw [HardnessClaim.Holds, hEq] at h3
    exact h3
  exact sessionAbstractBound_mono_local _ _ _ _ _ _ h1' h2 h3' h4 h5 h6 h7 h8

/-- **Binary-refinement disproof bridge (unconditional, zero hardness assumptions):**
if every parsed ELF image of `bytes` fails `CliPqxdhElfCorrect`, then `bytes` unconditionally
refutes `CliBinaryCorrectAndSecure`. -/
theorem computationalMainRefuted_of_not_correct {bytes : List (BitVec 8)}
    (hNotCorr : ∀ elf : ElfImage, ElfImage.parse bytes = .ok elf → ¬ CliPqxdhElfCorrect elf) :
    ComputationalMainRefuted bytes := by
  rintro ⟨elf, hParse, hCorr, _⟩
  exact hNotCorr elf hParse hCorr

/-- Single-call binary-refinement counterexamples immediately satisfy `ComputationalDisproof`. -/
theorem computationalDisproof_of_not_correct {bytes : List (BitVec 8)}
    (hNotCorr : ∀ elf : ElfImage, ElfImage.parse bytes = .ok elf → ¬ CliPqxdhElfCorrect elf) :
    ComputationalDisproof bytes :=
  Or.inl (computationalMainRefuted_of_not_correct hNotCorr)

/-- **One-time conditional-disproof bridge (standard model, zero ROM caveat):**
given an explicit in-game attack `CompGameAttackFor P bytes` and the standard-model primitive
hardness hypothesis `P.PrimitivesHard`, `bytes` does **not** satisfy the unmodified computational
Main Theorem `CliBinaryCorrectAndSecure`. -/
theorem not_cliBinaryCorrectAndSecure_of_gameAttack {P : CompGameAttackProfile}
    {bytes : List (BitVec 8)}
    (hAtk : CompGameAttackFor P bytes)
    (hHard : P.PrimitivesHard) :
    ¬ CliBinaryCorrectAndSecure bytes := by
  rintro ⟨elf, hParse₂, _hCorr, hRun⟩
  rcases hAtk with ⟨elf₁, hParse₁, A, hBnd, hRAM, hBud, hLt⟩
  have hElfEq : elf₁ = elf := by
    rw [hParse₁] at hParse₂
    exact Except.ok.inj hParse₂
  subst hElfEq
  have hTC := hRun P.S P.ℓ P.sc P.qp P.res A hBnd hRAM
  have h1 : 2 * (P.sc.overhead CliAdvice.default P.qp P.res).inSecKeyIndReal ≤
      2 * P.epsKeyIndReal :=
    mul_le_mul_right hHard.1 2
  have h2 : (P.sc.overhead CliAdvice.default P.qp P.res).sessionBoundSum ≤
      P.sessAssump.boundSum P.sc P.qp :=
    sessionBoundSum_le_of_holds_local P hHard.2
  have hCommon :
      (P.sc.overhead CliAdvice.default P.qp P.res).sessionBoundSum +
          P.sc.kemFailureTerms (cliRun elf₁) A +
          P.sc.excusedAbortTerm (cliRun elf₁) (some (CliReachesSampleNttStuck elf₁)) A ≤
        P.sessAssump.boundSum P.sc P.qp +
          P.sc.kemFailureTerms (cliRun elf₁) A +
          P.sc.excusedAbortTerm (cliRun elf₁) (some (CliReachesSampleNttStuck elf₁)) A :=
    add_le_add_left (add_le_add_left h2 _) _
  have hLe : P.sc.advantage (cliRun elf₁) A ≤ P.epsTarget :=
    hTC.standardModel.trans ((add_le_add h1 hCommon).trans hBud)
  exact not_lt_of_ge hLe hLt

/-- **Contrapositive primitive-break bridge:** if `bytes` satisfies BOTH
`CliBinaryCorrectAndSecure` and `CompGameAttackFor P bytes`, then an explicit admissible Word-RAM
adversary breaks either the Clause-1 real-HKDF `KeyInd` assumption or one of the 8 Session
primitives beyond its claimed threshold (`P.AnyPrimitiveBroken`). -/
theorem gameAttack_breaks_primitive_of_secure {P : CompGameAttackProfile}
    {bytes : List (BitVec 8)}
    (hSec : CliBinaryCorrectAndSecure bytes)
    (hAtk : CompGameAttackFor P bytes) :
    P.AnyPrimitiveBroken := by
  rw [← P.not_primitivesHard_iff_anyPrimitiveBroken]
  intro hHard
  exact not_cliBinaryCorrectAndSecure_of_gameAttack hAtk hHard hSec

/-- **One-time soundness bridge for `ComputationalGameBroken`:**
any binary satisfying BOTH `CliBinaryCorrectAndSecure` and `ComputationalGameBroken` witnesses an
explicit admissible Word-RAM adversary (`w ≤ 96`, `T ≤ 2 ^ 64`, `D ≤ 2 ^ 40`) breaking a
standard-model Signal primitive above `2 ^ -40`. -/
theorem computationalGameBroken_breaks_conservative_primitive {bytes : List (BitVec 8)}
    (hSec : CliBinaryCorrectAndSecure bytes)
    (hBroken : ComputationalGameBroken bytes) :
    ∃ P : CompGameAttackProfile, P.IsConservative ∧ P.AnyPrimitiveBroken := by
  rcases hBroken with ⟨P, hCons, hAtk⟩
  exact ⟨P, hCons, gameAttack_breaks_primitive_of_secure hSec hAtk⟩

/-- **Master soundness theorem for `ComputationalDisproof` (`List (BitVec 8) → Prop`):**
if a binary satisfies BOTH the computational Main Theorem `CliBinaryCorrectAndSecure` AND
`ComputationalDisproof`, then some conservative standard-model profile `P` (`P.IsConservative`)
has an explicit admissible Word-RAM adversary (`w ≤ 96`, `T ≤ 2 ^ 64`, `D ≤ 2 ^ 40`) breaking a
Signal primitive above `2 ^ -40`. Thus, under standard cryptographic assumptions, the verified
clean binary `cliElfBytes` cannot satisfy `ComputationalDisproof cliElfBytes`. -/
theorem computationalDisproof_sound {bytes : List (BitVec 8)}
    (hSec : CliBinaryCorrectAndSecure bytes)
    (hDisproof : ComputationalDisproof bytes) :
    ∃ P : CompGameAttackProfile, P.IsConservative ∧ P.AnyPrimitiveBroken := by
  rcases hDisproof with hRef | hBroken
  · exact (hRef hSec).elim
  · exact computationalGameBroken_breaks_conservative_primitive hSec hBroken

/-! ## 4. Non-vacuity sanity check -/

/-- Sanity check: the empty byte vector fails ELF parsing and satisfies both
`ComputationalMainRefuted` and `ComputationalDisproof`. -/
theorem computationalMainRefuted_nil : ComputationalMainRefuted [] := by
  rintro ⟨elf, hParse, _⟩
  have hFalse : (ElfImage.parse []).isOk = false := by decide
  rw [hParse] at hFalse
  cases hFalse

/-- Sanity check: `ComputationalDisproof` is inhabited on malformed ELF bytes. -/
theorem computationalDisproof_nil : ComputationalDisproof [] :=
  Or.inl computationalMainRefuted_nil

end BugInjection.Computational
