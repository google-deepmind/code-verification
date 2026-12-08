/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Spqr.ClassicalAndHybridMin -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Spqr.Defs
public import Computational.Proofs.Hndl.Spqr.PcsHealing -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.Spqr.SingleUseBase
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Specifications.Session.HeadlineClean
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.CompCli.ZeroDdhSession
import Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge

/-!
# Deployed SPQR V1 HNDL Session Security & Adapter Seam into `HeadlineClean.lean`

Formalizes both:
* **Genuine deployed SPQR V1 zero-DDH HNDL security theorems (Sections 5–7):**
  - **Section 5 (`deployedSpqrChainHealing_le_brokenDh`):** Broken-DH post-compromise epoch healing
    directly on the **actual deployed SPQR V1 root-KDF** `spqrChainAddEpochPRNG`
    (`LibsignalSpqrV1.Chain.addEpoch`, `Chain.lean:421`) taking raw `MlKemSS` (zero classical DH
    mixing and **zero `SpqrKdfPrf`** via `constKeyPrf_prfAdvantage_eq_zero_of_one_query`).
  - **Section 6 (`deployedSpqrMsgPipeline_le_brokenDh`):** 3-hop broken-DH per-message wire OT-CCA
    security on the **actual deployed SPQR V1 per-message pipeline**
    (`ChainEpochDirection.nextKeyInternal` → `HKDF.deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)`
    → `libsignalWireAead`), even when the adversary adaptively chooses `drSeed` after receiving the
    leaked forward SPQR chain state `next'`.
  - **Section 7 (`boolBias_session_hndl_le`, `SessionHndlSecure`, `sessionHndlSecure_proof`):**
    Genuine **zero-DDH** single-session HNDL security theorem directly on
    `HeadlineClean.SessionScenario` (`sc.advantage A`, `sc.spqrKemFailTerm qp`,
    `spqrV1SessionUniformCoins sc.C.F sc.K`) with real `corr-P` Forward Secrecy
    (`SmFsGuarded false A`), honest uniform SPQR V1 send coins (`SMHonestSendCoins A`),
    and 7-primitive `sessionHndlScalarBound` (zero DDH / `E.cka`).
* **Comparative idealized hybrid-CKA monotonicity & healing seam (Sections 1–4):**
  Retains the comparative idealized `DH + ML-KEM-768` hybrid CKA `min` / monotonicity plug-in
  theorems (`sessionAbstractBound_withHybridCka_le_min`, `sessionSpqrHealing_le_brokenDh`).

## Comparative Five-Point Idealized Hybrid-CKA Seam Notes (Sections 1–4)

1. **CKA Oracle Spec & Answer-Bit Budget (`HeadlineAbstract.CkaGA`, `ckaAnsBudget = 2 ^ 17`):**
   - Current classical headline (`HeadlineAbstract.lean` lines 97–98, 148–149):
     `CkaGA Pt := CKA.spec (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt`
     with per-query answer-bit allowance `ckaAnsBudget := fun _ => 2 ^ 17` (`131,072` bits).
   - Hybrid replacement (`HybridCkaGA Pt`):
     `CKA.spec (HybridState (BitVec 256) Pt) (HybridCoins (BitVec 256)) (HybridMsg Pt) (BitVec 256)`
     instantiating `hybridCkaScheme sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt)` (using the
     idealized `DH + ML-KEM` root-KDF combiner `signalSpqrHybridKdf`).
   - **Budget Headroom (`hybridCkaAnsMaxBits_le_headline_ckaAnsBudget`):**
     With `MlKemPk` (`64 + 1152 = 1216` bytes = `9,728` bits), `MlKemCt` (`1088` bytes = `8,704`
     bits), `MlKemDk` (`2400` bytes = `19,200` bits), and any curve-point encoding width
     `ptBits ≤ 512` (matching `SessionSecureAbstractAt` line 443), `hybridMsgBits 512 = 18,944`
     bits and every `HybridCkaGA` response fits in `≤ 19,715` bits — over `6.6×` below
     `ckaAnsBudget = 2 ^ 17`. Zero increase to `ckaAnsBudget` or `sessionTimeH` I/O overhead is
     required.

2. **CKA Insecurity Supremum (`HeadlineAbstract.InSecCka` → `HybridSessionInSecCka`):**
   - Current classical headline (`HeadlineAbstract.lean` lines 270–275):
     `InSecCka` takes `⨆ (h_ep ≤ qep + 2) (B ∈ AdvClass), CKA.advantage (dhScheme sP.Dh) 1 h_ep B`.
   - Hybrid replacement (`HybridSessionInSecCka`): identical `⨆ (h_ep ≤ qep + 2)` structure at
     `Δ = 1` over `hybridCkaScheme sP.Dh sP.K kdf`, parameterized by an arbitrary query-bounded
     adversary predicate `AdvClass` (note: the reductions here track oracle query counts rather
     than native Word-RAM `(w, T, D, q_cka, q_prim)` bounds in `SessOracleAdvRAMWithin`).
   - **Hybrid `min` Bound (`hybridSessionInSecCka_le_min`):**
     `HybridSessionInSecCka ≤ min ε_classical ε_pq`, where `ε_classical = ε_ddh + ε_cl_prf` and
     `ε_pq = ε_mlkem_cca + ε_spqr_prf + δ_mlkem`. Under a CRQC (broken classical DDH,
     `ε_classical = 1`), `hybridSessionInSecCka_le_pq` unconditionally yields `≤ ε_pq` without
     requiring `Dh.Commutes`.

3. **Algebraic Plug-In to `HeadlineAbstract.sessionAbstractBound`:**
   - `sessionAbstractBound` (`HeadlineAbstract.lean` lines 394–408) depends on `E.cka` strictly
     monotonically across `hiddenSaltScalarBound`, `fig8AuthScalarBound`, and `fig8PrivScalarBound`.
   - **`sessionAbstractBound_withHybridCka_le_min`**,
     **`sessionAbstractBound_hybrid_instantiated_le_min`**, and
     **`sessionAbstractBound_hybrid_instantiated_le_pq`** (omitting `Dh.Commutes`) prove that
     substituting `E.cka := ε_hybrid` via `withHybridCkaInSec` yields the corresponding algebraic
     plug-in bound. Scope note: `withHybridCkaInSec` replaces ONLY `E.cka`; the remaining fields
     of `E : SessInSecValues` (`E.prng`, `E.extractPrf`, `E.rootPrg`, etc.) and `δ_dh` remain
     classical Double Ratchet terms from `HeadlineAbstract.lean`, so bounding `E.cka` alone is an
     algebraic CKA seam lemma rather than a full post-quantum session bound when classical DH
     fails.

4. **Idealized Root-Chain `PRFPRNG` & Post-Compromise Healing (`HeadlineAbstract.PrngGA` → `hybridRootPRNG`):**
   - Current classical headline (`HeadlineAbstract.lean` lines 100–101, 278–282):
     `PrngGA Pt := PRFPRNG.spec (BitVec 256) Pt (BitVec 256)` against `rootPRNG sP.C.F sP.encPt`.
   - Idealized hybrid combiner (`hybridRootPRNG sP.C.F := rootPRNG sP.C.F keyToBytes32`):
     absorbs the 32-byte hybrid epoch key `I_t = signalSpqrHybridKdf sP.C.F sP.encPt dh_t mlkem_ss_t`
     instead of a raw X25519 point `Pt`. (In deployed `LibsignalSession.lean`, `rootCreateChain`
     absorbs only X25519 DH, while SPQR epoch material enters Double Ratchet per-message via
     `MessageKeyGenerator.generateKeys` / `deriveMessageKeys` as the `pqrKey` HKDF salt.)
   - **`sessionSpqrHealing_le_brokenDh`** lifts `pcsPrfPrngHealAdvantage_hybridRootPRNG_le_brokenDh`
     directly onto any `sP : SessPrimBundle ℓ Pt`: even after total session corruption at `t_corr`
     AND complete classical X25519 scalar leakage (`revealDh`), one honest SPQR ML-KEM-768 epoch
     (`t_corr + 2`) heals all subsequent root-chain outputs back to pseudorandom up to
     `ε_mlkem_cca + ε_spqr_prf + δ_mlkem + Adv^{PRF-PRNG}_{hybridRootPRNG}`.

5. **SPQR V1 Chain Advance, Idealized Combiners & ML-KEM Failure Rate (`DEV-KFF1` / `sessionKemFailProbSingle`):**
   - In Signal's SPQR V1 wire protocol (`sessPrimAnsBudget` lines 140–141:
     `.spqrBraidSend`/`.spqrBraidRecv` at `2 ^ 20`, `.spqrChainFromVn`/`.spqrChainAddEpoch` at
     `2 ^ 23`), each logical ML-KEM-768 epoch message `(ek_next, ct_curr)` is streamed via braid
     chunks across one or more Double Ratchet messages and combined into `Chain.nextRoot` via
     `LibsignalSpqrV1.Chain.addEpoch` (`Chain.lean:421`), which is directly modeled by
     `Defs.spqrChainNextRootStep` (chaining the previous 32-byte `nextRoot` with
     `epochSecret.secret` and `chainAddEpochInfo` via HKDF).
   - By contrast, `Defs.signalSpqrHybridKdf`, its standalone KDF-order variant
     `Defs.signalSpqrChainOrderKdf` (proved in
     `BrokenDhPqReduction.revealDhAdvantage_signalSpqrChainOrderKdf_le_pq`), and
     `Defs.hybridRootPRNG` are idealized `DH + ML-KEM` hybrid root-KDF combiners (in deployed
     `LibsignalSession.lean`, SPQR epoch keys enter per-message via
     `MessageKeyGenerator.generateKeys` / `deriveMessageKeys` as `pqrKey` rather than inside
     `rootCreateChain`).
   - Nonzero ML-KEM-768 decapsulation failure (`MlKem.CorrectWith sP.K δ_mlkem`, corresponding to
     `sessionKemFailProbSingle` / `DEV-KFF1` in `HeadlineAbstract.lean`) enters explicitly as
     `+ δ_mlkem` per single-epoch bound and `+ q_ep * δ_mlkem` over `q_ep` epochs.
-/

set_option autoImplicit false

public section

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open MeasureTheory (Measure)
open MainSecurity (BitCodec)
open CryptoGames (MACScheme PRFPRNG WireAEAD)
open CryptoGames.CBC (AesKey Block Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.HKDF (DerivedMessageKeys deriveMessageKeys)
open CryptoGames.HMAC (ShaState keyToBytes32)
open CryptoGames.LibsignalAead (SerializedIdentityKeys WireCodec libsignalWireAead)
open CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.E2E (v1SessionRedsHaltedRaw)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E.Abstract
  (CkaGA SessAdvA SessPrimBundle SessInSecValues SessionQueryProfile SessionScenario ckaAnsBudget
   fsAuthSlotScalarBound fsPrivScalarBound hiddenSaltScalarBound
   fig8AuthScalarBound fig8PrivScalarBound sessionAbstractBound)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_prod)
open Computational.Proofs.Hndl.CompCli.Defs
  (SessHndlAdvClasses SessHndlInSecValues SessHndlPrimitiveBounds SessHndlRedsInClasses
   SmFsGuarded sessionHndlAdvantageBound sessionHndlScalarBound)
open Computational.Proofs.Hndl.CompCli.ZeroDdhSession
  (boolBias_gameRTrackHalted_hndl_le sessionHndlAdvantageBound_le_scalar
   sessionHndlScalarBound_mono_qep)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb)
open Computational.Proofs.Hndl.Spqr.Defs
  (DeployedSpqrMsgPipelineAdv MlKemSS HybridState HybridCoins HybridMsg
   deployedSpqrChainNextPrg deployedSpqrMsgKeyPrf deployedSpqrMsgPipelineAdvantage
   deployedSpqrMsgPipelineAdvantage_eq_boolDist deployedSpqrMsgPipelineBranch
   hybridCkaScheme signalSpqrHybridKdf hybridRootPRNG
   mlkemIndCcaAdvantage spqrChainAddEpochPRNG spqrDirChainNextStep
   spqrKdfPrf classicalKdfPrf dhDdhAdvantage
   liftToRevealDh MultiEpochHybridAdv multiEpochHybridAdvantage
   PcsPrfPrngAdv pcsPrfPrngHealAdvantage)
open Computational.Proofs.Hndl.Spqr.BrokenDhPqReduction
  (liftProbTo redMlKemCca redSpqrKdfPrf redSpqrKdfPrf_at_most_one_query hybridCkaAdvantage_le_pq)
open Computational.Proofs.Hndl.Spqr.ClassicalAndHybridMin
  (redDhDdh redClassicalKdfPrf hybridCkaAdvantage_le_min
   multiToSingleCkaRed multiEpochHybridAdvantage_le_sum_min)
open Computational.Proofs.Hndl.Spqr.PcsHealing
  (pcsPrngToRevealDhRed pcsPrngToPrngRed
   pcsPrfPrngHealAdvantage_hybridRootPRNG_le_brokenDh pcsPrfPrngHealAdvantage_le_brokenDh)
open Computational.Proofs.Hndl.Spqr.SingleUseBase (boolDist_triangle boolDist_triangle_three)

namespace Computational.Proofs.Hndl.Spqr.AdapterSeam

/-! ## 1. Hybrid Session CKA Insecurity Seam (`HybridCkaGA`, `HybridSessionInSecCka`) -/

/-- Hybrid `DH + ML-KEM-768` counterpart of `HeadlineAbstract.CkaGA Pt`. -/
abbrev HybridCkaGA (Pt : Type) :=
  CryptoGames.CKA.spec (HybridState (BitVec 256) Pt) (HybridCoins (BitVec 256))
    (HybridMsg Pt) (BitVec 256)

section HybridInSec

variable {Sc Pt CKey : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Sc] [SampleableType Pt]
  [SampleableType CKey]

/-- Hybrid CKA insecurity supremum matching `HeadlineAbstract.InSecCka` (`⨆ h_ep ≤ qep + 2`,
`Δ = 1`) over an arbitrary adversary class `AdvClass` (e.g., native word-RAM `(w, T, D, q_cka, q_prim)`). -/
@[expose] noncomputable def HybridSessionInSecCka (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (qep : ℕ)
    (AdvClass : ℕ → CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc)
      (HybridMsg Pt) CKey → Prop) : ℝ≥0∞ :=
  ⨆ (h_ep : ℕ) (_ : h_ep ≤ qep + 2)
    (B : CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey)
    (_ : AdvClass h_ep B),
    CryptoGames.CKA.advantage (hybridCkaScheme D K kdf) 1 h_ep B

/-- **Uniform Hybrid `min` Seam Theorem (`HybridSessionInSecCka`):**
Whenever every adversary `B ∈ AdvClass h_ep` (`h_ep ≤ qep + 2`) has its classical DDH+PRF
reductions bounded by `ε_classical` and its PQ ML-KEM-768 IND-CCA+PRF+failure reductions bounded
by `ε_pq`, `HybridSessionInSecCka` is bounded by `min ε_classical ε_pq`. -/
theorem hybridSessionInSecCka_le_min (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (qep : ℕ)
    (AdvClass : ℕ → CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc)
      (HybridMsg Pt) CKey → Prop)
    (ε_classical ε_pq : ℝ≥0∞)
    (hClassical : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      dhDdhAdvantage D (redDhDdh D K kdf h_ep B) +
      (classicalKdfPrf kdf).prfAdvantage (redClassicalKdfPrf D K kdf h_ep B) ≤ ε_classical)
    (hPq : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf h_ep (liftToRevealDh B)) +
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf h_ep (liftToRevealDh B)) +
      δ_mlkem ≤ ε_pq) :
    HybridSessionInSecCka D K kdf qep AdvClass ≤ min ε_classical ε_pq := by
  refine iSup_le fun h_ep => iSup_le fun hh => iSup_le fun B => iSup_le fun hB => ?_
  exact (hybridCkaAdvantage_le_min D hD K kdf δ_mlkem hCorr h_ep B).trans
    (min_le_min (hClassical h_ep hh B hB) (hPq h_ep hh B hB))

omit [SampleableType Pt] in
/-- **CRQC / Broken-DH Specialization (`HybridSessionInSecCka`):**
Requires ZERO assumption on classical DH `D` (not even `D.Commutes` or `SampleableType Pt`). -/
theorem hybridSessionInSecCka_le_pq (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (qep : ℕ)
    (AdvClass : ℕ → CryptoGames.CKA.Adversary (HybridState Sc Pt) (HybridCoins Sc)
      (HybridMsg Pt) CKey → Prop)
    (ε_pq : ℝ≥0∞)
    (hPq : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      mlkemIndCcaAdvantage K (redMlKemCca D K kdf h_ep (liftToRevealDh B)) +
      (spqrKdfPrf kdf).prfAdvantage (redSpqrKdfPrf D K kdf h_ep (liftToRevealDh B)) +
      δ_mlkem ≤ ε_pq) :
    HybridSessionInSecCka D K kdf qep AdvClass ≤ ε_pq := by
  refine iSup_le fun h_ep => iSup_le fun hh => iSup_le fun B => iSup_le fun hB => ?_
  exact (hybridCkaAdvantage_le_pq D K kdf δ_mlkem hCorr h_ep B).trans (hPq h_ep hh B hB)

/-- Multi-epoch hybrid CKA insecurity supremum over `q_ep` epochs. -/
@[expose] noncomputable def HybridMultiEpochSessionInSec (D : DHFun Sc Pt) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (q_ep : ℕ)
    (AdvClass : MultiEpochHybridAdv Pt CKey → Prop) : ℝ≥0∞ :=
  ⨆ (B : MultiEpochHybridAdv Pt CKey) (_ : AdvClass B),
    multiEpochHybridAdvantage D K kdf q_ep B

/-- **Multi-Epoch Hybrid `min` Seam Theorem:**
Over `q_ep` epochs, `HybridMultiEpochSessionInSec ≤ min (q_ep * ε_classical) (q_ep * ε_pq)`. -/
theorem hybridMultiEpochSessionInSec_le_min (D : DHFun Sc Pt) (hD : D.Commutes) (K : MlKem)
    (kdf : Pt → MlKemSS → CKey) (δ_mlkem : ℝ≥0∞) (hCorr : K.CorrectWith δ_mlkem) (q_ep : ℕ)
    (AdvClass : MultiEpochHybridAdv Pt CKey → Prop)
    (ε_classical ε_pq : ℝ≥0∞)
    (hClassical : ∀ B, AdvClass B → ∀ j < q_ep,
      dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)) +
      (classicalKdfPrf kdf).prfAdvantage
        (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)) ≤ ε_classical)
    (hPq : ∀ B, AdvClass B → ∀ j < q_ep,
      mlkemIndCcaAdvantage K
        (redMlKemCca D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
      δ_mlkem ≤ ε_pq) :
    HybridMultiEpochSessionInSec D K kdf q_ep AdvClass ≤
      min ((q_ep : ℝ≥0∞) * ε_classical) ((q_ep : ℝ≥0∞) * ε_pq) := by
  refine iSup_le fun B => iSup_le fun hB => ?_
  refine (multiEpochHybridAdvantage_le_sum_min D hD K kdf δ_mlkem hCorr q_ep B).trans ?_
  refine le_min ?_ ?_
  · calc ∑ j ∈ Finset.range q_ep,
          min
            (dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)) +
             (classicalKdfPrf kdf).prfAdvantage
               (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)))
            (mlkemIndCcaAdvantage K
               (redMlKemCca D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
             (spqrKdfPrf kdf).prfAdvantage
               (redSpqrKdfPrf D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
             δ_mlkem)
        ≤ ∑ _j ∈ Finset.range q_ep, ε_classical :=
          Finset.sum_le_sum fun j hj => (min_le_left _ _).trans (hClassical B hB j (Finset.mem_range.mp hj))
      _ = (q_ep : ℝ≥0∞) * ε_classical := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · calc ∑ j ∈ Finset.range q_ep,
          min
            (dhDdhAdvantage D (redDhDdh D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)) +
             (classicalKdfPrf kdf).prfAdvantage
               (redClassicalKdfPrf D K kdf (j + 1) (multiToSingleCkaRed q_ep j B)))
            (mlkemIndCcaAdvantage K
               (redMlKemCca D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
             (spqrKdfPrf kdf).prfAdvantage
               (redSpqrKdfPrf D K kdf (j + 1) (liftToRevealDh (multiToSingleCkaRed q_ep j B))) +
             δ_mlkem)
        ≤ ∑ _j ∈ Finset.range q_ep, ε_pq :=
          Finset.sum_le_sum fun j hj => (min_le_right _ _).trans (hPq B hB j (Finset.mem_range.mp hj))
      _ = (q_ep : ℝ≥0∞) * ε_pq := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end HybridInSec

/-! ## 2. Answer-Bit Budget Headroom Against `HeadlineAbstract.ckaAnsBudget = 2 ^ 17` -/

section AnswerBudget

/-- Incremental ML-KEM-768 encapsulation key `(hdr, ek)` bit width
(`(64 + 1152) * 8 = 9728` bits, matching `Defs.MlKemPk`). -/
@[expose] def mlkem768EkBits : ℕ := (64 + 1152) * 8

/-- ML-KEM-768 decapsulation key bit width (`2400 * 8 = 19200` bits). -/
@[expose] def mlkem768DkBits : ℕ := 2400 * 8

/-- ML-KEM-768 ciphertext bit width (`1088 * 8 = 8704` bits). -/
@[expose] def mlkem768CtBits : ℕ := 1088 * 8

/-- ML-KEM-768 shared secret bit width (`32 * 8 = 256` bits). -/
@[expose] def mlkem768SsBits : ℕ := 32 * 8

/-- Worst-case serialized bit width of `HybridState (BitVec 256) Pt` (sum-tag + X25519 scalar/point
+ sum-tag + ML-KEM-768 ek/dk). At `ptBits = 512`, `hybridStateMaxBits 512 = 19714` bits. -/
@[expose] def hybridStateMaxBits (ptBits : ℕ) : ℕ :=
  (1 + max 256 ptBits) + (1 + max mlkem768EkBits mlkem768DkBits)

/-- Serialized bit width of `HybridMsg Pt` (`Pt × MlKemPk × MlKemCt`).
At `ptBits = 512`, `hybridMsgBits 512 = 512 + 9728 + 8704 = 18944` bits. -/
@[expose] def hybridMsgBits (ptBits : ℕ) : ℕ :=
  ptBits + mlkem768EkBits + mlkem768CtBits

/-- Worst-case serialized bit width of any `HybridCkaGA Pt` oracle response (`Option (Msg × CKey)`
or `Option HybridState`). At `ptBits = 512`, `hybridCkaAnsMaxBits 512 = 19715` bits. -/
@[expose] def hybridCkaAnsMaxBits (ptBits : ℕ) : ℕ :=
  max (1 + hybridMsgBits ptBits + 256) (1 + hybridStateMaxBits ptBits)

/-- Every `HybridCkaGA` response for curve points with `ptBits ≤ 512` (the exact bound required by
`HeadlineAbstract.SessionSecureAbstractAt`) fits well inside `2 ^ 17 = 131072` bits. -/
theorem hybridCkaAnsMaxBits_le_two_pow_17 (ptBits : ℕ) (hpt : ptBits ≤ 512) :
    hybridCkaAnsMaxBits ptBits ≤ 2 ^ 17 := by
  unfold hybridCkaAnsMaxBits hybridMsgBits hybridStateMaxBits
    mlkem768EkBits mlkem768DkBits mlkem768CtBits
  omega

/-- Direct compatibility with `HeadlineAbstract.ckaAnsBudget` (`= 2 ^ 17` for every query). -/
theorem hybridCkaAnsMaxBits_le_headline_ckaAnsBudget {Pt : Type} (ptBits : ℕ) (hpt : ptBits ≤ 512)
    (q : (CkaGA Pt).Domain) :
    hybridCkaAnsMaxBits ptBits ≤ ckaAnsBudget q :=
  hybridCkaAnsMaxBits_le_two_pow_17 ptBits hpt

end AnswerBudget

/-! ## 3. Monotonicity & Hybrid `min` Plug-In for `HeadlineAbstract.sessionAbstractBound` -/

section SessionBoundMonotonicity

/-- Replace only the `.cka` field of `HeadlineAbstract.SessInSecValues` with `ε_cka`. -/
@[expose] def withHybridCkaInSec (E : SessInSecValues) (ε_cka : ℝ≥0∞) : SessInSecValues :=
  { E with cka := ε_cka }

private theorem fsAuthSlotScalarBound_withHybridCka (qR : ℕ) (E : SessInSecValues) (ε : ℝ≥0∞) :
    fsAuthSlotScalarBound qR (withHybridCkaInSec E ε) = fsAuthSlotScalarBound qR E := rfl

private theorem fsPrivScalarBound_withHybridCka (C : Crypto) (qR qd : ℕ) (E : SessInSecValues)
    (ε : ℝ≥0∞) :
    fsPrivScalarBound C qR qd (withHybridCkaInSec E ε) = fsPrivScalarBound C qR qd E := rfl

/-- `HeadlineAbstract.hiddenSaltScalarBound` is monotone in `E.cka`. -/
theorem hiddenSaltScalarBound_mono_cka {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    (E : SessInSecValues) {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂) :
    hiddenSaltScalarBound C Dh encPt qep q δ (withHybridCkaInSec E ε₁) ≤
      hiddenSaltScalarBound C Dh encPt qep q δ (withHybridCkaInSec E ε₂) := by
  unfold hiddenSaltScalarBound
  dsimp only [withHybridCkaInSec]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl) le_rfl
  · refine Finset.sum_le_sum fun _ _ => add_le_add (add_le_add (add_le_add h le_rfl) ?_) le_rfl
    exact Finset.sum_le_sum fun _ _ => le_of_eq (by simp [fsAuthSlotScalarBound])
  · refine Finset.sum_le_sum fun _ _ => add_le_add (add_le_add (add_le_add h le_rfl) ?_) le_rfl
    exact Finset.sum_le_sum fun _ _ => le_of_eq (by simp [fsAuthSlotScalarBound])
  · refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      add_le_add (add_le_add h ?_) le_rfl
    refine Finset.sum_le_sum fun _ _ => add_le_add le_rfl ?_
    exact Finset.sum_le_sum fun _ _ => le_of_eq (by simp [fsAuthSlotScalarBound])

/-- `HeadlineAbstract.fig8AuthScalarBound` is monotone in `E.cka`. -/
theorem fig8AuthScalarBound_mono_cka (C : Crypto) (qep q : ℕ) (E : SessInSecValues)
    {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂) :
    fig8AuthScalarBound C qep q (withHybridCkaInSec E ε₁) ≤
      fig8AuthScalarBound C qep q (withHybridCkaInSec E ε₂) := by
  unfold fig8AuthScalarBound
  dsimp only [withHybridCkaInSec]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => add_le_add (add_le_add h ?_) le_rfl) zero_le
  refine Finset.sum_le_sum fun _ _ => add_le_add le_rfl ?_
  exact Finset.sum_le_sum fun _ _ => le_of_eq (by simp [fsAuthSlotScalarBound])

/-- `HeadlineAbstract.fig8PrivScalarBound` is monotone in `E.cka`. -/
theorem fig8PrivScalarBound_mono_cka (C : Crypto) (qep q : ℕ) (E : SessInSecValues)
    {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂) :
    fig8PrivScalarBound C qep q (withHybridCkaInSec E ε₁) ≤
      fig8PrivScalarBound C qep q (withHybridCkaInSec E ε₂) := by
  unfold fig8PrivScalarBound
  dsimp only [withHybridCkaInSec]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => add_le_add (add_le_add ?_ ?_) ?_) zero_le
  · refine Finset.sum_le_sum fun _ _ =>
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h zero_le)
        (mul_le_mul_of_nonneg_left h zero_le)) le_rfl
  · exact le_of_eq (by simp [fsPrivScalarBound, fsAuthSlotScalarBound])
  · exact le_of_eq (by simp [fsPrivScalarBound, fsAuthSlotScalarBound])

/-- **`HeadlineAbstract.sessionAbstractBound` is strictly monotone in `E.cka`.** -/
theorem sessionAbstractBound_mono_cka {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    (E : SessInSecValues) {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂) :
    sessionAbstractBound C Dh encPt qep q δ (withHybridCkaInSec E ε₁) ≤
      sessionAbstractBound C Dh encPt qep q δ (withHybridCkaInSec E ε₂) := by
  unfold sessionAbstractBound
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (fig8AuthScalarBound_mono_cka C qep q E h) zero_le
  · exact fig8PrivScalarBound_mono_cka C qep q E h
  · exact mul_le_mul_of_nonneg_left (hiddenSaltScalarBound_mono_cka C Dh encPt qep q δ E h) zero_le

/-- **Hybrid `min` Plug-In Theorem for `HeadlineAbstract.sessionAbstractBound`:**
Replacing `E.cka` with any hybrid CKA insecurity `ε_hybrid ≤ min ε_classical ε_pq` bounds the
full `sessionAbstractBound` by the minimum of its classical-DDH and post-quantum-ML-KEM
evaluations. -/
theorem sessionAbstractBound_withHybridCka_le_min {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessInSecValues) {ε_hybrid ε_classical ε_pq : ℝ≥0∞}
    (h : ε_hybrid ≤ min ε_classical ε_pq) :
    sessionAbstractBound C Dh encPt qep q δ (withHybridCkaInSec E ε_hybrid) ≤
      min (sessionAbstractBound C Dh encPt qep q δ (withHybridCkaInSec E ε_classical))
          (sessionAbstractBound C Dh encPt qep q δ (withHybridCkaInSec E ε_pq)) :=
  le_min
    (sessionAbstractBound_mono_cka C Dh encPt qep q δ E (h.trans (min_le_left _ _)))
    (sessionAbstractBound_mono_cka C Dh encPt qep q δ E (h.trans (min_le_right _ _)))

/-- **Instantiated `SessPrimBundle` Hybrid CKA Plug-In Theorem (`min` Branch):**
For any `HeadlineAbstract.SessPrimBundle ℓ Pt` (`sP`), plugging `HybridSessionInSecCka` (at
`signalSpqrHybridKdf sP.C.F sP.encPt`) into `sessionAbstractBound` via `withHybridCkaInSec` yields
the minimum of the classical-CKA and post-quantum-CKA evaluations of `sessionAbstractBound`.

**Scope boundaries:**
1. `withHybridCkaInSec E ε_h` replaces ONLY `E.cka`; the remaining fields of `E : SessInSecValues`
   (`E.prng`, `E.extractPrf`, `E.rootPrg`, `E.chainPrg`, `E.saltPrf`, `E.multiWireOtcca`,
   `E.expandPrg`) and `δ_dh` remain classical Double Ratchet terms from `HeadlineAbstract.lean`,
   so bounding `E.cka` by `ε_pq` alone is an algebraic CKA plug-in bound rather than a full
   post-quantum session bound when classical DH fails.
2. `AdvClass` in `HybridSessionInSecCka` is an arbitrary query-bounded `Prop` predicate whose
   reductions (`redDhDdh`, `redClassicalKdfPrf`, `redMlKemCca`, `redSpqrKdfPrf`) track oracle
   query counts rather than native Word-RAM `(w, T, D, q_cka, q_prim)` bounds in
   `HeadlineAbstract.SessOracleAdvRAMWithin`.
3. `hD : sP.Dh.Commutes` is used only for the classical DDH branch; for the unconditional PQ
   plug-in without `hD`, see `sessionAbstractBound_hybrid_instantiated_le_pq`. -/
theorem sessionAbstractBound_hybrid_instantiated_le_min {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (sP : SessPrimBundle ℓ Pt) (hD : sP.Dh.Commutes)
    (δ_mlkem δ_dh : ℝ≥0∞) (hCorr : sP.K.CorrectWith δ_mlkem) (qep q : ℕ)
    (E : SessInSecValues)
    (AdvClass : ℕ → CryptoGames.CKA.Adversary (HybridState (BitVec 256) Pt)
      (HybridCoins (BitVec 256)) (HybridMsg Pt) (BitVec 256) → Prop)
    (ε_classical ε_pq : ℝ≥0∞)
    (hClassical : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      dhDdhAdvantage sP.Dh (redDhDdh sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep B) +
      (classicalKdfPrf (signalSpqrHybridKdf sP.C.F sP.encPt)).prfAdvantage
        (redClassicalKdfPrf sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep B) ≤
        ε_classical)
    (hPq : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      mlkemIndCcaAdvantage sP.K
        (redMlKemCca sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep (liftToRevealDh B)) +
      (spqrKdfPrf (signalSpqrHybridKdf sP.C.F sP.encPt)).prfAdvantage
        (redSpqrKdfPrf sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep (liftToRevealDh B)) +
      δ_mlkem ≤ ε_pq) :
    let ε_h := HybridSessionInSecCka sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) qep AdvClass
    sessionAbstractBound sP.C sP.Dh sP.encPt qep q δ_dh (withHybridCkaInSec E ε_h) ≤
      min (sessionAbstractBound sP.C sP.Dh sP.encPt qep q δ_dh (withHybridCkaInSec E ε_classical))
          (sessionAbstractBound sP.C sP.Dh sP.encPt qep q δ_dh (withHybridCkaInSec E ε_pq)) :=
  sessionAbstractBound_withHybridCka_le_min sP.C sP.Dh sP.encPt qep q δ_dh E
    (hybridSessionInSecCka_le_min sP.Dh hD sP.K (signalSpqrHybridKdf sP.C.F sP.encPt)
      δ_mlkem hCorr qep AdvClass ε_classical ε_pq hClassical hPq)

/-- **Instantiated `SessPrimBundle` Post-Quantum CKA Plug-In Theorem (No `Dh.Commutes`):**
Sibling of `sessionAbstractBound_hybrid_instantiated_le_min` that omits `hD : sP.Dh.Commutes`
and bounds the substituted `E.cka` slot directly by the post-quantum branch `ε_pq`.
Same scope boundaries as `sessionAbstractBound_hybrid_instantiated_le_min`: `withHybridCkaInSec`
replaces only `E.cka` (leaving the remaining classical terms in `E` and `δ_dh` untouched), and
`AdvClass` is a query-bounded `Prop` predicate rather than Word-RAM `SessOracleAdvRAMWithin`. -/
theorem sessionAbstractBound_hybrid_instantiated_le_pq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (sP : SessPrimBundle ℓ Pt)
    (δ_mlkem δ_dh : ℝ≥0∞) (hCorr : sP.K.CorrectWith δ_mlkem) (qep q : ℕ)
    (E : SessInSecValues)
    (AdvClass : ℕ → CryptoGames.CKA.Adversary (HybridState (BitVec 256) Pt)
      (HybridCoins (BitVec 256)) (HybridMsg Pt) (BitVec 256) → Prop)
    (ε_pq : ℝ≥0∞)
    (hPq : ∀ h_ep ≤ qep + 2, ∀ B, AdvClass h_ep B →
      mlkemIndCcaAdvantage sP.K
        (redMlKemCca sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep (liftToRevealDh B)) +
      (spqrKdfPrf (signalSpqrHybridKdf sP.C.F sP.encPt)).prfAdvantage
        (redSpqrKdfPrf sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) h_ep (liftToRevealDh B)) +
      δ_mlkem ≤ ε_pq) :
    let ε_h := HybridSessionInSecCka sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt) qep AdvClass
    sessionAbstractBound sP.C sP.Dh sP.encPt qep q δ_dh (withHybridCkaInSec E ε_h) ≤
      sessionAbstractBound sP.C sP.Dh sP.encPt qep q δ_dh (withHybridCkaInSec E ε_pq) :=
  sessionAbstractBound_mono_cka sP.C sP.Dh sP.encPt qep q δ_dh E
    (hybridSessionInSecCka_le_pq sP.Dh sP.K (signalSpqrHybridKdf sP.C.F sP.encPt)
      δ_mlkem hCorr qep AdvClass ε_pq hPq)

end SessionBoundMonotonicity

/-! ## 4. Session `SessPrimBundle` Broken-DH Post-Compromise Healing Seam -/

section SessionHealingSeam

/-- **Session-Level Broken-DH SPQR Post-Compromise Healing Seam (`SessPrimBundle`):**
Directly connects `HeadlineAbstract.SessPrimBundle ℓ Pt` to our broken-DH multi-step `PRFPRNG`
healing theorem for `signalSpqrHybridKdf sP.C.F sP.encPt` and `hybridRootPRNG sP.C.F`: even with
ALL classical X25519 ratchet scalars exposed at every epoch via `revealDh` and total session state
corruption at `t_corr`, one honest ML-KEM-768 epoch (`t_corr + 2`) heals all subsequent root-chain
outputs back to pseudorandom up to `ε_mlkem_cca + ε_spqr_prf + δ_mlkem + Adv^{PRF-PRNG}`. -/
theorem sessionSpqrHealing_le_brokenDh {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (sP : SessPrimBundle ℓ Pt) (δ_mlkem : ℝ≥0∞) (hCorr : sP.K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsPrfPrngAdv (BitVec 256) Pt (BitVec 256) (BitVec 256)) :
    let kdf := signalSpqrHybridKdf sP.C.F sP.encPt
    let prng := hybridRootPRNG sP.C.F
    pcsPrfPrngHealAdvantage sP.Dh sP.K kdf prng t_corr A ≤
      mlkemIndCcaAdvantage sP.K
        (redMlKemCca sP.Dh sP.K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf sP.Dh sP.K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
      δ_mlkem +
      PRFPRNG.advantage prng (pcsPrngToPrngRed sP.Dh sP.K kdf t_corr A) :=
  pcsPrfPrngHealAdvantage_hybridRootPRNG_le_brokenDh sP.Dh sP.K
    (signalSpqrHybridKdf sP.C.F sP.encPt) sP.C.F δ_mlkem hCorr t_corr A

end SessionHealingSeam

/-! ## 5. Deployed SPQR V1 `Chain.addEpoch` Broken-DH Epoch Healing (Zero DH, Zero `SpqrKdfPrf`) -/

section DeployedSpqrChainHealing

private theorem simulateQ_prf_zero_queries_evalDist {Key Input Tag : Type}
    [DecidableEq Input] [SampleableType Tag]
    (mac : MACScheme Key Input Tag) (oa : OracleComp (unifSpec + MACScheme.prfSpec Input Tag) Bool)
    (h0 : oa.IsQueryBoundP (fun q => q.isRight) 0)
    (st₁ st₂ : MACScheme.PRFState Key Input Tag) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (MACScheme.PRFState Key Input Tag) ProbComp) + MACScheme.prfEval mac
    𝒟[(simulateQ impl oa).run' st₁] = 𝒟[(simulateQ impl oa).run' st₂] := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing st₁ st₂ with
  | pure a =>
    simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    cases q with
    | inl n =>
      have hLift : ∀ st,
          ((simulateQ impl
              (liftM (OracleSpec.query (spec := unifSpec + MACScheme.prfSpec Input Tag) (.inl n)) >>= k)).run' st) =
            (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u =>
              (simulateQ impl (k u)).run' st := fun st => by
        simp only [impl, StateT.run'_eq, simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inl,
          QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, map_bind]
        show (((StateT.lift (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))).run st) >>= _) = _
        simp [StateT.run_lift]
      rw [hLift st₁, hLift st₂]
      exact evalDist_bind_congr _ _ _ fun u => ih u (h0.2 u) st₁ st₂
    | inr x =>
      exact absurd (h0.1.resolve_left (by simp)) (by omega)

/-- Any PRF adversary making at most 1 oracle query has **identically zero** PRF advantage against
the direct-key scheme `MACScheme.mk (fun k _ => k)` (since a single query in both real and ideal
worlds simply returns one fresh uniform key). -/
theorem constKeyPrf_prfAdvantage_eq_zero_of_one_query {Key Input : Type}
    [DecidableEq Input] [SampleableType Key]
    (A : MACScheme.PRFAdversary Input Key)
    (h1 : A.IsQueryBoundP (fun q => q.isRight) 1) :
    (MACScheme.mk (fun (k : Key) (_ : Input) => k)).prfAdvantage A = 0 := by
  let mac : MACScheme Key Input Key := ⟨fun k _ => k⟩
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (MACScheme.PRFState Key Input Key) ProbComp) + MACScheme.prfEval mac
  have hAux : ∀ (oa : OracleComp (unifSpec + MACScheme.prfSpec Input Key) Bool),
      oa.IsQueryBoundP (fun q => q.isRight) 1 →
      𝒟[($ᵗ Key : ProbComp Key) >>= fun k => (simulateQ impl oa).run' { key := k, b := true }] =
        𝒟[($ᵗ Key : ProbComp Key) >>= fun k => (simulateQ impl oa).run' { key := k, b := false }] := by
    intro oa hoa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      simp
    | query_bind q k ih =>
      rw [isQueryBoundP_query_bind_iff] at hoa
      cases q with
      | inl n =>
        have hStep : ∀ b : Bool,
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              (simulateQ impl
                (liftM (OracleSpec.query (spec := unifSpec + MACScheme.prfSpec Input Key) (.inl n)) >>= k)).run'
                { key, b }) =
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u =>
                (simulateQ impl (k u)).run' { key, b }) := fun b => by
          refine bind_congr fun key => ?_
          simp only [impl, StateT.run'_eq, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
            StateT.run_bind, map_bind]
          show (((StateT.lift (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))).run
            ({ key, b } : MACScheme.PRFState Key Input Key)) >>= _) = _
          simp [StateT.run_lift]
        rw [hStep true, hStep false,
          OracleComp.evalDist_bind_bind_swap ($ᵗ Key : ProbComp Key),
          OracleComp.evalDist_bind_bind_swap ($ᵗ Key : ProbComp Key)]
        exact evalDist_bind_congr _ _ _ fun u => ih u (by simpa using hoa.2 u)
      | inr x =>
        have h0 : ∀ r, (k r).IsQueryBoundP (fun q => q.isRight) 0 := fun r => by
          simpa using hoa.2 r
        have hT :
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              (simulateQ impl
                (liftM (OracleSpec.query (spec := unifSpec + MACScheme.prfSpec Input Key) (.inr x)) >>= k)).run'
                { key, b := true }) =
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              ($ᵗ Key : ProbComp Key) >>= fun t =>
                (simulateQ impl (k t)).run' { key, b := true, table := [(x, t)] }) := by
          refine bind_congr fun key => ?_
          simp only [impl, StateT.run'_eq, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_bind, map_bind]
          simp
        have hF :
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              (simulateQ impl
                (liftM (OracleSpec.query (spec := unifSpec + MACScheme.prfSpec Input Key) (.inr x)) >>= k)).run'
                { key, b := false }) =
            (($ᵗ Key : ProbComp Key) >>= fun key =>
              (simulateQ impl (k key)).run' { key, b := false, table := [] }) := by
          refine bind_congr fun key => ?_
          simp only [impl, StateT.run'_eq, simulateQ_bind, simulateQ_spec_query,
            QueryImpl.add_apply_inr, MACScheme.prfEval, StateT.run_bind, map_bind]
          simp [mac]
        rw [hT, hF]
        have hDropKey :
            𝒟[($ᵗ Key : ProbComp Key) >>= fun key =>
              ($ᵗ Key : ProbComp Key) >>= fun t =>
                (simulateQ impl (k t)).run' { key, b := true, table := [(x, t)] }] =
            𝒟[($ᵗ Key : ProbComp Key) >>= fun _ =>
              ($ᵗ Key : ProbComp Key) >>= fun t =>
                (simulateQ impl (k t)).run' { key := t, b := false, table := [] }] :=
          evalDist_bind_congr _ _ _ fun key =>
            evalDist_bind_congr _ _ _ fun t =>
              simulateQ_prf_zero_queries_evalDist mac (k t) (h0 t) _ _
        rw [hDropKey, OracleComp.evalDist_bind_const]
  rw [MACScheme.prfAdvantage_eq_boolDist]
  have hEq : 𝒟[mac.branch true A] = 𝒟[mac.branch false A] := hAux A h1
  change 𝒟[mac.branch true A].boolDist 𝒟[mac.branch false A] = 0
  rw [hEq]
  simp [Measure.boolDist]

/-- **Deployed SPQR V1 `Chain.addEpoch` Broken-DH Post-Compromise Healing Theorem (Zero DH, Zero
`SpqrKdfPrf`):**
Instantiates broken-DH multi-step `PRFPRNG` healing directly on the **actual deployed SPQR V1
root-KDF** `spqrChainAddEpochPRNG sP.C.F` (`LibsignalSpqrV1.Chain.addEpoch`, `Chain.lean:421`)
with raw ML-KEM-768 shared secret input `kdf := fun _ ss => ss` (zero classical DH mixing!).
Because `redSpqrKdfPrf` makes at most 1 PRF query (`redSpqrKdfPrf_at_most_one_query`), its
`SpqrKdfPrf` term vanishes identically (`= 0`), yielding a pure PQ healing bound in terms of
`mlkemIndCcaAdvantage`, `δ_mlkem`, and `PRFPRNG.advantage (spqrChainAddEpochPRNG sP.C.F)` only. -/
theorem deployedSpqrChainHealing_le_brokenDh {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (sP : SessPrimBundle ℓ Pt) (δ_mlkem : ℝ≥0∞) (hCorr : sP.K.CorrectWith δ_mlkem) (t_corr : ℕ)
    (A : PcsPrfPrngAdv (BitVec 256) Pt (BitVec 256) (BitVec 256 × BitVec 256)) :
    let kdf : Pt → MlKemSS → MlKemSS := fun _ ss => ss
    let prng := spqrChainAddEpochPRNG sP.C.F
    pcsPrfPrngHealAdvantage sP.Dh sP.K kdf prng t_corr A ≤
      mlkemIndCcaAdvantage sP.K
        (redMlKemCca sP.Dh sP.K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) +
      δ_mlkem +
      PRFPRNG.advantage prng (pcsPrngToPrngRed sP.Dh sP.K kdf t_corr A) := by
  intro kdf prng
  have hBase := pcsPrfPrngHealAdvantage_le_brokenDh sP.Dh sP.K kdf prng δ_mlkem hCorr t_corr A
  have hZero :
      (spqrKdfPrf kdf).prfAdvantage
        (redSpqrKdfPrf sP.Dh sP.K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A)) = 0 :=
    constKeyPrf_prfAdvantage_eq_zero_of_one_query
      (redSpqrKdfPrf sP.Dh sP.K kdf (t_corr + 2) (pcsPrngToRevealDhRed prng t_corr A))
      (redSpqrKdfPrf_at_most_one_query sP.Dh sP.K kdf (t_corr + 2)
        (pcsPrngToRevealDhRed prng t_corr A))
  rw [hZero, add_zero] at hBase
  exact hBase

end DeployedSpqrChainHealing

/-! ## 6. Deployed SPQR V1 Per-Message Broken-DH OT-CCA Security
(`ChainEpochDirection.nextKeyInternal` → `HKDF.deriveMessageKeys` → `libsignalWireAead`) -/

section DeployedSpqrMsgPipeline

/-- Explicit PRG reduction from the deployed SPQR V1 per-message pipeline to
`deployedSpqrChainNextPrg F ctr` (`ChainEpochDirection.nextKeyInternal`). -/
@[expose] def deployedSpqrMsgToPrgRed {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (b : Bool) (A : DeployedSpqrMsgPipelineAdv H ℓ St) :
    PRGScheme.PRGAdversary (BitVec 256 × List.Vector (BitVec 8) 32) := fun ⟨next', pqrKey⟩ => do
  let (drSeed, st) ← A.stage1 next'
  let mk := deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)
  let ae := libsignalWireAead E D F ℓ codec addrs expected
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
    (ae.wireEncrypt + ae.wireDecrypt)
  (simulateQ impl (A.stage2 st)).run' { key := mk, b }

/-- Explicit 1-query PRF reduction from the deployed SPQR V1 per-message pipeline to
`deployedSpqrMsgKeyPrf F` (`HKDF.deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)`). -/
@[expose] def deployedSpqrMsgToPrfRed {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (b : Bool) (A : DeployedSpqrMsgPipelineAdv H ℓ St) :
    MACScheme.PRFAdversary (BitVec 256) DerivedMessageKeys :=
  ((do
    let next' ← liftProbTo ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    let (drSeed, st) ← liftProbTo (A.stage1 next')
    let mk ← query (spec := unifSpec + MACScheme.prfSpec (BitVec 256) DerivedMessageKeys) (.inr drSeed)
    let ae := libsignalWireAead E D F ℓ codec addrs expected
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
      (ae.wireEncrypt + ae.wireDecrypt)
    liftProbTo ((simulateQ impl (A.stage2 st)).run' { key := mk, b })) :
    OracleComp (unifSpec + MACScheme.prfSpec (BitVec 256) DerivedMessageKeys) Bool)

/-- Explicit Wire OT-CCA reduction from the deployed SPQR V1 per-message pipeline to
`libsignalWireAead E D F ℓ codec addrs expected`. -/
@[expose] def deployedSpqrMsgToWireRed {H St : Type} {ℓ : ℕ}
    (A : DeployedSpqrMsgPipelineAdv H ℓ St) :
    WireAEAD.WireAdversary SerializedIdentityKeys H (Plain ℓ) (List (BitVec 8)) (BitVec 64) :=
  ((do
    let next' ← liftProbTo ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    let (_, st) ← liftProbTo (A.stage1 next')
    A.stage2 st) :
    OracleComp (unifSpec + WireAEAD.wireSpec SerializedIdentityKeys H (Plain ℓ) (List (BitVec 8)) (BitVec 64)) Bool)

private theorem simulateQ_liftProbTo_stateT_run {ι σ α : Type} {G : OracleSpec.{0, 0} ι}
    (implG : QueryImpl G (StateT σ ProbComp)) (p : ProbComp α) (st : σ) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + implG)
        (liftProbTo p)).run st) =
      (fun a => (a, st)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [liftProbTo]
  | query_bind u k ih =>
    have h1 : liftProbTo (S := G) (liftM (OracleSpec.query u) >>= k) =
        query (spec := unifSpec + G) (.inl u) >>= fun r => liftProbTo (k r) := by
      unfold liftProbTo
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [h1, simulateQ_bind, SingleUseBase.simulateQ_query_apply, StateT.run_bind]
    simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
    change (((StateT.lift (query (spec := unifSpec) u : ProbComp _)).run st) >>= _) = _
    simp only [StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun r => ih r

/-- **Deployed SPQR V1 Per-Message Broken-DH OT-CCA Theorem:**
Even when classical X25519 DH is completely broken (so the adversary adaptively chooses the Double
Ratchet message seed `drSeed` AFTER receiving the leaked forward SPQR directional chain state
`next'`), the **actual deployed SPQR V1 per-message pipeline**
(`ChainEpochDirection.nextKeyInternal` → `HKDF.deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)`
→ `libsignalWireAead E D F ℓ codec addrs expected`) achieves full one-time wire CCA security up to
`2 * Adv^{PRG}_{deployedSpqrChainNextPrg} + 2 * Adv^{PRF}_{deployedSpqrMsgKeyPrf} + Adv^{wire-ot-cca}_{libsignalWireAead}`. -/
theorem deployedSpqrMsgPipeline_le_brokenDh {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (ctr : BitVec 32) (A : DeployedSpqrMsgPipelineAdv H ℓ St) :
    deployedSpqrMsgPipelineAdvantage E D F ℓ codec addrs expected ctr A ≤
      (deployedSpqrChainNextPrg F ctr).prgAdvantage
        (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected true A) +
      (deployedSpqrChainNextPrg F ctr).prgAdvantage
        (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected false A) +
      (deployedSpqrMsgKeyPrf F).prfAdvantage
        (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected true A) +
      (deployedSpqrMsgKeyPrf F).prfAdvantage
        (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected false A) +
      (libsignalWireAead E D F ℓ codec addrs expected).wireOtccaAdvantage
        (deployedSpqrMsgToWireRed A) := by
  let ae := libsignalWireAead E D F ℓ codec addrs expected
  let wireRun : Bool → DerivedMessageKeys → St → ProbComp Bool := fun b mk st =>
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
      (ae.wireEncrypt + ae.wireDecrypt)
    (simulateQ impl (A.stage2 st)).run' { key := mk, b }
  let mid1 : Bool → ProbComp Bool := fun b =>
    PRGScheme.prgIdealExperiment (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected b A)
  let mid2 : Bool → ProbComp Bool := fun b => do
    let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    let (_, st) ← A.stage1 next'
    let mk ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
    wireRun b mk st
  have hHop1 : ∀ b : Bool,
      𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr b A].boolDist 𝒟[mid1 b] =
        (deployedSpqrChainNextPrg F ctr).prgAdvantage
          (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected b A) := fun _ => rfl
  have hPrfFalse : ∀ b : Bool,
      𝒟[(deployedSpqrMsgKeyPrf F).branch false
          (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected b A)] =
        𝒟[mid1 b] := by
    intro b
    have hMid1 :
        𝒟[mid1 b] =
        𝒟[do
            let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            let pqrKey ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
            let (drSeed, st) ← A.stage1 next'
            wireRun b (deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)) st] := by
      have hEq : mid1 b =ᵈ
          (do
            let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            let pqrKey ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
            let (drSeed, st) ← A.stage1 next'
            wireRun b (deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)) st) := by
        unfold mid1 PRGScheme.prgIdealExperiment deployedSpqrMsgToPrgRed
        refine (EvalDistEq.bind_left
          (evalDistEq_uniformSample_prod (α := BitVec 256) (β := List.Vector (BitVec 8) 32)) _).trans ?_
        simp [bind_assoc, wireRun, ae]
      exact hEq.evalDist_eq
    rw [hMid1]
    unfold MACScheme.branch deployedSpqrMsgToPrfRed
    have hL :
        (do
          let key ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
          let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          let (drSeed, st) ← A.stage1 next'
          wireRun b (deriveMessageKeys F (some key) (keyToBytes32 drSeed)) st) =
        (do
          let key ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
          (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (MACScheme.PRFState (List.Vector (BitVec 8) 32) (BitVec 256) DerivedMessageKeys)
                    ProbComp) +
                MACScheme.prfEval (deployedSpqrMsgKeyPrf F))
              (do
                let next' ← liftProbTo ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                let (drSeed, st) ← liftProbTo (A.stage1 next')
                let mk ← query (spec := unifSpec + MACScheme.prfSpec (BitVec 256) DerivedMessageKeys)
                  (.inr drSeed)
                liftProbTo (wireRun b mk st))).run'
              { key := key, b := false }) := by
      refine bind_congr fun key => ?_
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_liftProbTo_stateT_run,
        SingleUseBase.simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval,
        StateT.run_get, StateT.run_pure, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun next' => bind_congr fun ⟨drSeed, st⟩ => ?_
      simp [deployedSpqrMsgKeyPrf, wireRun, ae]
    rw [← hL, OracleComp.evalDist_bind_bind_swap ($ᵗ List.Vector (BitVec 8) 32) ($ᵗ BitVec 256)]
  have hPrfTrue : ∀ b : Bool,
      𝒟[(deployedSpqrMsgKeyPrf F).branch true
          (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected b A)] =
        𝒟[mid2 b] := by
    intro b
    unfold MACScheme.branch deployedSpqrMsgToPrfRed mid2
    have hL :
        (do
          let _ ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
          let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          let (_, st) ← A.stage1 next'
          let mk ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
          wireRun b mk st) =
        (do
          let key ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
          (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (MACScheme.PRFState (List.Vector (BitVec 8) 32) (BitVec 256) DerivedMessageKeys)
                    ProbComp) +
                MACScheme.prfEval (deployedSpqrMsgKeyPrf F))
              (do
                let next' ← liftProbTo ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                let (drSeed, st) ← liftProbTo (A.stage1 next')
                let mk ← query (spec := unifSpec + MACScheme.prfSpec (BitVec 256) DerivedMessageKeys)
                  (.inr drSeed)
                liftProbTo (wireRun b mk st))).run'
              { key := key, b := true }) := by
      refine bind_congr fun key => ?_
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_liftProbTo_stateT_run,
        SingleUseBase.simulateQ_query_apply, QueryImpl.add_apply_inr, MACScheme.prfEval,
        StateT.run_get, StateT.run_set, StateT.run_pure, ↓reduceIte, List.lookup_nil,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun next' => bind_congr fun ⟨drSeed, st⟩ => ?_
      change _ = (((StateT.lift ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)).run
          ({ key := key, b := true } :
            MACScheme.PRFState (List.Vector (BitVec 8) 32) (BitVec 256) DerivedMessageKeys)) >>= _)
      simp [StateT.run_lift, wireRun, ae]
    rw [← hL, OracleComp.evalDist_bind_const]
  have hHop2 : ∀ b : Bool,
      𝒟[mid1 b].boolDist 𝒟[mid2 b] =
        (deployedSpqrMsgKeyPrf F).prfAdvantage
          (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected b A) := by
    intro b
    rw [MACScheme.prfAdvantage_eq_boolDist, hPrfTrue b, hPrfFalse b]
    simp [Measure.boolDist, ENNReal.absDiff_comm]
  have hHop3 :
      𝒟[mid2 true].boolDist 𝒟[mid2 false] =
        ae.wireOtccaAdvantage (deployedSpqrMsgToWireRed A) := by
    let wireBranch : Bool → ProbComp Bool := fun b => do
      let key ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
        (ae.wireEncrypt + ae.wireDecrypt)
      (simulateQ impl (deployedSpqrMsgToWireRed A)).run' { key, b }
    have hAdvEq : ae.wireOtccaAdvantage (deployedSpqrMsgToWireRed A) =
        𝒟[wireBranch true].boolDist 𝒟[wireBranch false] := by
      have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
      rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
      unfold WireAEAD.wireOtccaAdvantage WireAEAD.wireOtccaGame
      congr 2
      refine bind_congr fun b => ?_
      cases b <;> simp [wireBranch]
    have hEqBranch : ∀ b : Bool, 𝒟[mid2 b] = 𝒟[wireBranch b] := by
      intro b
      unfold mid2 wireBranch deployedSpqrMsgToWireRed
      have hR :
          (do
            let key ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
            let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
              (ae.wireEncrypt + ae.wireDecrypt)
            (simulateQ impl
              (do
                let next' ← liftProbTo ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                let (_, st) ← liftProbTo (A.stage1 next')
                A.stage2 st)).run' { key, b }) =
          (do
            let mk ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
            let next' ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
            let p ← A.stage1 next'
            wireRun b mk p.2) := by
        refine bind_congr fun mk => ?_
        simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_liftProbTo_stateT_run,
          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        simp [wireRun, StateT.run'_eq, map_eq_bind_pure_comp]
      rw [hR]
      have hComm :
          𝒟[do
              let p ← (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= A.stage1)
              let mk ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
              wireRun b mk p.2] =
          𝒟[do
              let mk ← ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys)
              let p ← (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= A.stage1)
              wireRun b mk p.2] :=
        OracleComp.evalDist_bind_bind_swap _ ($ᵗ DerivedMessageKeys) _
      simpa [bind_assoc] using hComm
    rw [hAdvEq, hEqBranch true, hEqBranch false]
  rw [deployedSpqrMsgPipelineAdvantage_eq_boolDist]
  have hT1 := boolDist_triangle
    𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr true A]
    𝒟[mid1 true]
    𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A]
  have hT2 := boolDist_triangle
    𝒟[mid1 true]
    𝒟[mid2 true]
    𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A]
  have hT3 := boolDist_triangle
    𝒟[mid2 true]
    𝒟[mid2 false]
    𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A]
  have hT4 := boolDist_triangle
    𝒟[mid2 false]
    𝒟[mid1 false]
    𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A]
  have hSym1 : 𝒟[mid1 false].boolDist
      𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A] =
      𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A].boolDist
        𝒟[mid1 false] := by simp [Measure.boolDist, ENNReal.absDiff_comm]
  have hSym2 : 𝒟[mid2 false].boolDist 𝒟[mid1 false] =
      𝒟[mid1 false].boolDist 𝒟[mid2 false] := by simp [Measure.boolDist, ENNReal.absDiff_comm]
  calc _
      ≤ 𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr true A].boolDist 𝒟[mid1 true] +
        (𝒟[mid1 true].boolDist 𝒟[mid2 true] +
          (𝒟[mid2 true].boolDist 𝒟[mid2 false] +
            (𝒟[mid2 false].boolDist 𝒟[mid1 false] +
              𝒟[mid1 false].boolDist
                𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A]))) :=
        hT1.trans (add_le_add le_rfl (hT2.trans (add_le_add le_rfl (hT3.trans (add_le_add le_rfl hT4)))))
    _ = (deployedSpqrChainNextPrg F ctr).prgAdvantage
          (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected true A) +
        (deployedSpqrChainNextPrg F ctr).prgAdvantage
          (deployedSpqrMsgToPrgRed E D F ℓ codec addrs expected false A) +
        (deployedSpqrMsgKeyPrf F).prfAdvantage
          (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected true A) +
        (deployedSpqrMsgKeyPrf F).prfAdvantage
          (deployedSpqrMsgToPrfRed E D F ℓ codec addrs expected false A) +
        ae.wireOtccaAdvantage (deployedSpqrMsgToWireRed A) := by
        rw [hSym1, hSym2, hHop1 true, hHop1 false, hHop2 true, hHop2 false, hHop3]
        ac_rfl

end DeployedSpqrMsgPipeline

/-! ## 7. Genuine Zero-DDH Single-Session HNDL Security on `HeadlineClean.SessionScenario` -/

section DeployedSpqrSessionHndl

attribute [local irreducible] spqrV1SessionUniformCoins

/-- **Genuine Zero-DDH Single-Session HNDL Security (Adversary-Explicit, on Deployed
`spqrV1SessionUniformCoins`):**
For any `sc : HeadlineClean.SessionScenario Pt ℓ`, query profile `qp : SessionQueryProfile`, and
honest-send-coin FS-guarded single-session adversary `A : SessAdvA ℓ`
(`SM.MakesAtMostQueries A qp.q`, `SMHonestSendCoins A`, and `SmFsGuarded false A` — permitting real
`corr-P` corruptions with Forward Secrecy!), bounds the actual `HeadlineClean.SessionScenario.advantage`
directly by the **zero-DDH** `sessionHndlAdvantageBound` plus `sc.spqrKemFailTerm qp`.
No DDH / `CKA.advantage` assumption is used anywhere. -/
theorem boolBias_session_hndl_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile) (A : SessAdvA ℓ)
    (hQ : CryptoGames.SM.MakesAtMostQueries A qp.q)
    (hCoins : CryptoVerification.E2E.SMHonestSendCoins A)
    (hFs : SmFsGuarded false A) :
    sc.advantage A ≤
      sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
        sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT (min sc.qep (qp.q + 4)) qp.q sc.δ_dh
        (pure ()) (fun _ => sc.idA) (fun _ => sc.idB) (fun _ => sc.s) (fun _ => A) +
      sc.spqrKemFailTerm qp := by
  have hBridge :=
    Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound.boolBias_session_le_trackHalted_add_two_mul_q_mul_delta
      sc.C sc.K sc.hGroupKem.encaps1_total sc.hSpqrKem ℓ sc.decT sc.encT sc.qep qp.q
      (pure ()) (fun _ => sc.idA) (fun _ => sc.idB) (fun _ => sc.s) (fun _ => A)
      (fun _ _ => hQ) (fun _ _ => hCoins)
  have hTrack := boolBias_gameRTrackHalted_hndl_le ℓ sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT
    sc.hGroupKem.encaps1_total sc.hGroupKem.sym_roundtrip sc.hGroupKem.plain_bound
    sc.hGroupKem.dh_commutes sc.hGroupKem.x25519_realizes sc.hGroupKem.dec_enc
    sc.hGroupKem.enc_ne_dummy sc.hGroupKem.dh_zero sc.hGroupKem.dh_ker_uniform
    sc.qep qp.q qp.hCounterFits32 sc.δ_dh sc.hGroupKem.dh_base_coll
    (pure ()) (fun _ => sc.idA) (fun _ => sc.idB) (fun _ => sc.s) (fun _ => A)
    (fun _ _ => hQ) (fun _ _ => hFs)
  have hAdv : sc.advantage A =
      𝒟[(pure () : ProbComp Unit) >>= fun _ =>
        CryptoGames.SM.gameR
          (CryptoVerification.E2E.sessionSchemeFixedSpk
            (CryptoVerification.E2E.paramsIdsWithSpqr sc.C
              (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins sc.C.F sc.K)
              sc.idA sc.idB)
            ℓ sc.s)
          3 sc.qep (CryptoVerification.E2E.configRefuseEarlyBobCorr sc.decT sc.encT) A].boolBias := by
    simp [SessionScenario.advantage]
  rw [hAdv]
  unfold SessionScenario.spqrKemFailTerm
  rw [mul_assoc]
  exact hBridge.trans (add_le_add hTrack le_rfl)

/-- **Zero-DDH HNDL Single-Session Security Statement (`SessionHndlSecure`, matching
`HeadlineClean.SessionSecure` without DDH):**
For every valid deployed SPQR V1 `SessionScenario`, 32-bit-bounded `SessionQueryProfile`,
7-primitive zero-DDH `SessHndlPrimitiveBounds` over adversary classes `cls`, and honest-send-coin
FS-guarded adversary `A` whose reductions lie in `cls`,
`sc.advantage A ≤ sessionHndlScalarBound ... + sc.spqrKemFailTerm qp`. -/
@[expose] def SessionHndlSecure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  ∀ (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (cls : SessHndlAdvClasses Pt ℓ) (E : SessHndlInSecValues),
    SessHndlPrimitiveBounds sc.C sc.encPt ℓ cls E →
    ∀ (A : SessAdvA ℓ),
      CryptoGames.SM.MakesAtMostQueries A qp.q →
      CryptoVerification.E2E.SMHonestSendCoins A →
      SmFsGuarded false A →
      SessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
        sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT (min sc.qep (qp.q + 4)) qp.q
        (pure ()) (fun _ => sc.idA) (fun _ => sc.idB) (fun _ => sc.s) (fun _ => A) cls →
      sc.advantage A ≤
        sessionHndlScalarBound sc.C sc.Dh sc.encPt sc.qep qp.q sc.δ_dh E +
        sc.spqrKemFailTerm qp

/-- **Genuine Zero-DDH Single-Session HNDL Security Theorem on Deployed SPQR V1:**
Discharges `SessionHndlSecure ℓ` directly on `HeadlineClean.SessionScenario` (`spqrV1SessionUniformCoins`),
with real `corr-P` Forward Secrecy (`SmFsGuarded false A`), honest uniform SPQR V1 send coins
(`SMHonestSendCoins A`), zero DDH / `CKA.advantage`, and linear `sc.spqrKemFailTerm qp`
(`2 * q * δ_spqr`, `DEV-SPQR6`, `DEV-KFF1`) accounting. -/
theorem sessionHndlSecure_proof {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionHndlSecure (Pt := Pt) ℓ := by
  intro sc qp cls E hE A hQ hCoins hFs hCls
  have h1 := boolBias_session_hndl_le sc qp A hQ hCoins hFs
  have h2 := sessionHndlAdvantageBound_le_scalar ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
    sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT (min sc.qep (qp.q + 4)) qp.q sc.δ_dh
    (pure ()) (fun _ => sc.idA) (fun _ => sc.idB) (fun _ => sc.s) (fun _ => A) cls E hE hCls
  have h3 := sessionHndlScalarBound_mono_qep sc.C sc.Dh sc.encPt (Nat.min_le_left sc.qep (qp.q + 4))
    qp.q sc.δ_dh E
  exact h1.trans (add_le_add (h2.trans h3) le_rfl)

end DeployedSpqrSessionHndl

end Computational.Proofs.Hndl.Spqr.AdapterSeam
