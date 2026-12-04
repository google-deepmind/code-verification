/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.Glue.GameEquivBase
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.PqxdhHndl -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import Computational.Specifications.Pqxdh.Security.HeadlineHndlClean
public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.Hndl.CompCli.Headline
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat
import Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical
import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineEquiv
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly

/-!
# Unconditional Native Word-RAM Post-Quantum HNDL PQXDH Headlines (`HeadlineClosed`)

Untrusted, proof-side only (`std3` axioms only, `0 sorry`). Closes Seam 1 and Seam 3 of
`Computational/Proofs/Hndl/Glue/Headline.lean` unconditionally at tight description budget
`D_red = 2 ^ 27 = keyIndAdviceBudget` (`16 MiB`):

1. **Standard-Model Post-Quantum HNDL Handshake Headlines (Clean Layer-3 & Legacy Abstract):**
   * `pqxdhHndlKeyIndSecureAt_27_closed : PqxdhHndlKeyIndSecureAt (2 ^ 27) S`
   * `pqxdhHndlKeyIndSecure_closed : PqxdhHndlKeyIndSecure S`
   * `pqxdhHndlKeyIndAbstractδAt_27_closed : PqxdhHndlKeyIndAbstractδAt (2 ^ 27) S`
   * `pqxdhHndlKeyIndAbstractδ_closed : PqxdhHndlKeyIndAbstractδ S`
   * `inSecKeyInd1KeyHndl_le_closed`: bounds `InSecKeyInd1KeyHndl S P w n T_A D_A b` (at
     `addrBound = 4 * 2 ^ (w - 4)`) verbatim by `pqxdhHndlKeyIndBoundδ`.
   All rest strictly on Kyber-1024 `InSecKemIndCca`, standard-model `InSecHkdfPrf` (zero RO),
   information-theoretic public-key collision bounds (`2 ^ -255` and `2 ^ -250`), and Kyber-1024
   decapsulation failure `kemDecapsFailureTerm S δ`, with **zero** Gap-DH / X25519 / XEdDSA terms
   and `0 * InSecKemShCr`.
2. **Hybrid `min` Companion Headlines (Clean Layer-3 & Legacy Abstract):**
   * `pqxdhHybridKeyIndSecureAt_27_closed : PqxdhHybridKeyIndSecureAt (2 ^ 27) S`
   * `pqxdhHybridKeyIndSecure_closed : PqxdhHybridKeyIndSecure S`
   * `pqxdhHybridKeyIndAbstractδAt_27_closed : PqxdhHybridKeyIndAbstractδAt (2 ^ 27) S`
   * `pqxdhHybridKeyIndAbstractδ_closed : PqxdhHybridKeyIndAbstractδ S`
   Proves both the unconditional standard-model HNDL bound (`roMode = true, allowRevealDh = false,
   hybridCheck = true`) and the classical DH bound (`HybridClassical.keyInd1KeyHybridRo_le_classical`
   + tight `2 ^ 27` linkers `CanonKiHonAt.hybrid_{sig,gdh}_link_tight` and
   `ClampResp.hybrid_shcr_link_tight` at per-query `hndlKeyIndAnsBudget`)
   yielding `min (classicalBound + ε_ro) hndlBound`.
3. **Word-RAM-Lifted `CompCli` Handshake & ELF-Direct Binary Headlines + Seam 1 Bridges:**
   * `compCli_hndl_key_ind_inSec_closed`: unconditional Word-RAM HNDL handshake bound for the
     `.roQuery`-enabled handshake game (`roMode = true, allowRevealDh = true, hybridCheck = false`).
   * `cliPqxdhHndlSecure_wordRAM_closed`: end-to-end Round-3 Kyber-1024 ELF-direct HNDL binary
     security theorem discharging the handshake leg into `pqxdhHndlKeyIndBoundδ` directly from
     unmodified `CliPqxdhBinaryCorrect bytes`.
   * `kemIndCca_hndlCtCollSpecAdv_le_inSec_closed` &
     `not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv_closed`: exact native-`w`-bit-`rand` Word-RAM
     lifting of `hndlCtCollSpecAdv` together with the formal impossibility showing why
     raw `256`-bit `sampleFin (2 ^ 256)` reductions require `evalDist`-equivalent native `rand`
     compilations on `w ≤ 255`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.HeadlineClosed

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh cliGameAdversaryReassoc keyIndReductionBudget modelPrims
  realUnreachedPrims v1SessionRedsHaltedRaw)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck cliRun realPEParams)
open _root_.MainSecurity (BitCodec Fits GameAdvRAMWithinAt GameAdvRAMWithinBudget
  RAMCfg RAMComputesWithinCanonWhere RAMMacros RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin
  eqOnAnsAt evalOracleRAM ramCanonQueriesWhere
  ramInstrPreCost ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStepWithin restrictAnsAt
  specAnsAt supportAnsAt)
open _root_.MainSecurity.RAMBound (ramWireMax)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyIndAdversary
  Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security (stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (InSecGapDh InSecGapSig InSecKemShCr
  PqxdhHndlKeyIndAbstractδ PqxdhHndlKeyIndAbstractδAt PqxdhHndlKeyIndSecure
  PqxdhHndlKeyIndSecureAt PqxdhHybridKeyIndAbstractδ PqxdhHybridKeyIndAbstractδAt
  PqxdhHybridKeyIndSecure PqxdhHybridKeyIndSecureAt SetupFits32 SpqrOutBounded
  pqxdhAddrBudget pqxdhDescH pqxdhHndlKeyIndAdvantageBoundActiveδ
  pqxdhHndlKeyIndBoundActive pqxdhHndlKeyIndBoundδ pqxdhHndlKeyIndSecureAt_iff_abstract
  pqxdhHndlKeyIndSecure_iff_abstract pqxdhHybridKeyIndSecureAt_iff_abstract
  pqxdhHybridKeyIndSecure_iff_abstract pqxdhKeyIndInSecBoundδ pqxdhTimeH ramWireMin)
open _root_.SignalPqxdh.Hndl (InSecHkdfPrf InSecKemIndCca InSecKeyInd1KeyHndl KemIndCca
  KemIndCcaNativeRAMWithin KeyInd1KeyHndl hndlKeyIndAnsBound hndlKeyIndAnsBudget
  hndlKeyIndIOBound)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb MultiSessHndlRedsInClasses SessHndlAdvClasses SessHndlInSecValues
  SessHndlPrimitiveBounds bhHndlKindRedWithSessionTracked guardPostCorrCli sessionHndlScalarBound)
open Computational.Proofs.Hndl.CompCli.Headline (cliPqxdhHndlSecure_of_binaryCorrect
  cliPqxdhHndlSecure_scalar_of_binaryCorrect)
open Computational.Proofs.Hndl.Glue.GameEquivBase (hndlCtCollSpecAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4 (compCliHndl_le_active
  keyInd1KeyHndl_le_active keyInd1KeyHybrid_le_active)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (hybridShcrAnsBudget
  hybridShcrAnsBudget_le_hndl hybrid_gdh_link_tight hybrid_sig_link_tight)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp (hybrid_shcr_link_tight)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca (dslKemCcaAdv_le_inSec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf (dslHkdfPrfAdv_le_inSec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat (kemIndCca_hndlCtCollSpecAdv_le_inSec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical (keyInd1KeyHybridRo_le_classical)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (le_inSecGapDh le_inSecGapSig
  le_inSecKemShCr pqxdhKeyIndAdvantageBoundActiveδ_mono spqrOutBoundedLinear_of_abstract
  unboundedSide_of_abstract)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndSimHoleHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (clampBoundedAdvKeyIndT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (clampBudget
  gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget
  keyIndBudgetClamped_clampBudget pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on
  stepCostBudgetSplitRAM_clampBudget_ki unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (KeyIndAdvLinkSpqr keyIndNIO)

/-! ## §1. Local Monotonicity & Adaptation Helpers -/

private theorem pqxdhHndlKeyIndAdvantageBoundActiveδ_mono (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞)
    {eCca₁ eCca₂ ePrf₁ ePrf₂ eShcr₁ eShcr₂ : ℝ≥0∞}
    (h1 : eCca₁ ≤ eCca₂) (h2 : ePrf₁ ≤ ePrf₂) (h3 : eShcr₁ ≤ eShcr₂) :
    pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₁ ePrf₁ eShcr₁ ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₂ ePrf₂ eShcr₂ := by
  unfold pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive
  dsimp only
  gcongr

private theorem keyIndNIO_le_hndlKeyIndIOBound (S : Setup) (b : QueryBudget) (n : ℕ) :
    keyIndNIO n ≤ hndlKeyIndIOBound S b n := by
  unfold keyIndNIO hndlKeyIndIOBound hndlKeyIndAnsBound
  omega

private theorem pqxdhTimeH_mono_nIO (S : Setup) (b : QueryBudget) (q_off T_A : ℕ)
    {nIO₁ nIO₂ : ℕ} (h : nIO₁ ≤ nIO₂) :
    pqxdhTimeH S b q_off T_A nIO₁ ≤ pqxdhTimeH S b q_off T_A nIO₂ := by
  unfold pqxdhTimeH _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.linkOverhead
  dsimp only
  gcongr

private theorem pqxdhAddrBudget_mono_nIO (S : Setup) (b : QueryBudget) (T_A : ℕ)
    {nIO₁ nIO₂ : ℕ} (h : nIO₁ ≤ nIO₂) :
    pqxdhAddrBudget S b T_A nIO₁ ≤ pqxdhAddrBudget S b T_A nIO₂ := by
  unfold pqxdhAddrBudget
  exact pqxdhTimeH_mono_nIO S b (b.q_ro + b.q_roRoot) T_A h

private theorem ramWidthOK_mono {w T₁ T₂ n₁ n₂ : ℕ} (hT : T₁ ≤ T₂) (hn : n₁ ≤ n₂)
    (hOK : RAMWidthOK w T₂ n₂) : RAMWidthOK w T₁ n₁ := by
  unfold RAMWidthOK at hOK ⊢
  have hle : (T₁ + n₁ + 1) * (w + 1) ≤ (T₂ + n₂ + 1) * (w + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans (Nat.add_le_add_right (Nat.log_mono_right hle) 1) hOK

private def widenAnsImpl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q) :
    QueryImpl (unifSpec + specAnsAt spec b₂) (OracleComp (unifSpec + specAnsAt spec b₁))
  | .inl u => (query (spec := unifSpec + specAnsAt spec b₁) (.inl u) :
      OracleComp (unifSpec + specAnsAt spec b₁) (unifSpec.Range u))
  | .inr q =>
      (fun x : { a : spec.Range q // ShortAnsAt spec b₁ q a } =>
        (⟨x.1, Nat.le_trans x.2 (Nat.add_le_add_left (hLe q) _)⟩ :
          { a : spec.Range q // ShortAnsAt spec b₂ q a })) <$>
        (query (spec := unifSpec + specAnsAt spec b₁) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec b₁)
            { a : spec.Range q // ShortAnsAt spec b₁ q a })

private theorem simulateQ_widenAnsImpl {ι α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q)
    (oa : OracleComp (unifSpec + spec) α) :
    simulateQ (widenAnsImpl hLe) (simulateQ (restrictAnsAt (spec := spec) b₂) oa) =
      simulateQ (restrictAnsAt (spec := spec) b₁) oa := by
  rw [← QueryImpl.simulateQ_compose]
  refine congrArg (fun f => simulateQ f oa) ?_
  funext q
  rcases q with u | t <;> simp [QueryImpl.compose, restrictAnsAt, widenAnsImpl]

private theorem support_simulateQ_subset_free {ι₁ ι₂ α : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (impl : QueryImpl S₁ (OracleComp S₂)) (c : OracleComp S₁ α) :
    support (simulateQ impl c) ⊆ support c := by
  induction c using OracleComp.inductionOn with
  | pure _ => exact Set.Subset.rfl
  | query_bind q mx ih =>
      intro x hx
      simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hx ⊢
      obtain ⟨r, _, hx⟩ := hx
      exact ⟨r, mem_support_query q r, ih r hx⟩

private theorem supportAnsAt_mono {ι α : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q)
    (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) b₁ oa ⊆ supportAnsAt (spec := spec) b₂ oa := by
  unfold supportAnsAt
  rw [← simulateQ_widenAnsImpl hLe oa]
  exact support_simulateQ_subset_free (widenAnsImpl hLe) _

private theorem ramRunHaltsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {maxTime Q Sp : ℕ}
    {b₁ b₂ : spec.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q Sp b₂ memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q Sp b₁ memOK post fuel c
  | 0, _, h => nomatch h
  | _ + 1, _, ⟨ht, hq, hsp, hm, hpre, hnext⟩ =>
      ⟨ht, hq, hsp, hm, hpre, fun st hst => by
        have hst₂ := supportAnsAt_mono hLe _ hst
        cases st with
        | fault => exact hnext .fault hst₂
        | next c' => exact ramRunHaltsAt_mono_ans hLe (hnext (.next c') hst₂)
        | halt out c' => exact hnext (.halt out c') hst₂⟩

private theorem ramCanonQueriesWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r} {maxTime : ℕ}
    {b₁ b₂ : spec.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w qBufOK p maxTime b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p maxTime b₁ fuel c
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hcur, hnext⟩ =>
      ⟨hcur, fun st hst => by
        have hst₂ := supportAnsAt_mono hLe _ hst
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_ans hLe (hnext (.next c') hst₂)
        | fault | halt _ _ => trivial⟩

private theorem ramComputesWithinCanonWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out] [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {f : In → OracleComp (unifSpec + spec) Out}
    {n_in : ℕ} {b₁ b₂ : spec.Domain → ℕ} {T Q Sp D : ℕ}
    (hLe : ∀ q, b₁ q ≤ b₂ q)
    (h : RAMComputesWithinCanonWhere spec w memOK qBufOK f n_in b₂ T Q Sp D) :
    RAMComputesWithinCanonWhere spec w memOK qBufOK f n_in b₁ T Q Sp D := by
  obtain ⟨r, p, dOut, hD, hRun⟩ := h
  refine ⟨r, p, dOut, hD, fun x hx => ?_⟩
  obtain ⟨⟨c₀, hLoad, hHalt⟩, hCanon, hEq⟩ := hRun x hx
  refine ⟨⟨c₀, hLoad, ramRunHaltsAt_mono_ans hLe hHalt⟩,
    fun c₀' hL' => ramCanonQueriesWhere_mono_ans hLe (hCanon c₀' hL'), ?_⟩
  unfold eqOnAnsAt at hEq ⊢
  rw [← simulateQ_widenAnsImpl hLe, ← simulateQ_widenAnsImpl hLe, hEq]

private theorem gameAdvRAMWithinBudget_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w n T Q D : ℕ} {b₁ b₂ : G.Domain → ℕ} (hLe : ∀ q, b₁ q ≤ b₂ q)
    {oa : OracleComp (unifSpec + G) Bool}
    (h : GameAdvRAMWithinBudget G w n b₂ T Q D oa) :
    GameAdvRAMWithinBudget G w n b₁ T Q D oa := by
  obtain ⟨⟨Sp, hRun⟩, hFit⟩ := h
  exact ⟨⟨Sp, ramComputesWithinCanonWhere_mono_ans hLe hRun⟩, hFit⟩

private theorem pqxdhTimeH_clampBudget_ki (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    pqxdhTimeH S (clampBudget b) (clampBudget b).q_ro T_A nIO =
      pqxdhTimeH S b b.q_ro T_A nIO := by
  simp only [pqxdhTimeH, stepCostBudgetSplitRAM_clampBudget_ki]
  rfl

private theorem pqxdhAddrBudget_clampBudget (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    pqxdhAddrBudget S (clampBudget b) T_A nIO = pqxdhAddrBudget S b T_A nIO := by
  unfold pqxdhAddrBudget pqxdhTimeH
  have hSp : stepCostBudgetSplitRAM S (clampBudget b) ((clampBudget b).q_ro + (clampBudget b).q_roRoot) =
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    unfold stepCostBudgetSplitRAM
    dsimp only [clampBudget]
    have h1 : min (min b.q_on b.q_total) b.q_total = min b.q_on b.q_total := by omega
    have h2 : min (min b.q_ro b.q_total + min b.q_roRoot b.q_total) b.q_total =
        min (b.q_ro + b.q_roRoot) b.q_total := by omega
    rw [h1, h2]
  rw [hSp]; rfl

private theorem inSecGapSig_mono_T (P : Primitives) (w D q_sig q_ddh q_prim : ℕ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    InSecGapSig P w T₁ D q_sig q_ddh q_prim ≤ InSecGapSig P w T₂ D q_sig q_ddh q_prim := by
  unfold InSecGapSig
  refine iSup_le fun A => iSup_le fun hB => iSup_le fun ⟨g, hTgt, hEq⟩ => ?_
  exact le_iSup_of_le A <| le_iSup_of_le hB <|
    le_iSup_of_le ⟨g, CompileBase.targetRAMWithin_mono hTgt hT le_rfl le_rfl, hEq⟩ le_rfl

private theorem inSecGapDh_mono_T (P : Primitives) (w D q_ddh q_sig q_prim : ℕ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    InSecGapDh P w T₁ D q_ddh q_sig q_prim ≤ InSecGapDh P w T₂ D q_ddh q_sig q_prim := by
  unfold InSecGapDh
  refine iSup_le fun A => iSup_le fun hB => iSup_le fun ⟨g, hTgt, hEq⟩ => ?_
  exact le_iSup_of_le A <| le_iSup_of_le hB <|
    le_iSup_of_le ⟨g, CompileBase.targetRAMWithin_mono hTgt hT le_rfl le_rfl, hEq⟩ le_rfl

private theorem inSecKemShCr_mono_T (P : Primitives) (w D q_prim : ℕ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    InSecKemShCr P w T₁ D q_prim ≤ InSecKemShCr P w T₂ D q_prim := by
  unfold InSecKemShCr
  refine iSup_le fun A => iSup_le fun hB => iSup_le fun ⟨chooseW, findW, hTgt2, hEq1, hEq2⟩ => ?_
  obtain ⟨r, p₁, p₂, dCh, dOut, enc, t₁, t₂, Sp, hSum, hRest⟩ := hTgt2
  exact le_iSup_of_le A <| le_iSup_of_le hB <|
    le_iSup_of_le ⟨chooseW, findW, ⟨r, p₁, p₂, dCh, dOut, enc, t₁, t₂, Sp, hSum.trans hT, hRest⟩,
      hEq1, hEq2⟩ le_rfl

private theorem spqrOutBounded_modelPrims (X : CryptoVerification.E2E.UnreachedPqxdhPrimitives)
    (W : CryptoVerification.E2E.PEParams) :
    SpqrOutBounded (modelPrims X W) := by
  refine ⟨fun k r stA salt? pqMsg h => ?_, fun k m stB salt? h => ?_⟩
  · dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims] at h
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨h1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨_, h3⟩
    subst h1 h3; simp
  · dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims] at h
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨h1, _⟩
    subst h1; simp

/-! ## §2. Unconditional Abstract Word-RAM Post-Quantum HNDL Headlines -/

/-- Uniform native Word-RAM HNDL handshake security theorem at any `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`
and `D_red = 2 ^ 27`. -/
theorem keyInd1KeyHndl_le_bound_at {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hnMin : ramWireMin ≤ n) (hnMax : n ≤ _root_.MainSecurity.RAMBound.ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    KeyInd1KeyHndl S P A.1 ≤
      pqxdhHndlKeyIndBoundδ S P b δ w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A) := by
  have hAct := keyInd1KeyHndl_le_active hP hδ A
  have hKem := dslKemCcaAdv_le_inSec hS hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA
    false true false A hA
  have hPrf := dslHkdfPrfAdv_le_inSec hS hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA
    false true false A hA
  exact hAct.trans (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono S b.q_on δ hKem hPrf bot_le)

/-- **Unconditional Abstract Word-RAM One-Key Post-Quantum HNDL Headline (`D_red = 2 ^ 27`, `16 MiB`):**
discharges `PqxdhHndlKeyIndAbstractδAt (2 ^ 27) S` verbatim with `0 sorry` and `std3` axioms. -/
theorem pqxdhHndlKeyIndAbstractδAt_27_closed (S : Setup) :
    PqxdhHndlKeyIndAbstractδAt (2 ^ 27) S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A nIO hw hnMin hnMax hOK hDA A hA
  have hLo : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by have := hw.1; omega)
  have hHi : 2 ^ (w - 4) ≤ 8 * 2 ^ (w - 4) := Nat.le_mul_of_pos_left _ (by decide)
  exact keyInd1KeyHndl_le_bound_at hS hP hSpqr hδ hw hLo hHi hnMin hnMax hOK hDA A hA

/-- **Unconditional Abstract Word-RAM One-Key Post-Quantum HNDL Headline (`PqxdhHndlKeyIndAbstractδ`):**
instantiation at `keyIndAdviceBudget = 2 ^ 27`. -/
theorem pqxdhHndlKeyIndAbstractδ_closed (S : Setup) :
    PqxdhHndlKeyIndAbstractδ S :=
  pqxdhHndlKeyIndAbstractδAt_27_closed S

/-- **Clean Layer-3 Modular One-Key Post-Quantum HNDL Headline (`D_red = 2 ^ 27`, `16 MiB`):**
discharges `HeadlineHndlClean.PqxdhHndlKeyIndSecureAt (2 ^ 27) S` unconditionally via
`HeadlineEquiv.pqxdhHndlKeyIndSecureAt_iff_abstract`. -/
theorem pqxdhHndlKeyIndSecureAt_27_closed (S : Setup) :
    PqxdhHndlKeyIndSecureAt (2 ^ 27) S :=
  (pqxdhHndlKeyIndSecureAt_iff_abstract (2 ^ 27) S).mpr (pqxdhHndlKeyIndAbstractδAt_27_closed S)

/-- **Clean Layer-3 Modular One-Key Post-Quantum HNDL Headline (`PqxdhHndlKeyIndSecure`):**
instantiation at `PqxdhAdvice.default.keyInd = 2 ^ 27`. -/
theorem pqxdhHndlKeyIndSecure_closed (S : Setup) :
    PqxdhHndlKeyIndSecure S :=
  (pqxdhHndlKeyIndSecure_iff_abstract S).mpr (pqxdhHndlKeyIndAbstractδ_closed S)

/-- **Protocol-level `InSecKeyInd1KeyHndl` Word-RAM bound (at `addrBound = 4 * 2 ^ (w - 4)`):**
bounds `InSecKeyInd1KeyHndl S P w n T_A D_A b` verbatim by `pqxdhHndlKeyIndBoundδ` at
`D_red = 2 ^ 27`. -/
theorem inSecKeyInd1KeyHndl_le_closed {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ _root_.MainSecurity.RAMBound.ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A) :
    InSecKeyInd1KeyHndl S P w n T_A D_A b ≤
      pqxdhHndlKeyIndBoundδ S P b δ w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A) := by
  unfold InSecKeyInd1KeyHndl
  have hLo : 2 ^ 60 ≤ 4 * 2 ^ (w - 4) :=
    (Nat.pow_le_pow_right (by decide) (by have := hw.1; omega)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hHi : 4 * 2 ^ (w - 4) ≤ 8 * 2 ^ (w - 4) := Nat.mul_le_mul_right _ (by decide)
  refine iSup_le fun B => iSup_le fun hB => ?_
  exact keyInd1KeyHndl_le_bound_at hS hP hSpqr hδ hw hLo hHi hnMin hnMax hOK hDA B hB

/-! ## §3. Unconditional Hybrid `min` Companion (Clean Layer-3 & Legacy Abstract) -/

/-- Unconditional classical DH half for `KeyInd1KeyHybridRo` at `(pqxdhTimeH ... (hndlKeyIndIOBound S b n),
pqxdhDescH (2 ^ 27) D_A)` under per-query `hndlKeyIndAnsBudget S b n`. -/
private theorem keyInd1KeyHybridRo_le_classical_bound {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ _root_.MainSecurity.RAMBound.ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinBudget (keyIndSpec S) w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    _root_.SignalPqxdh.Security.Abstract.KeyInd1KeyHybridRo S P A.1 ≤
      pqxdhKeyIndInSecBoundδ S P b δ w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A) := by
  let b' := clampBudget b
  let A' := clampBoundedAdvKeyIndT A
  have hNioLe : keyIndNIO n ≤ hndlKeyIndIOBound S b n := keyIndNIO_le_hndlKeyIndIOBound S b n
  have hOK_cl : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n) :=
    ramWidthOK_mono (Nat.mul_le_mul_left 16 (pqxdhAddrBudget_mono_nIO S b T_A hNioLe)) hNioLe hOK
  have hOK_cl' : RAMWidthOK w (16 * pqxdhAddrBudget S b' T_A (keyIndNIO n)) (keyIndNIO n) := by
    rwa [pqxdhAddrBudget_clampBudget]
  have hA_hyb : GameAdvRAMWithinBudget (keyIndSpec S) w n (hybridShcrAnsBudget S)
      T_A b'.q_total D_A A'.1.run :=
    gameAdvRAMWithinBudget_mono_ans (hybridShcrAnsBudget_le_hndl S b n) hA
  have hLo : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by have := hw.1; omega)
  have hHi : 2 ^ (w - 4) ≤ 8 * 2 ^ (w - 4) := Nat.le_mul_of_pos_left _ (by decide)
  have hUnb := unboundedSide_of_abstract hS hw hnMin hnMax hOK_cl
  have hUnb' := unboundedSide_clampBudget hUnb
  have hb := keyIndBudgetClamped_clampBudget b
  obtain ⟨_, hSigB, hSigR, hSigLe⟩ :=
    hybrid_sig_link_tight hUnb' hb hP hSpqr hLo hHi hOK_cl' hDA A' hA_hyb
  obtain ⟨_, hGdhB, hGdhR, hGdhLe⟩ :=
    hybrid_gdh_link_tight hUnb' hb hP hSpqr hLo hHi hOK_cl' hDA A' hA_hyb
  obtain ⟨_, hShcrB, hShcrR, hShcrLe⟩ :=
    hybrid_shcr_link_tight hUnb' hb hP hSpqr hOK_cl' hDA A' hA_hyb
  have hL := keyIndAdvLinkSpqr_of_canonKernelSimHT hUnb'.1
    ((keyIndSimHoleHypsT_closed S).kernel_sim b' w n hUnb' hb A' hA_hyb.2)
    P hP (spqrOutBoundedLinear_of_abstract hSpqr)
  dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  have hHybCl := (keyInd1KeyHybridRo_le_classical S P hP δ hδ b' A').trans
    (pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on (Nat.min_le_left b.q_on b.q_total) δ _ _ _)
  rw [← hL1, ← hL2, ← hL3] at hHybCl
  have hTimeLe : pqxdhTimeH S b' b'.q_ro T_A (keyIndNIO n) ≤
      pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n) := by
    rw [pqxdhTimeH_clampBudget_ki]
    exact pqxdhTimeH_mono_nIO S b b.q_ro T_A hNioLe
  refine hHybCl.trans ?_
  unfold pqxdhKeyIndInSecBoundδ
  rw [← gdhQueryBudget_clampBudget S b, ← gdhPrimQueryBudget_clampBudget S b]
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    ((hSigLe.trans (le_inSecGapSig hSigB hSigR)).trans (inSecGapSig_mono_T P w _ _ _ _ hTimeLe))
    ((hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR)).trans
      (inSecKemShCr_mono_T P w _ _ (Nat.mul_le_mul_left 2 hTimeLe)))
    ((hGdhLe.trans (le_inSecGapDh hGdhB hGdhR)).trans (inSecGapDh_mono_T P w _ _ _ _ hTimeLe))

/-- **Unconditional Hybrid `min` Companion Headline (`D_red = 2 ^ 27`, `16 MiB`):**
discharges `PqxdhHybridKeyIndAbstractδAt (2 ^ 27) S` verbatim with `0 sorry` and `std3` axioms. -/
theorem pqxdhHybridKeyIndAbstractδAt_27_closed (S : Setup) :
    PqxdhHybridKeyIndAbstractδAt (2 ^ 27) S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A nIO hw hnMin hnMax hOK hDA A hA
  have hLo : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by have := hw.1; omega)
  have hHi : 2 ^ (w - 4) ≤ 8 * 2 ^ (w - 4) := Nat.le_mul_of_pos_left _ (by decide)
  have hHndl : _root_.SignalPqxdh.Security.Abstract.KeyInd1KeyHybrid S P A.1 ≤
      pqxdhHndlKeyIndBoundδ S P b δ w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A) := by
    have hAct := keyInd1KeyHybrid_le_active hP hδ A
    have hKem := dslKemCcaAdv_le_inSec hS hP hSpqr hw hLo hHi hnMin hnMax hOK hDA
      true false true A hA
    have hPrf := dslHkdfPrfAdv_le_inSec hS hP hSpqr hw hLo hHi hnMin hnMax hOK hDA
      true false true A hA
    exact hAct.trans (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono S b.q_on δ hKem hPrf bot_le)
  refine ⟨hHndl, fun ε_ro hRoSound => le_min ?_ hHndl⟩
  have hCl := keyInd1KeyHybridRo_le_classical_bound hS hP hSpqr hδ hw hnMin hnMax hOK hDA A hA
  exact (hRoSound A hA).trans (add_le_add hCl le_rfl)

/-- **Unconditional Hybrid `min` Companion Headline (`PqxdhHybridKeyIndAbstractδ`):**
instantiation at `keyIndAdviceBudget = 2 ^ 27`. -/
theorem pqxdhHybridKeyIndAbstractδ_closed (S : Setup) :
    PqxdhHybridKeyIndAbstractδ S :=
  pqxdhHybridKeyIndAbstractδAt_27_closed S

/-- **Clean Layer-3 Modular Hybrid `min` Companion Headline (`D_red = 2 ^ 27`, `16 MiB`):**
discharges `HeadlineHndlClean.PqxdhHybridKeyIndSecureAt (2 ^ 27) S` unconditionally via
`HeadlineEquiv.pqxdhHybridKeyIndSecureAt_iff_abstract`. -/
theorem pqxdhHybridKeyIndSecureAt_27_closed (S : Setup) :
    PqxdhHybridKeyIndSecureAt (2 ^ 27) S :=
  (pqxdhHybridKeyIndSecureAt_iff_abstract (2 ^ 27) S).mpr (pqxdhHybridKeyIndAbstractδAt_27_closed S)

/-- **Clean Layer-3 Modular Hybrid `min` Companion Headline (`PqxdhHybridKeyIndSecure`):**
instantiation at `PqxdhAdvice.default.keyInd = 2 ^ 27`. -/
theorem pqxdhHybridKeyIndSecure_closed (S : Setup) :
    PqxdhHybridKeyIndSecure S :=
  (pqxdhHybridKeyIndSecure_iff_abstract S).mpr (pqxdhHybridKeyIndAbstractδ_closed S)

/-! ## §4. Word-RAM-Lifted `CompCli` Handshake & ELF-Direct Binary Headlines + Seam 1 Bridges -/

/-- **Unconditional Word-RAM-lifted `CompCli` HNDL Handshake Theorem:**
discharges the `.roQuery`-enabled HNDL handshake game (`CompCli.Defs.KeyInd1KeyHndlAdvantage`)
directly to the activity-bounded standard-model Word-RAM bound `pqxdhHndlKeyIndBoundδ` at
`D_red = 2 ^ 27` (Mode 3: `roMode = true, allowRevealDh = true, hybridCheck = false`), uniformly
for any `2 ^ 60 ≤ addrBound ≤ 8 * 2 ^ (w - 4)`. -/
theorem compCli_hndl_key_ind_inSec_closed {S : Setup} {P : Primitives}
    (hS : SetupFits32 S) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    {b : QueryBudget} {addrBound w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hAddrLo : 2 ^ 60 ≤ addrBound) (hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
    (hnMin : ramWireMin ≤ n) (hnMax : n ≤ _root_.MainSecurity.RAMBound.ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n))
      (hndlKeyIndIOBound S b n))
    (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b n)
      T_A b.q_total D_A A.1.run) :
    Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P A.1 ≤
      pqxdhHndlKeyIndBoundδ S P b δ w
        (pqxdhTimeH S b b.q_ro T_A (hndlKeyIndIOBound S b n))
        (pqxdhDescH (2 ^ 27) D_A) := by
  have hAct := compCliHndl_le_active hP hδ A
  have hKem := dslKemCcaAdv_le_inSec hS hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA
    true true false A hA
  have hPrf := dslHkdfPrfAdv_le_inSec hS hP hSpqr hw hAddrLo hAddrHi hnMin hnMax hOK hDA
    true true false A hA
  exact hAct.trans (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono S b.q_on δ hKem hPrf bot_le)

/-- **End-to-end Round-3 Kyber-1024 ELF-direct HNDL binary security with Word-RAM-lifted handshake:**
for any AArch64 ELF binary satisfying the unmodified `CliPqxdhBinaryCorrect bytes`, discharges
the handshake leg of `cliPqxdhHndlSecure_scalar_of_binaryCorrect` unconditionally into the
Word-RAM `pqxdhHndlKeyIndBoundδ` at `D_red = 2 ^ 27` whenever the derived handshake adversary
`advK` lies in `GameAdvRAMWithinAt`. -/
theorem cliPqxdhHndlSecure_wordRAM_closed
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (_hS : SetupFits32 S) (ℓ : ℕ)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← _root_.SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : _root_.SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (cls : SessHndlAdvClasses X25519Pt ℓ)
        (E : SessHndlInSecValues)
        (_hE : SessHndlPrimitiveBounds realPEParams.C x25519EncPt ℓ cls E)
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := X25519Pt) ℓ)
          S (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
          realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
          b qStart qs
          ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
            (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ())
          cls)
        (addrBound w n T_K D_K : ℕ)
        (_hw : RAMWordWindow w) (_hAddrLo : 2 ^ 60 ≤ addrBound)
        (_hAddrHi : addrBound ≤ 8 * 2 ^ (w - 4))
        (_hnMin : ramWireMin ≤ n) (_hnMax : n ≤ _root_.MainSecurity.RAMBound.ramWireMax)
        (_hOK : RAMWidthOK w
          (16 * pqxdhAddrBudget S (keyIndReductionBudget S qStart b) T_K
            (hndlKeyIndIOBound S (keyIndReductionBudget S qStart b) n))
          (hndlKeyIndIOBound S (keyIndReductionBudget S qStart b) n))
        (_hDK : Fits w D_K),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let T := kemFailCoreTracker
          (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)
          (Msg := CryptoGames.CBC.Plain ℓ) (C := CryptoVerification.E2E.Bytes)
          realPEParams.C.F realPEParams.Q.K
        let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()
        let advK : KeyIndAdversary S :=
          ⟨(bhHndlKindRedWithSessionTracked T P realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩
        let b' := keyIndReductionBudget S qStart b
        GameAdvRAMWithinAt (keyIndSpec S) addrBound w n (hndlKeyIndAnsBudget S b' n)
          T_K b'.q_total D_K advK.run →
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * pqxdhHndlKeyIndBoundδ S P b' (ε + 1 / 2 ^ 112) w
            (pqxdhTimeH S b' b'.q_ro T_K (hndlKeyIndIOBound S b' n))
            (pqxdhDescH (2 ^ 27) D_K) +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBound realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta E) +
            _root_.SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  obtain ⟨elf, hParse, hElf, hScalar⟩ := cliPqxdhHndlSecure_scalar_of_binaryCorrect bytes hL4
  obtain ⟨elf', hParse', -, hExplicit⟩ := cliPqxdhHndlSecure_of_binaryCorrect bytes hL4
  have hElfEq : elf' = elf := by rw [hParse] at hParse'; exact (Except.ok.inj hParse').symm
  subst elf'
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S hS ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 cls E hE A hA hCls
    addrBound w n T_K D_K hw hAddrLo hAddrHi hnMin hnMax hOK hDK X P T B_A advK b' hAdvRAM
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  have hSpqr := spqrOutBounded_modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams
  have hQ := (hExplicit S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32 A hA).1
  have hCli := hScalar S ℓ hKemColl ε hGap qep hℓ b qStart qs hq32
    (Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P)
    (fun _ _ => le_rfl) cls E hE A hA hCls
  have hKi := compCli_hndl_key_ind_inSec_closed hS hP hSpqr (hKemDelta ε hGap)
    hw hAddrLo hAddrHi hnMin hnMax hOK hDK ⟨advK, hQ⟩ hAdvRAM
  refine hCli.trans ?_
  gcongr

/-- **Seam 1 `ctColl` native Word-RAM lifting:** `hndlCtCollSpecAdv` is bounded by
`InSecKemIndCca P w T D q_dec q_prim` via an exact `evalDist`-equivalent native `w`-bit `rand`
Word-RAM adversary (`CtCollNat.ctCollNatAdv`). -/
theorem kemIndCca_hndlCtCollSpecAdv_le_inSec_closed (P : Primitives)
    {w T D q_dec q_prim : ℕ} (hw : RAMWordWindow w)
    (hT : 2 ^ 26 ≤ T) (hD : 2 ^ 24 ≤ D) (hQ : 1 ≤ q_prim) :
    KemIndCca P hndlCtCollSpecAdv ≤ InSecKemIndCca P w T D q_dec q_prim :=
  kemIndCca_hndlCtCollSpecAdv_le_inSec P hw hT hD hQ

/-- **Seam 1 native `w`-bit `rand` impossibility witness:** the raw `sampleFin (2 ^ 256)`
reduction `hndlCtCollSpecAdv` cannot satisfy `KemIndCcaNativeRAMWithin w T D` syntactically on
any `w ≤ 255` (documenting why `evalDist`-equivalent native `w`-bit `rand` adversaries are
mathematically necessary for `RAMWordWindow w`). -/
theorem not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv_closed {w T D : ℕ} (hw : w ≤ 255) :
    ¬ KemIndCcaNativeRAMWithin w T D hndlCtCollSpecAdv :=
  not_kemIndCcaNativeRAMWithin_hndlCtCollSpecAdv hw

end Computational.Proofs.Hndl.WordRAM.Pqxdh.HeadlineClosed
