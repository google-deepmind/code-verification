/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Conditional assembly of the PQXDH word-RAM headlines (L7-PQ)

Untrusted, proofs only. `pqxdhKeyIndRAMδ_of_hyps` / `pqxdhAuth1KeyRAMδ_of_hyps` /
`pqxdhRAMδ_of_hyps` / `pqxdhCorrectAndSecureRAMδ_of_hyps` derive the form-1 statements
`PqxdhKeyIndRAMδ` / `PqxdhAuth1KeyRAMδ` / `PqxdhRAMδ` / `PqxdhCorrectAndSecureRAMδ`
(`Specifications/Pqxdh/Security/HeadlineRAM.lean`) from

* a DSL reduction family `RD` with its advantage bound (`PqxdhKeyIndReductionBoundδ S RD` /
  `PqxdhAuth1KeyReductionBoundδ S RD`), and
* a record `KeyIndRAMHyps S RD` / `Auth1KeyRAMHyps S RD` of **named** word-RAM obligations:
  - `reds b w n`: the transducers, chosen from `(b, w, n)` only;
  - `*Res`: the resource facts `Res1` / `Res2` of each transducer, i.e. the inputs of
    `HeadlineSmallObligations.ramRedOK_of` / `ramRed2OK_of'` other than the lawful native
    challenger codecs (discharged here: `lawful_primSigDdh_*`, `lawful_prim_*`,
    `lawful_primPrfMsgKeys_*`, `lawful_primPrfHmac_*`), with `desc : R.descBits < 2 ^ 64` as the
    named description-size field (`Res1.desc` / `Res2.desc`);
  - `link`: for every `b`-bounded adversary whose game queries fit in `n` bits and every
    well-formed `P`, the advantage of each capped RAM adversary `R ∘ A` equals the advantage of
    the DSL adversary `RD.X b A` (`KeyIndAdvLink` / `AuthAdvLink`).

**Description-size parameter note (`2 ≤ τ`, and `7 ≤ τ` with `atomicSampCodeR`):** neither `τ` nor
`C` is instantiated in this file (`Res1.desc` / `Res2.desc` state `R.descBits < 2 ^ 64` directly,
so no vacuity is possible here). Any discharger closing `Res1.desc` / `Res2.desc` via
`HeadlineSmallObligations.withKindFuels_compileCodecB_descBits_le_op` /
`CodeSizeDepth.compileCodec_descBits_le_ramDesc_add_op` (or the two-stage
`withKindFuels2_compileRed2B_PW_descBits_le_op` / `CodeSizeFuel.compileCodec2_descBits_add_le_ramDesc_add_op`)
must carry an explicit `2 ≤ τ` (unsatisfiable at `τ = 1`, where `13 * (1 + 1) ^ 2 = 52`):
* `τ = 2` gives `13 * (2 + 1) ^ 2 = 117`, covering `C ∈ [98, 117]` for L1's macro-free op table
  `pqEMF_extL` (`98 ≤ C`);
* `τ = 7` gives `13 * (7 + 1) ^ 2 = 832`, covering `C ∈ [725, 832]` when `ExtLC C` also includes
  L1's inline sampler `atomicSampCodeR` (`725 ≤ C`).
See `WordRAM/Form1/Pqxdh/Desc.lean` for concrete `< 2 ^ 64` dischargers at both regimes.

Discharged here, for every transducer and adversary:
* handshake correctness `WellFormedPrimitivesδ P → PqxdhCorrect P` (`wellFormedδ_pqxdhCorrect`);
* every `.Bounded` conjunct (`HeadlineCapsBounded`: the caps are built into `capQ₀`);
* `RAMRedOK` / `RAMRed2OK` from `Res1` / `Res2` (`Res1.ok_*`, `Res2.ok`);
* the advantage bound, by rewriting the DSL bound along `link`.

`KeyIndAdvLink.of_runEqD` / `AuthAdvLink.of_runEqD` build the `link` field from L3's per-assumption
transfer lemmas (`AdvTransfer.*_eq_of_runEqD(2)`), i.e. from `RunEqD` / `RunEqD2` agreement of the
RAM and DSL assumption adversaries under the real challengers. Those agreements are what L5's
`QueryCapTransfer(2/S/Prim).compileRed(2)B_capQ_game_eq*` deliver for the compiled transducers once
the wire bridge (native game codec vs. DSL word codec) is available.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly

open scoped ENNReal
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec OracleRAMTransducer
  RAMHandleChainHaltsWithin RAMKindBudget RAMKindBudget2 RAMMacros RAMStage1ChainHaltsWithin
  RAMTwoStageTotalTime RAMWidthOK RAMWordWindow TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec ramBudget ramBudget2 ramWireMax)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthAdversary BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr
  KemShCrAdv KeyIndAdversary PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys PrfMsgKeysAdv
  PrimBaseSpec Primitives QueryBudget Setup SetupFits32 prfHmacSpec prfMsgKeysSpec primBaseImpl
  primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily KeyIndReductionFamily
  PqxdhAuth1KeyReductionBoundδ PqxdhKeyIndReductionBoundδ authGdhQueryBudget authKindCounts
  gdhPrimQueryBudget gdhQueryBudget keyIndKindCounts primQueryBudget wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.RAM (PqxdhAuth1KeyRAMδ PqxdhCorrectAndSecureRAMδ PqxdhKeyIndRAMδ
  PqxdhRAMδ RAMRed2OK RAMRedOK authGame authWireMin ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf
  gdhWire intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin
  shcrAdvOf shcrWire sigAdvOf sigWire)
open Computational.Proofs.WordRAM.Form1.HeadlineCapsBounded (ckAdvOf_bounded cpaAdvOf_bounded
  gdhAdvOf_bounded intAdvOf_bounded mkAdvOf_bounded shcrAdvOf_bounded sigAdvOf_bounded)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations (ramRed2OK_of' ramRedOK_of)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain
  lawful_primPrfHmac_sigma lawful_primPrfMsgKeys_domain lawful_primPrfMsgKeys_sigma
  lawful_primSigDdh_domain lawful_primSigDdh_sigma lawful_prim_domain lawful_prim_sigma)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2
  aeadIndCpa_eq_of_runEqD2 cpaSplit gapDhWithSign_eq_of_runEqD gapSigEufCma_eq_of_runEqD gdhReal
  intReal kemShCr_eq_of_runEqD2 mkReal prfChainKey_eq_of_runEqD prfHmac_eq_of_runEqD
  prfMsgKeys_eq_of_runEqD shcrYOK sigReal)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl)

/-! ## 1. Side conditions and resource obligations -/

/-- The parameter side conditions of `PqxdhKeyIndRAMδ` at `(b, w, n)` (`ramWireMin ≤ n`). -/
@[expose] def Side (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ ramWireMin ≤ n ∧ n ≤ ramWireMax ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTime S b n) n

/-- The parameter side conditions of `PqxdhAuth1KeyRAMδ` at `(b, w, n)` (`authWireMin ≤ n`, so
`Auth`'s `PreKeyMsg` responses fit in `n` bits). -/
@[expose] def AuthSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧ authWireMin ≤ n ∧ n ≤ ramWireMax ∧ SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTime S b n) n

section Res

variable {ι ιW ιT : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}

/-- **Named resource obligations of a one-stage transducer**: the inputs of `ramRedOK_of` other
than the lawful challenger codecs.

Note on `desc`: `R.descBits < 2 ^ 64` leaves `τ` and `C` uninstantiated here. Any discharger using
`withKindFuels_compileCodecB_descBits_le_op` / `compileCodec_descBits_le_ramDesc_add_op` must carry
an explicit `2 ≤ τ` (`C ∈ [98, 117]` at `τ = 2` for `pqEMF_extL`; `C ∈ [725, 832]` at `τ = 7` when
`ExtLC` includes `atomicSampCodeR`), since `C ≤ 13 * (τ + 1) ^ 2` is `52` at `τ = 1`. See
`Pqxdh/Desc.lean`. -/
structure Res1 {In Out : Type} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n q_off : ℕ) (counts : Fin 2 → ℕ)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) : Prop where
  /-- Program description fits under `2 ^ 64` bits (dischargers carry `2 ≤ τ`, e.g. `τ = 2` with
  `C ∈ [98, 117]` or `τ = 7` with `C ∈ [725, 832]`). -/
  desc : R.descBits < 2 ^ 64
  step : R.tStep ≤ pqxdhRAMTime S b n
  time : R.tInit + b.q_total * R.tStep + R.tFin ≤ pqxdhRAMTime S b n
  chain : RAMHandleChainHaltsWithin wire R w RAMMacros.none b.q_total n
    (ramBudget w n (pqxdhRAMTime S b n)).space
  kind : RAMKindBudget R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)

/-- **Named resource obligations of a two-stage transducer**: the inputs of `ramRed2OK_of'`.

Note on `desc`: `R.descBits < 2 ^ 64` leaves `τ` and `C` uninstantiated here. Any discharger using
`withKindFuels2_compileRed2B_PW_descBits_le_op` / `compileCodec2_descBits_add_le_ramDesc_add_op`
must carry an explicit `2 ≤ τ` (`C ∈ [98, 117]` at `τ = 2` for `pqEMF_extL`; `C ∈ [725, 832]` at
`τ = 7` when `ExtLC` includes `atomicSampCodeR`). See `Pqxdh/Desc.lean`. -/
structure Res2 {In₁ Ch In₂ Out : Type}
    (S : Setup) (b : QueryBudget) (w n q_off : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) : Prop where
  /-- Program description fits under `2 ^ 64` bits (dischargers carry `2 ≤ τ`, e.g. `τ = 2` with
  `C ∈ [98, 117]` or `τ = 7` with `C ∈ [725, 832]`). -/
  desc : R.descBits < 2 ^ 64
  total : RAMTwoStageTotalTime R b.q_total (pqxdhRAMTime S b n)
  pre : R.tPre ≤ pqxdhRAMTime S b n
  post : R.tPost ≤ pqxdhRAMTime S b n
  chain : RAMStage1ChainHaltsWithin wire R w RAMMacros.none b.q_total b.q_total n
    (ramBudget2 w n (pqxdhRAMTime S b n) (pqxdhRAMTime S b n)).space
  kind : RAMKindBudget2 R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)

theorem Res2.ok {In₁ Ch In₂ Out : Type} {S : Setup} {b : QueryBudget} {w n q_off : ℕ}
    {counts : Fin 2 → ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} (h : Res2 S b w n q_off counts wire R) :
    RAMRed2OK S b w n q_off counts wire R :=
  ramRed2OK_of' S b w n q_off counts wire R h.desc h.total h.pre h.post h.chain h.kind

end Res

section ResWires

variable {ι : Type} {G : OracleSpec ι} (g : GameWireCodec G) {S : Setup} {b : QueryBudget}
  {w n q_off : ℕ} {counts : Fin 2 → ℕ}

theorem Res1.ok_sig {R : OracleRAMTransducer} (h : Res1 S b w n q_off counts (sigWire g) R) :
    RAMRedOK S b w n q_off counts (sigWire g) R :=
  ramRedOK_of S b w n q_off counts _ R lawful_primSigDdh_domain lawful_primSigDdh_sigma
    h.desc h.step h.time h.chain h.kind

theorem Res1.ok_gdh {R : OracleRAMTransducer} (h : Res1 S b w n q_off counts (gdhWire g) R) :
    RAMRedOK S b w n q_off counts (gdhWire g) R :=
  ramRedOK_of S b w n q_off counts _ R lawful_primSigDdh_domain lawful_primSigDdh_sigma
    h.desc h.step h.time h.chain h.kind

theorem Res1.ok_ck {R : OracleRAMTransducer} (h : Res1 S b w n q_off counts (ckWire g) R) :
    RAMRedOK S b w n q_off counts (ckWire g) R :=
  ramRedOK_of S b w n q_off counts _ R lawful_prim_domain lawful_prim_sigma
    h.desc h.step h.time h.chain h.kind

theorem Res1.ok_mk {R : OracleRAMTransducer} (h : Res1 S b w n q_off counts (mkWire g) R) :
    RAMRedOK S b w n q_off counts (mkWire g) R :=
  ramRedOK_of S b w n q_off counts _ R lawful_primPrfMsgKeys_domain lawful_primPrfMsgKeys_sigma
    h.desc h.step h.time h.chain h.kind

theorem Res1.ok_int {R : OracleRAMTransducer} (h : Res1 S b w n q_off counts (intWire g) R) :
    RAMRedOK S b w n q_off counts (intWire g) R :=
  ramRedOK_of S b w n q_off counts _ R lawful_primPrfHmac_domain lawful_primPrfHmac_sigma
    h.desc h.step h.time h.chain h.kind

end ResWires

/-! ## 2. `KeyInd` -/

/-- The three `KeyInd` transducers. -/
structure KeyIndReds where
  sig : OracleRAMTransducer
  gdh : OracleRAMTransducer
  shcr : TwoStageRAMTransducer

namespace KeyIndReds

variable (S : Setup) (b : QueryBudget) (w : ℕ) (R : KeyIndReds)
  (A : BoundedAdv (KeyIndAdversary S) b)

/-- The capped `GapSigEufCma` adversary `R.sig ∘ A` of `PqxdhKeyIndRAMδ`. -/
@[expose] def sigAdv : GapSigEufCmaAdv :=
  sigAdvOf w R.sig (keyIndGame S) A.1.run b.q_total
    (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)

/-- The capped `KemShCr` adversary `R.shcr ∘ A` of `PqxdhKeyIndRAMδ`. -/
@[expose] def shcrAdv : KemShCrAdv :=
  shcrAdvOf w R.shcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)

/-- The capped `GapDhWithSign` adversary `R.gdh ∘ A` of `PqxdhKeyIndRAMδ`. -/
@[expose] def gdhAdv : GapDhWithSignAdv :=
  gdhAdvOf w R.gdh (keyIndGame S) A.1.run b.q_total
    (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)

end KeyIndReds

/-- **Advantage link** for `KeyInd`: each capped RAM adversary has the advantage of the
corresponding DSL adversary, for every well-formed `P`. -/
@[expose] def KeyIndAdvLink (S : Setup) (RD : KeyIndReductionFamily S) (b : QueryBudget) (w : ℕ)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b) : Prop :=
  ∀ P : Primitives, CryptoWellFormedPrimitivesδ P →
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A)

/-- **Named hypotheses of the `KeyInd` word-RAM headline**, relative to a DSL family `RD`. -/
structure KeyIndRAMHyps (S : Setup) (RD : KeyIndReductionFamily S) where
  /-- The transducers, uniform in `P` and `A`. -/
  reds : QueryBudget → ℕ → ℕ → KeyIndReds
  sigRes : ∀ b w n, Side S b w n →
    Res1 S b w n b.q_ro (keyIndKindCounts b) (sigWire (keyIndGame S)) (reds b w n).sig
  gdhRes : ∀ b w n, Side S b w n →
    Res1 S b w n b.q_ro (keyIndKindCounts b) (gdhWire (keyIndGame S)) (reds b w n).gdh
  shcrRes : ∀ b w n, Side S b w n →
    Res2 S b w n b.q_ro (keyIndKindCounts b) (shcrWire (keyIndGame S)) (reds b w n).shcr
  /-- Per-adversary advantage agreement with `RD`. -/
  link : ∀ b w n, Side S b w n → ∀ A : BoundedAdv (KeyIndAdversary S) b,
    AllGameQueriesFit n A.1.run → KeyIndAdvLink S RD b w (reds b w n) A

/-- **Conditional `KeyInd` word-RAM headline.** -/
theorem pqxdhKeyIndRAMδ_of_hyps {S : Setup} {RD : KeyIndReductionFamily S}
    (H : KeyIndRAMHyps S RD) (hB : PqxdhKeyIndReductionBoundδ S RD) : PqxdhKeyIndRAMδ S := by
  intro b w n hw hn₁ hn₂ hS hW
  have hs : Side S b w n := ⟨hw, hn₁, hn₂, hS, hW⟩
  refine ⟨(H.reds b w n).sig, (H.reds b w n).gdh, (H.reds b w n).shcr,
    (H.sigRes b w n hs).ok_sig _, (H.gdhRes b w n hs).ok_gdh _, (H.shcrRes b w n hs).ok,
    fun A hA => ?_⟩
  refine ⟨sigAdvOf_bounded _ _ _ _ _ _ _ _, shcrAdvOf_bounded _ _ _ _ _ _,
    gdhAdvOf_bounded _ _ _ _ _ _ _ _, fun P hP δ hδ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H.link b w n hs A hA P hP
  refine (hB P hP δ hδ b A).trans_eq ?_
  rw [← h1, ← h2, ← h3]
  rfl

/-- Builds `KeyIndAdvLink` from `RunEqD` / `RunEqD2` agreement on real challenger base points
(`∃ sk, pk = P.x25519Base sk` and `(∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)`). -/
theorem KeyIndAdvLink.of_runEqD_base {S : Setup} {RD : KeyIndReductionFamily S} {b : QueryBudget}
    {w : ℕ} {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (Gs Gg : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec))
    (G2 : Primitives → ImplClass PrimBaseSpec)
    (hsig : ∀ P : Primitives, CryptoWellFormedPrimitivesδ P →
      (∀ pk, (∃ sk, pk = P.x25519Base sk) → RunEqD (Gs P) ((R.sigAdv S b w A).run pk) ((RD.sig b A).run pk)) ∧
        ∀ sk, Gs P (List Bytes) (sigReal P P.isValidDhTriple sk) [])
    (hshcr : ∀ P : Primitives, CryptoWellFormedPrimitivesδ P →
      (∀ pk sk, (pk.length ≤ 1568 ∧ sk.length ≤ 3168) →
        RunEqD2 (fun impl => impl = primBaseImpl P) (G2 P) (shcrYOK P)
          ((R.shcrAdv S b w A).choosePk pk sk)
          (fun st y => (R.shcrAdv S b w A).findCollision st y.1 y.2)
          ((RD.shcr b A).choosePk pk sk) (fun st y => (RD.shcr b A).findCollision st y.1 y.2)) ∧
        G2 P Unit (liftImpl (primBaseImpl P)) ())
    (hgdh : ∀ P : Primitives, CryptoWellFormedPrimitivesδ P →
      (∀ U V, ((∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) →
        RunEqD (Gg P) ((R.gdhAdv S b w A).run U V) ((RD.gdh b A).run U V)) ∧
        ∀ u, Gg P Unit (liftImpl (gdhReal P P.isValidDhTriple u)) ()) :
    KeyIndAdvLink S RD b w R A := fun P hP =>
  ⟨AdvTransfer.gapSigEufCma_eq_of_runEqD_base P hP _ _ _ (hsig P hP).1 (hsig P hP).2,
    kemShCr_eq_of_runEqD2 P hP _ _ (hshcr P hP).1 (hshcr P hP).2,
    AdvTransfer.gapDhWithSign_eq_of_runEqD_base P _ _ _ _ (hgdh P hP).1 (hgdh P hP).2⟩

/-! ## 3. `Auth` -/

/-- The seven `Auth` transducers. -/
structure AuthReds where
  sig : OracleRAMTransducer
  gdh : OracleRAMTransducer
  ck : OracleRAMTransducer
  msgk : OracleRAMTransducer
  int : OracleRAMTransducer
  shcr : TwoStageRAMTransducer
  cpa : TwoStageRAMTransducer

namespace AuthReds

variable (S : Setup) (b : QueryBudget) (w : ℕ) (R : AuthReds)
  (A : BoundedAdv (AuthAdversary S) b)

/-- The capped `GapSigEufCma` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def sigAdv : GapSigEufCmaAdv :=
  sigAdvOf w R.sig (authGame S) A.1.run b.q_total
    (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)

/-- The capped `KemShCr` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def shcrAdv : KemShCrAdv :=
  shcrAdvOf w R.shcr (authGame S) A.1.run b.q_total (primQueryBudget S b)

/-- The capped `GapDhWithSign` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def gdhAdv : GapDhWithSignAdv :=
  gdhAdvOf w R.gdh (authGame S) A.1.run b.q_total
    (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)

/-- The capped `PrfChainKey` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def ckAdv : PrfCkAdv :=
  ckAdvOf w R.ck (authGame S) A.1.run b.q_total (primQueryBudget S b)

/-- The capped `PrfMsgKeys` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def mkAdv : PrfMsgKeysAdv :=
  mkAdvOf w R.msgk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)

/-- The capped `AeadIndCpa` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def cpaAdv : AeadIndCpaAdv :=
  cpaAdvOf w R.cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)

/-- The capped `PrfHmac` adversary of `PqxdhAuth1KeyRAMδ`. -/
@[expose] def intAdv : PrfHmacAdv :=
  intAdvOf w R.int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)

end AuthReds

/-- The ten Audit-M5 `Auth` transducers (split send/recv arms for `gdh`, `ck`, and `mk`). -/
structure AuthM5Reds where
  sig     : OracleRAMTransducer
  gdhSend : OracleRAMTransducer
  gdhRecv : OracleRAMTransducer
  ckSend  : OracleRAMTransducer
  ckRecv  : OracleRAMTransducer
  mkSend  : OracleRAMTransducer
  mkRecv  : OracleRAMTransducer
  int     : OracleRAMTransducer
  shcr    : TwoStageRAMTransducer
  cpa     : TwoStageRAMTransducer

namespace AuthM5Reds

variable (S : Setup) (b : QueryBudget) (w : ℕ) (R : AuthM5Reds)
  (A : BoundedAdv (AuthAdversary S) b)

@[expose] def sigAdv : GapSigEufCmaAdv :=
  sigAdvOf w R.sig (authGame S) A.1.run b.q_total
    (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)

@[expose] def shcrAdv : KemShCrAdv :=
  shcrAdvOf w R.shcr (authGame S) A.1.run b.q_total (primQueryBudget S b)

@[expose] def gdhSendAdv : GapDhWithSignAdv :=
  gdhAdvOf w R.gdhSend (authGame S) A.1.run b.q_total
    (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)

@[expose] def gdhRecvAdv : GapDhWithSignAdv :=
  gdhAdvOf w R.gdhRecv (authGame S) A.1.run b.q_total
    (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)

@[expose] def ckSendAdv : PrfCkAdv :=
  ckAdvOf w R.ckSend (authGame S) A.1.run b.q_total (primQueryBudget S b)

@[expose] def ckRecvAdv : PrfCkAdv :=
  ckAdvOf w R.ckRecv (authGame S) A.1.run b.q_total (primQueryBudget S b)

@[expose] def mkSendAdv : PrfMsgKeysAdv :=
  mkAdvOf w R.mkSend (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)

@[expose] def mkRecvAdv : PrfMsgKeysAdv :=
  mkAdvOf w R.mkRecv (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)

@[expose] def cpaAdv : AeadIndCpaAdv :=
  cpaAdvOf w R.cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)

@[expose] def intAdv : PrfHmacAdv :=
  intAdvOf w R.int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)

end AuthM5Reds

/-- **Advantage link** for `Auth` (10 Audit-M5 arms). -/
@[expose] def AuthAdvLink (S : Setup) (RD : Auth1KeyReductionFamily S) (b : QueryBudget) (w : ℕ)
    (R : AuthM5Reds) (A : BoundedAdv (AuthAdversary S) b) : Prop :=
  ∀ P : Primitives, CryptoWellFormedPrimitivesδ P →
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

/-- **Named hypotheses of the `Auth` word-RAM headline**, relative to a DSL family `RD`. -/
structure Auth1KeyRAMHyps (S : Setup) (RD : Auth1KeyReductionFamily S) where
  /-- The transducers, uniform in `P` and `A`. -/
  reds : QueryBudget → ℕ → ℕ → AuthM5Reds
  sigRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (sigWire (authGame S)) (reds b w n).sig
  gdhSendRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (gdhWire (authGame S)) (reds b w n).gdhSend
  gdhRecvRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (gdhWire (authGame S)) (reds b w n).gdhRecv
  shcrRes : ∀ b w n, AuthSide S b w n →
    Res2 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (shcrWire (authGame S))
      (reds b w n).shcr
  ckSendRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (ckWire (authGame S)) (reds b w n).ckSend
  ckRecvRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (ckWire (authGame S)) (reds b w n).ckRecv
  mkSendRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (mkWire (authGame S)) (reds b w n).mkSend
  mkRecvRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (mkWire (authGame S)) (reds b w n).mkRecv
  cpaRes : ∀ b w n, AuthSide S b w n →
    Res2 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (cpaWire (authGame S)) (reds b w n).cpa
  intRes : ∀ b w n, AuthSide S b w n →
    Res1 S b w n (b.q_ro + b.q_roRoot) (authKindCounts b) (intWire (authGame S)) (reds b w n).int
  /-- Per-adversary advantage agreement with `RD`. -/
  link : ∀ b w n, AuthSide S b w n → ∀ A : BoundedAdv (AuthAdversary S) b,
    AllGameQueriesFit n A.1.run → AuthAdvLink S RD b w (reds b w n) A

/-! ## 4. Combined and top-level headlines -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
