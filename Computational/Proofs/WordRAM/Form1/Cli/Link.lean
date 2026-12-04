/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Cli.Assembly -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainOfLemmas -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.AtomicLift -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.MainHaltedGame
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# DSL link for the word-RAM CLI conclusion (SC6)

Untrusted. Instantiates the conditional assembly `cliRAMConclusion_of_link` at the concrete DSL
CLI witnesses of `MainHaltedGame.cliHaltedBoundAt_concrete`: the adapter
`cliToModelAdapterProgTblAtomic`, the session family `v1SessionRedsHaltedClamped` and the
composition family `redsHalted`, at `X25519Pt` / `realPEParams`.

* `cliDslClause1_elf`: the DSL clause-1 bound (and `QueryBounded`) of the ELF-direct CLI run at the
  concrete DSL `KeyInd` adversary `cliDslAdvK` and DSL prefix terms `cliDslPrefixTerm`, exactly as
  in `MainOfLemmas.libsignalCliPqElfSecure_of_halted`.
* `cliRAMConclusion_elf_of_link`: the word-RAM `CliRAMConclusion` from the remaining word-RAM ↔ DSL
  link facts (`CliRAMLinkAt`): `advK.run` equals the DSL run, the DSL prefix terms are bounded by
  the word-RAM ones, the word-RAM stage-2 query bound, and the word-RAM `KeyInd` body.
* `cliPqxdhElfSecureAnyKemRAM_of_link` / `cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_link`: the
  ELF-direct word-RAM CLI headlines from `CliRAMRedsOK` + `CliRAMLink` for some `R`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace Computational.Proofs.WordRAM.Form1.Cli.Link

open Arm64.Process (ElfImage)
open MainSecurity (RAMWordWindow)
open MainSecurity.RAMBound (AllGameQueriesFit ramWireMax)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta)
open CryptoVerification.SignalSession (realPEParams CliRun Inputs CliSpecPqxdh
  CliSpecPqxdhOrExcusedAbort CliReachesSampleNttStuck cliRun CliPqxdhBinaryCorrect
  Outcome OutcomeOrExcusedAbort)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  cliGameAdversaryReassoc stageOneAsProbComp UnreachedPqxdhPrimitives PEParams
  withExcusedAbortTerm CliPqxdhAdvantage CliKemFailProb CliPqxdhExcusedAbort keyIndReductionBudget
  modelPrims bhPrefixFullBoundMixV1With realUnreachedPrims v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (BhG CliRAMReds CliRAMRedsOK CliRAMWidthOK
  CliRAMConclusion cliWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.AtomicLift (cliToModelAdapterProgTblAtomic)
open Computational.Proofs.WordRAM.Form1.Cli.Assembly (cliAdvK cliPrefixTerm cliStage1 cliStage2
  KeyIndRAMBody cliRAMConclusion_of_link)
open Computational.Proofs.LibsignalCli.MainHaltedGame (cliHaltedBoundAt_concrete)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_kemFail_and_badProb)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519Dh_commutes
  x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero
  x25519Dh_kerUniform x25519Dh_base_fiber_prob_le)

/-! ## 1. Concrete DSL objects -/

/-- The DSL adapted adversary `L_cli ∘ A` at the concrete adapter. -/
@[expose] noncomputable def cliDslBA (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  (cliToModelAdapterProgTblAtomic (S := S) (ℓ := ℓ) x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A) ()

/-- The DSL composition reductions at the concrete witnesses. -/
@[expose] noncomputable def cliDslRe (S : SignalPqxdh.Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :=
  redsHalted (Pt := X25519Pt) S ℓ (modelPrims X realPEParams) realPEParams.C realPEParams.Q.K qep
    x25519DecT x25519EncT b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs)

/-- The DSL `KeyInd` adversary `kindRed ∘ L_cli ∘ A` at the concrete witnesses. -/
@[expose] noncomputable def cliDslAdvK (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : SignalPqxdh.KeyIndAdversary S :=
  ⟨(cliDslRe S ℓ X qep b qStart qs).kindRed.eval (fun _ => cliDslBA S ℓ A) ()⟩

/-- The DSL per-session prefix term at the concrete witnesses. -/
@[expose] noncomputable def cliDslPrefixTerm (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) (flip : Bool) : ℝ≥0∞ :=
  bhPrefixFullBoundMixV1With S (modelPrims X realPEParams) ℓ (v1SessionRedsHaltedClamped ℓ)
    realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT qep
    (b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j) (qs k) x25519Delta k flip
    (cliDslRe S ℓ X qep b qStart qs) (cliDslBA S ℓ A)

/-! ## 2. DSL clause 1 at the ELF-direct run -/

/-- The DSL `QueryBounded` fact and clause-1 bound for the ELF-direct CLI run at the concrete DSL
witnesses (as in `MainOfLemmas.libsignalCliPqElfSecure_of_halted`). -/
theorem cliDslClause1_elf (S : SignalPqxdh.Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    SignalPqxdh.QueryBounded (cliDslAdvK S ℓ X qep b qStart qs A)
        (keyIndReductionBudget S qStart b) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S (modelPrims X realPEParams)
              (cliDslAdvK S ℓ X qep b qStart qs A) +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              cliDslPrefixTerm S ℓ X qep b qStart qs A k flip) +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) := by
  dsimp only [cliDslAdvK, cliDslPrefixTerm, cliDslRe, cliDslBA]
  let run := cliRun elf
  let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf
  let run₀ := patchRun exc run X Wp
  have hCli₀ : CliSpecPqxdh run₀ X Wp := cliSpecPq_patchRun hSpec
  have hK_tot : CryptoVerification.E2E.MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds Wp.Q.K :=
    Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses.encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x :=
    LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aes256Dec_aes256Enc
  obtain ⟨hK, _hQueries, ⟨exp_H, δ_extra, hPtwise, hBiasH⟩⟩ :=
    (cliHaltedBoundAt_concrete (Pt := X25519Pt) S ℓ).2 run₀ X Wp hCli₀ hK_tot hP δ_kem hKemBin
      x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ x25519Dh_commutes
      x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero hD
      x25519Dh_kerUniform b qStart qs hq32 x25519Delta x25519Dh_base_fiber_prob_le A hA
  refine ⟨hK, ?_⟩
  have hTrans :=
    cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
      x25519DecT x25519EncT A exp_H δ_extra
      (bad := CliPqxdhExcusedAbort exc run Wp)
      (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
      hPtwise
  exact hTrans.trans (add_le_add (add_le_add hBiasH le_rfl) le_rfl)

/-! ## 3. Word-RAM ↔ DSL link facts and the per-run conclusion -/

/-- **OPEN obligation (per-adversary word-RAM ↔ DSL link)**: for one ELF-direct CLI adversary `A`,
1. `(cliAdvK …).run = (cliDslAdvK …).run`: the word-RAM `kindRed ∘ adapter ∘ A` run (through
   `kindWireN`) equals the DSL `redsHalted.kindRed ∘ cliToModelAdapterProgTblAtomic ∘ A` run;
2. `cliDslPrefixTerm … ≤ cliPrefixTerm …`: each session `k < qStart` prefix term of `redsHalted` /
   `v1SessionRedsHaltedClamped` is bounded by `sessionAdvantageBoundG` at `R.model.prefixRed k` and
   `R.session.toMaps`;
3. every `cliStage2` adversary makes at most `qs k` `SM` queries.

**Satisfiability (under `CliRAMLink`'s guards `SetupFits32 S`, `cliWireMin ≤ n`, `CliRAMWidthOK`,
`CliGameAdversaryPerInstanceBounded A b qStart qs`, and `AllGameQueriesFit n`):**
* *Adapter (`B_A = cliDslBA`):* `guardInputLen n` is the identity on `AllGameQueriesFit n`, and
  `KindFuelSim2.modelRun_withKindFuels_eq_of_holes_kind` + `AdapterRetag` equate `adapterRun` with
  `cliToModelAdapterProgTblAtomic.eval` within query fuel `qTot` and cost `bhAdapterCostBudget`.
* *`fitBridgeR` in `kindWireN` never fires:* `cliAdvK` runs `kindRed` over `kindWireN S ℓ X25519Pt n`
  (`fitBridgeR` clamping `KeyIndQuery S` encodings `> n` bits). Every `KeyIndQuery S` issued by
  `redsHalted.kindRed ∘ cliDslBA` is either (a) a `.ki` query forwarded verbatim from `A`, whose
  `BhCliG` encoding `0 :: 0 :: encode kq` has length `≤ n` by `AllGameQueriesFit n`, so
  `|encode kq| < n`; or (b) a handshake query synthesized by `redsHalted.kindRed` from `SetupFits32`
  indices (`< 2 ^ 32`) and fixed-width PQXDH keys/headers (`≤ 1568`-byte ML-KEM-1024 blobs, total
  `< 32000 < 2 ^ 16 = cliWireMin ≤ n` bits). Hence `(BitCodec.encode q).length ≤ n` holds on every
  issued `KeyInd` query, `fitBridgeR` agrees with `unifBridge`, and `Composition.Link` equates
  `(cliAdvK …).run` with `(cliDslAdvK …).run`.
* *Prefix & Stage-2:* `Composition.Link` (`modelRun_liftCompile2B_pair_eq` / `KindFuelSim2`) and
  `Session/Assembly` (`SessionRAMLink`) equate `prefixStage1`/`prefixStage2` and `R.session.toMaps`
  with the halted DSL reductions, whose Stage-2 query count is `≤ qs k` by
  `concreteCompositionRedsAtomic_spec`. -/
def CliRAMLinkAt (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let P := modelPrims X realPEParams
  (cliAdvK S ℓ w n R P qep b qStart qs A).run = (cliDslAdvK S ℓ X qep b qStart qs A).run ∧
  (∀ k < qStart, ∀ flip : Bool,
    cliDslPrefixTerm S ℓ X qep b qStart qs A k flip ≤
      cliPrefixTerm S ℓ w R P qep b qStart qs A k flip) ∧
  ∀ k < qStart,
    ∀ o ∈ support (stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)),
    ∀ flip, CryptoGames.SM.MakesAtMostQueries (cliStage2 S ℓ w R P qep b qStart qs k o.2 flip)
      (qs k)

/-- **Per-run ELF-direct word-RAM CLI conclusion** from the DSL chain and the word-RAM ↔ DSL link
facts plus the word-RAM `KeyInd` body. -/
theorem cliRAMConclusion_elf_of_link (S : SignalPqxdh.Setup)
    (ℓ w n : ℕ) (R : CliRAMReds) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hLink : CliRAMLinkAt S ℓ w n R X qep b qStart qs A)
    (hKI : KeyIndRAMBody S (keyIndReductionBudget S qStart b) w n
      (R.keyInd (keyIndReductionBudget S qStart b))) :
    CliRAMConclusion S ℓ w n R (cliRun elf) X (modelPrims X realPEParams)
      (some (CliReachesSampleNttStuck elf)) δ_kem qep b qStart qs A := by
  obtain ⟨hRun, hPref, hQs⟩ := hLink
  obtain ⟨hQB, hC1⟩ :=
    cliDslClause1_elf S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
  exact cliRAMConclusion_of_link S ℓ w n R (cliRun elf) X (modelPrims X realPEParams)
    (some (CliReachesSampleNttStuck elf)) δ_kem qep b qStart qs A
    (cliDslAdvK S ℓ X qep b qStart qs A) (cliDslPrefixTerm S ℓ X qep b qStart qs A)
    hRun hQB hC1 hPref hQs hKI hP hKemBin

/-! ## 4. ELF-direct headlines from the link -/

/-- **OPEN obligation (all-adversary word-RAM ↔ DSL link + `KeyInd` body)** for a `CliRAMReds`
bundle `R` at `(S, ℓ, w, n)`:
1. `CliRAMLinkAt` holds for every KEM keygen, `qep`, `b`, `qStart`, `qs`, and `A` satisfying
   `ℓ < 10 ^ 6`, the counter bound `2 * (qs k + 1) + 25002 < 2 ^ 32`, `CliRAMWidthOK`,
   `CliGameAdversaryPerInstanceBounded A b qStart qs`, and
   `AllGameQueriesFit n (cliGameAdversaryReassoc A)` (see `CliRAMLinkAt` docstring for why every
   hypothesis — including `fitBridgeR` non-firing on `kindWireN` at `cliWireMin ≤ n` — is satisfied
   by the compiled atomic witnesses);
2. `KeyIndRAMBody S b w n (R.keyInd b)` holds for every `QueryBudget` `b` (discharged by L1's
   compiled `PqxdhKeyIndRAMδ` transducers under `RAMWordWindow w`, `cliWireMin ≤ n`, and
   `SetupFits32 S`). -/
def CliRAMLink (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds) :
    Prop :=
  (∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8) (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs)
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
      CliRAMLinkAt S ℓ w n R (realUnreachedPrims kemKeyGen) qep b qStart qs A) ∧
  ∀ b : SignalPqxdh.QueryBudget, KeyIndRAMBody S b w n (R.keyInd b)

/-- **ELF-direct KEM-generic word-RAM CLI security from the link.** -/
theorem cliPqxdhElfSecureAnyKemRAM_of_link (S : SignalPqxdh.Setup)
    (ℓ : ℕ) (elf : ElfImage)
    (hSpec : ∀ X : UnreachedPqxdhPrimitives,
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
        (cliRun elf) X realPEParams)
    (hR : ∀ (w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
      SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLink S ℓ w n R) :
    CryptoVerification.LibsignalCli.CliPqxdhElfSecureAnyKemRAM S ℓ elf := by
  intro w n hw hn₁ hn₂ hfits
  obtain ⟨R, hOK, hLink, hKI⟩ := hR w n hw hn₁ hn₂ hfits
  refine ⟨R, hOK, ?_⟩
  intro kemKeyGen X P hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 hW A hA hfit
  exact cliRAMConclusion_elf_of_link S ℓ w n R elf X (hSpec X)
    (Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cryptoWellFormedPrimitivesδ_realUnreachedPrims
      kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
    (hLink kemKeyGen qep hℓ b qStart qs hq32 hW A hA hfit) (hKI _)

/-! ## 5. Binary headline from the link -/

theorem outcomeOrExcusedAbort_of_or_not_left
    {exc₁ exc₂ : Inputs → Prop} {run : CliRun} {i : Inputs} {P : Outcome → Prop}
    (h : OutcomeOrExcusedAbort (fun j => exc₁ j ∨ exc₂ j) run i P)
    (hno : ¬ exc₁ i) :
    OutcomeOrExcusedAbort exc₂ run i P := by
  rcases h with hok | ⟨hnone, h₁ | h₂⟩
  · exact .inl hok
  · exact False.elim (hno h₁)
  · exact .inr ⟨hnone, h₂⟩

/-- **Word-RAM binary headline from the link** (form-1 counterpart of
`MainOfLemmas.main_of_lemmas`): Lemma 4 (`CliPqxdhBinaryCorrect`) and, for every setup, `ℓ` and
admissible `(w, n)`, some resource-bounded `R` with the word-RAM ↔ DSL link give
`CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes`. -/
theorem cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_link {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : SignalPqxdh.Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n →
      n ≤ ramWireMax → SignalPqxdh.SetupFits32 S →
      ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLink S ℓ w n R) :
    CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, fun S ℓ => ?_⟩
  exact cliPqxdhElfSecureAnyKemRAM_of_link S ℓ elf
    (fun X => (hElfBin X).1)
    (fun w n hw hn₁ hn₂ hfits => hR S ℓ w n hw hn₁ hn₂ hfits)

end Computational.Proofs.WordRAM.Form1.Cli.Link
