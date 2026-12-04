/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.PqxdhHndl
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.NonVacuityWitness
import VCVio.EvalDist.Monad.Measure

/-!
# Non-Vacuity, `ShortAnsAt`, Codec Lawfulness, and Numerical Sanity Witnesses for Tier-1 HNDL Specs

Untrusted machine-checked companion to `Assumptions/HndlAssumptions.lean` and
`Pqxdh/Security/HeadlineHndlAbstract.lean` (`0 sorry`, `std3` axioms only, no `native_decide`):

1. **Nontriviality (`≤ 1`, never `⊤`):** every new HNDL `InSec*` supremum (`InSecKemIndCca`,
   `InSecHkdfPrf`, `InSecRootKdfPrf`, `InSecKeyInd1KeyHndl`) is at most `1`.
2. **Inhabitedness (`16 ≤ T`, `256 ≤ D`):** every new HNDL cost-bounded native word-RAM adversary
   class is inhabited on every `RAMWordWindow w`.
3. **Lossless boundary codecs & `HkdfPrfQuery.buildIkm` injectivity:** `LawfulBitCodec` for
   `KemCcaQuery`, `HkdfPrfQuery`, `RootKdfPrfQuery` and their oracle sigma types, plus strict
   injectivity of `HkdfPrfQuery.buildIkm` (ruling out trivial concatenation-aliasing attacks).
4. **Honest-answer `ShortAnsAt` / `ShortAns` bounds:**
   * `kemIndCca_chall_fits`: `(pk, ctStar, ssStar)` encodes in `28,515 ≤ ramWireMin = 2 ^ 16` bits.
   * `kemCca_shortAnsAt`, `hkdfPrf_shortAnsAt`, `rootKdfPrf_shortAnsAt`: honest oracle answers in
     all three new primitive games fit inside `2 ^ 17` bits (`≤ 290`, `867`, `578` bits).
   * `hndlKeyInd_dhSecretsResp_shortAns` & `hndlKeyInd_nominal_shortAns`: every nominal
     `KeyIndResponse`, including `.dhSecretsResp` carrying up to `min (min b.q_on b.q_total) S.N_dh`
     32-byte X25519 scalars, satisfies `ShortAns (keyIndSpec S) (hndlKeyIndAnsBound S b n)`.
5. **Concrete numerical sanity check & `w = 64` window non-vacuity:**
   * `pqxdhHndlKeyIndBoundδ_lt_quarter`: at small `piMin`-style parameters (`hndlPiMinSetup`,
     `hndlPiMinBudget`) under conservative `≤ 1 / 2 ^ 40` primitive and `δ` bounds,
     `pqxdhHndlKeyIndBoundδ < 1 / 4`.
   * `w64_hndl_headline_window_nonempty`: all side conditions of `PqxdhHndlKeyIndAbstractδ` hold
     simultaneously at `w = 64`, `n = 2 ^ 16`, `T_A = 1024`, `D_A = 1024`.
   * `keyIndHybridRoSoundAt_one`, `keyIndHybridRoSoundAt_zero_of_q_on_zero`, and
     `hndl_freshness_separation_witness`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Spec.NonVacuityWitness

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAt GameAdvRAMWithinBudget
  LawfulBitCodec RAMCfg RAMComputesWithinCanonWhere RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAns ShortAnsAt TargetRAMWithin ansBudgetSum
  bitsToNat eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecBool instBitCodecList instBitCodecNat
  instBitCodecUInt8 natFieldBits natToBits packBits packBitsAux ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin ramWireMax supportAnsAt unpackWords wordBits wordsFor writeWords)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey F_X25519 HandshakeHdr
  KeyIndAdversary KeyIndInitiatorEntry KeyIndQuery KeyIndResponse KeyIndRespEntry PreKeyBundleInput
  Primitives QueryBudget SessionId Setup activeSendCount activeSpkCount buildSecrets
  fitBytesRef_length hkdfDerive96Ref hkdfExpand96Ref hmacSha256Ref isKeyIndInitStillFresh
  isKeyIndRespStillFresh keyIndInitCorruptionClause keyIndSpec kyberCtLen kyberPkLen
  pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl1KeyRo primQueryBudget primSpec rootCreateChainRef
  sampleBytes32 sampleDRKey96 sampleKemKeyGen sha256Ref word256ToBytes)
open SignalPqxdh.NativeCodecs (dec enc instBitCodecDRKey instBitCodecKeyIndQuery
  instBitCodecKeyIndResponse sigmaCodec)
open SignalPqxdh.Security (kemDecapsFailureTerm)
open SignalPqxdh.Security.Abstract (InSecKemShCr KeyIndHybridRoSoundAt SetupFits32
  instBitCodecKeyIndSigma pqxdhAddrBudget pqxdhHndlKeyIndAdvantageBoundActiveδ
  pqxdhHndlKeyIndBoundActive pqxdhHndlKeyIndBoundδ pqxdhKeyInd1KeyHybridExp
  pqxdhKeyInd1KeyHybridExpForHandshake KeyInd1KeyHybrid KeyInd1KeyHybridRo primAnsBudget
  ramWireMin)
open SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfNativeRAMWithin HkdfPrfQuery InSecHkdfPrf
  InSecKemIndCca InSecKeyInd1KeyHndl InSecRootKdfPrf KemCcaQuery KemIndCca KemIndCcaAdv
  KemIndCcaNativeRAMWithin KeyInd1KeyHndl RootKdfPrf RootKdfPrfAdv RootKdfPrfNativeRAMWithin
  RootKdfPrfQuery hkdfPrfAnsBudget hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget
  hndlKeyIndAnsBound hndlKeyIndAnsBudget hndlKeyIndIOBound instBitCodecHkdfPrfQuery
  instBitCodecKemCcaQuery instBitCodecRootKdfPrfQuery kemCcaAnsBudget kemCcaSpec
  rootKdfPrfAnsBudget rootKdfPrfSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_list lawfulBitCodec_nat
  lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_uint8 lawfulBitCodec_vector)

/-! ## 1. Nontriviality (`InSec* ≤ 1`, never `⊤`) -/

private theorem evalDist_boolBias_le_one (oa : ProbComp Bool) : 𝒟[oa].boolBias ≤ 1 :=
  (ENNReal.absDiff_le_add _ _).trans <| by
    rw [MeasureTheory.Measure.apply_true_add_apply_false]
    exact evalDist_apply_univ_le_one oa

theorem inSecKemIndCca_le_one (P : Primitives) (w T D q_dec q_prim : ℕ) :
    InSecKemIndCca P w T D q_dec q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecHkdfPrf_le_one (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecHkdfPrf P w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecRootKdfPrf_le_one (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecRootKdfPrf P w T D q_prf q_prim ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecKeyInd1KeyHndl_le_one (S : Setup) (P : Primitives) (w n T D : ℕ) (b : QueryBudget) :
    InSecKeyInd1KeyHndl S P w n T D b ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => evalDist_boolBias_le_one _

theorem inSecKemIndCca_ne_top (P : Primitives) (w T D q_dec q_prim : ℕ) :
    InSecKemIndCca P w T D q_dec q_prim ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (inSecKemIndCca_le_one P w T D q_dec q_prim)

theorem inSecHkdfPrf_ne_top (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecHkdfPrf P w T D q_prf q_prim ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (inSecHkdfPrf_le_one P w T D q_prf q_prim)

theorem inSecRootKdfPrf_ne_top (P : Primitives) (w T D q_prf q_prim : ℕ) :
    InSecRootKdfPrf P w T D q_prf q_prim ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (inSecRootKdfPrf_le_one P w T D q_prf q_prim)

theorem inSecKeyInd1KeyHndl_ne_top (S : Setup) (P : Primitives) (w n T D : ℕ) (b : QueryBudget) :
    InSecKeyInd1KeyHndl S P w n T D b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (inSecKeyInd1KeyHndl_le_one S P w n T D b)

/-! ## 2. Inhabitedness of Every New HNDL `InSec*` Adversary Class (`16 ≤ T`, `256 ≤ D`) -/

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

private theorem packBits_length_le (w : ℕ) (bs : List Bool) :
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

private theorem ramCanonQueriesWhere_of_noQuery {ι : Type} (spec : OracleSpec ι)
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

/-- Zero-query 5-instruction native word-RAM program emitting `[false]` (`Bool.false`). -/
@[expose] def pConstFalse : RAMProgram 2 :=
  [.const 0 0, .const 1 0, .store 0 1, .const 1 1, .halt 0 1]

private theorem pConstFalse_bits_le : ramProgramBits pConstFalse ≤ 96 := by
  simp [pConstFalse, ramProgramBits, ramInstrBits, natFieldBits, natToBits]

private theorem unpackWords_zero_one {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ) (h0 : mem 0 = 0) :
    unpackWords w mem 0 1 = [false] := by
  have hwf : wordsFor w 1 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  unfold unpackWords
  rw [hwf, show List.range 1 = [0] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, h0]
  apply List.ext_getElem
  · simp [wordBits]; omega
  · intro i _ h2
    have hi : i = 0 := by simp at h2; omega
    subst hi; simp [wordBits]

private theorem pConstFalse_phase {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T Q Sp : ℕ} {ansBudget : W.Domain → ℕ} {post : List Bool → RAMSnapshot 2 → Prop}
    (hw : 64 ≤ w) (hnFit : n_in + 4 < 2 ^ (w - 4)) (hT : 8 ≤ T)
    (bs : List Bool) (hbs : bs.length ≤ n_in) (hSp : n_in + 4 ≤ Sp)
    (hPost : ∀ σ, post [false] σ) :
    RAMPhaseHaltsStepAt W w pConstFalse T Q Sp ansBudget
      (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) post (RAMSnapshot.empty 2) bs ∧
    ∃ cFinal, ramRunPhase (spec := W) w RAMMacros.none pConstFalse T (RAMSnapshot.empty 2) bs =
      pure (some ([false], cFinal)) := by
  obtain ⟨f, rfl⟩ : ∃ f, T = f + 6 := ⟨T - 6, by omega⟩
  have hwf1 : wordsFor w 1 = 1 := wordsFor_eq_one hw (by decide) (by decide)
  set ws := packBits w bs
  have hwsLe : ws.length ≤ n_in + 1 :=
    (packBits_length_le w bs).trans ((wordsFor_le_succ (by omega)).trans (by omega))
  have hb0 := bank0_fits_of_le hw (show 0 ≤ 2 ^ 22 by decide)
  have hb1 := bank0_fits_of_le hw (show 1 ≤ 2 ^ 22 by decide)
  have hfBs : Fits w bs.length := fits_of_bank0 (by omega)
  have hfWs : Fits w (ws.length + 1) := fits_of_bank0 (by omega)
  let snap := RAMSnapshot.empty 2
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
  let c₄ : RAMCfg 2 := { c₃ with pc := 4, data := c₃.data.set 1 1, time := 4 }
  let c₅ : RAMCfg 2 := { c₄ with time := 6, touched := c₄.touched ∪ Finset.Ico 0 1 }
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) pConstFalse c₀ = pure (.next c₁) := by
    simp [ramStepWithin, ramStep, pConstFalse, c₀, hb0.2, ramInstrPreCost, c₁]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) pConstFalse c₁ = pure (.next c₂) := by
    simp [ramStepWithin, ramStep, pConstFalse, c₁, hb0.2, ramInstrPreCost, c₂]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) pConstFalse c₂ = pure (.next c₃) := by
    have hr0 : c₂.data.regs 0 = 0 := by simp [c₂, c₁, RAMData.set]
    have hr1 : c₂.data.regs 1 = 0 := by simp [c₂, RAMData.set]
    unfold ramStepWithin ramStep
    simp only [show c₂.pc = 2 from rfl, pConstFalse, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₂.time = 2 from rfl,
      show 2 + 1 ≤ f + 6 by omega, ↓reduceIte, hr0, hr1, pure_bind, c₃]
  have hs3 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) pConstFalse c₃ = pure (.next c₄) := by
    simp [ramStepWithin, ramStep, pConstFalse, c₃, hb1.2, ramInstrPreCost, c₄]
  have hs4 : ramStepWithin (spec := W) w RAMMacros.none (f + 6) pConstFalse c₄ =
      pure (.halt [false] c₅) := by
    have hr0 : c₄.data.regs 0 = 0 := by simp [c₄, c₃, c₂, c₁, RAMData.set]
    have hr1 : c₄.data.regs 1 = 1 := by simp [c₄, RAMData.set]
    have hunp : unpackWords w c₄.data.mem 0 1 = [false] :=
      unpackWords_zero_one hw c₄.data.mem (by simp [c₄, c₃, RAMData.set])
    unfold ramStepWithin ramStep
    simp only [show c₄.pc = 4 from rfl, pConstFalse, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ramInstrPreCost, show c₄.time = 4 from rfl, hr0, hr1, hwf1,
      show 4 + (1 + 1) ≤ f + 6 by omega, ↓reduceIte, show Fits w (0 + 1) from hb1.2, hunp,
      pure_bind, c₅]
  have hm0 : ∀ a ∈ c₀.touched, a < 2 ^ (w - 4) := by
    intro a ha
    simp only [c₀, snap, RAMSnapshot.empty, Finset.empty_union, Finset.mem_range] at ha
    omega
  have hm3 : ∀ a ∈ c₃.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hb0.1
    · exact hm0 a ha'
  have hm5 : ∀ a ∈ c₅.touched, a < 2 ^ (w - 4) := by
    intro a ha; rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact hm3 a ha1
    · simp only [Finset.mem_Ico] at ha2; have : a = 0 := by omega
      subst a; exact hb0.1
  have hcard0 : c₀.touched.card ≤ ws.length + 1 := by
    simp [c₀, snap, RAMSnapshot.empty]
  have hcard3 : c₃.touched.card ≤ n_in + 3 := by
    have h := Finset.card_insert_le 0 c₀.touched
    change (insert 0 c₀.touched).card ≤ _
    omega
  have hcard5 : c₅.touched.card ≤ n_in + 4 := by
    have u := Finset.card_union_le c₃.touched (Finset.Ico 0 1)
    have cI : (Finset.Ico 0 1).card = 1 := by simp
    dsimp only [c₅, c₄]
    omega
  have hh4 : ramRunHaltsAt W w pConstFalse (f + 6) Q Sp ansBudget
      (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4)) post (f + 2) c₄ :=
    det_halt_halts hs4 (by dsimp only [c₄]; omega) (Nat.zero_le _)
      (by dsimp only [c₄]; omega) hm3
      (by simp [ramQueryPreOK, pConstFalse, c₄])
      (by show 6 ≤ f + 6; omega) (Nat.zero_le _) (by omega) hm5 (hPost _)
  have hh3 := det_step_halts hs3 (by dsimp only [c₃]; omega) (Nat.zero_le _) (by omega) hm3
    (by simp [ramQueryPreOK, pConstFalse, c₃]) hh4
  have hh2 := det_step_halts hs2 (by dsimp only [c₂]; omega) (Nat.zero_le _)
    (by change c₀.touched.card ≤ Sp; omega) hm0
    (by simp [ramQueryPreOK, pConstFalse, c₂]) hh3
  have hh1 := det_step_halts hs1 (by dsimp only [c₁]; omega) (Nat.zero_le _)
    (by change c₀.touched.card ≤ Sp; omega) hm0
    (by simp [ramQueryPreOK, pConstFalse, c₁]) hh2
  have hh0 := det_step_halts hs0 (by dsimp only [c₀]; omega) (Nat.zero_le _) (by omega) hm0
    (by simp [ramQueryPreOK, pConstFalse, c₀]) hh1
  have hRun : ramRunWithin (spec := W) w RAMMacros.none pConstFalse (f + 6) (f + 6) c₀ =
      pure (some ([false], c₅)) := by
    simp only [ramRunWithin, hs0, hs1, hs2, hs3, hs4, pure_bind]
  refine ⟨⟨c₀, hLoad, hh0⟩, c₅, ?_⟩
  unfold ramRunPhase
  rw [show RAMSnapshot.empty 2 = snap from rfl, hLoad]
  exact hRun

private theorem targetRAMWithin_constFalse {ι : Type} (W : OracleSpec ι) {In : Type}
    [BitCodec In] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T Q D : ℕ} (ansBudget : W.Domain → ℕ)
    (hw : 64 ≤ w) (hnFit : n_in + 4 < 2 ^ (w - 4)) (hT : 8 ≤ T) (hD : 128 ≤ D) :
    TargetRAMWithin W w n_in ansBudget T Q D (fun _ : In => pure false) := by
  refine ⟨n_in + 4, 2, pConstFalse, false, ?_, fun x hx => ?_⟩
  · have := pConstFalse_bits_le
    have hf : (BitCodec.encode false).length = 1 := rfl
    omega
  · obtain ⟨hHalts, cFinal, hPhase⟩ :=
      pConstFalse_phase W (ansBudget := ansBudget) (Q := Q) (Sp := n_in + 4)
        (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        hw hnFit hT (BitCodec.encode x) hx le_rfl (fun _ => ⟨false, [], rfl⟩)
    refine ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hHalts, ?_⟩
    unfold eqOnAnsAt evalOracleRAM
    simp [hPhase, BitCodec.decode]

private theorem gameAdvRAMWithinAt_constFalse {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w n T Q D : ℕ} (ansBudget : G.Domain → ℕ) (hw : 64 ≤ w)
    (hBank : 2 ^ (w - 4) ≤ addrBound) (hT : 8 ≤ T) (hD : 128 ≤ D) :
    GameAdvRAMWithinAt G addrBound w n ansBudget T Q D (pure false) := by
  refine ⟨⟨4, 2, pConstFalse, false, ?_, fun () _ => ?_⟩, by simp [AllQueriesFit]⟩
  · have := pConstFalse_bits_le
    have hf : (BitCodec.encode false).length = 1 := rfl
    omega
  · have h4 : 0 + 4 < 2 ^ (w - 4) := (bank0_fits_of_le hw (by decide : 4 ≤ 2 ^ 22)).1
    obtain ⟨hHalts, cFinal, hPhase⟩ :=
      pConstFalse_phase G (n_in := 0) (ansBudget := ansBudget) (Q := Q) (Sp := 4)
        (post := fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        hw h4 hT [] (by simp) le_rfl (fun _ => ⟨false, [], rfl⟩)
    have hnoq : ∀ (pc : ℕ) ptr len out outLen,
        pConstFalse[pc]? ≠ some (RAMInstr.query ptr len out outLen) := by
      intro pc ptr len out outLen
      rcases pc with _ | _ | _ | _ | _ | pc <;> simp [pConstFalse]
    refine ⟨ramPhaseHaltsStepAt_mono_memOK
      (fun _ hm a ha => lt_of_lt_of_le (hm a ha) hBank) hHalts,
      fun c₀ _ => ramCanonQueriesWhere_of_noQuery G w _ pConstFalse hnoq T ansBudget T c₀,
      ?_⟩
    unfold eqOnAnsAt evalOracleRAM
    simp [BitCodec.encode, BitCodec.decode, hPhase]

/-- **Inhabitedness of all 4 new HNDL `InSec*` adversary classes** (`InSecKemIndCca`,
`InSecHkdfPrf`, `InSecRootKdfPrf`, and `InSecKeyInd1KeyHndl`) on every `RAMWordWindow w` whenever
`16 ≤ T` and `256 ≤ D`. -/
theorem hndl_inSec_classes_inhabited (S : Setup) (b : QueryBudget) {w n T D : ℕ}
    (hw : RAMWordWindow w) (hT : 16 ≤ T) (hD : 256 ≤ D)
    (q_dec q_prf q_prim : ℕ) :
    (∃ A : KemIndCcaAdv,
      (A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim) ∧
      KemIndCcaNativeRAMWithin w T D A) ∧
    (∃ A : HkdfPrfAdv,
      (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧
      HkdfPrfNativeRAMWithin w T D A) ∧
    (∃ A : RootKdfPrfAdv,
      (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧
      RootKdfPrfNativeRAMWithin w T D A) ∧
    (∃ B : BoundedAdv (KeyIndAdversary S) b,
      GameAdvRAMWithinAt (keyIndSpec S) (4 * 2 ^ (w - 4)) w n (hndlKeyIndAnsBudget S b n)
        T b.q_total D B.1.run) := by
  have hMinFit : ramWireMin + 4 < 2 ^ (w - 4) := by
    unfold ramWireMin
    exact (bank0_fits_of_le hw.1 (by decide : 2 ^ 16 + 4 ≤ 2 ^ 22)).1
  have h0Fit : 0 + 4 < 2 ^ (w - 4) :=
    (bank0_fits_of_le hw.1 (by decide : 4 ≤ 2 ^ 22)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ _ _ => pure false, 0, 0⟩,
      ⟨⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩, Nat.zero_le _, Nat.zero_le _⟩,
      fun _ => pure false, ?_, fun _ _ _ _ => by simp⟩
    exact targetRAMWithin_constFalse (primSpec + kemCcaSpec) _ hw.1 hMinFit (by omega) (by omega)
  · refine ⟨⟨pure false, 0, 0⟩,
      ⟨⟨by simp, by simp⟩, Nat.zero_le _, Nat.zero_le _⟩,
      fun () => pure false, ?_, by simp⟩
    exact targetRAMWithin_constFalse (primSpec + hkdfPrfSpec) _ hw.1 h0Fit (by omega) (by omega)
  · refine ⟨⟨pure false, 0, 0⟩,
      ⟨⟨by simp, by simp⟩, Nat.zero_le _, Nat.zero_le _⟩,
      fun () => pure false, ?_, by simp⟩
    exact targetRAMWithin_constFalse (primSpec + rootKdfPrfSpec) _ hw.1 h0Fit (by omega) (by omega)
  · refine ⟨⟨⟨pure false⟩, ⟨by simp, by simp, by simp, by simp, by simp⟩⟩, ?_⟩
    exact gameAdvRAMWithinAt_constFalse (keyIndSpec S) (hndlKeyIndAnsBudget S b n) hw.1
      (by omega) (by omega) (by omega)

/-! ## 3. Lossless `LawfulBitCodec` Witnesses & `HkdfPrfQuery.buildIkm` Injectivity -/

private theorem lawfulBitCodec_bytes : LawfulBitCodec Bytes :=
  lawfulBitCodec_list lawfulBitCodec_uint8

private theorem lawfulBitCodec_vec32 : LawfulBitCodec (List.Vector UInt8 32) :=
  lawfulBitCodec_vector 32 lawfulBitCodec_uint8

private theorem lawfulBitCodec_drKey : LawfulBitCodec DRKey := by
  intro ⟨rk, ck, pk⟩ rest
  change (do
    let (a, r) ← dec Bytes (enc rk ++ enc ck ++ enc pk ++ rest)
    let (b, r) ← dec Bytes r
    let (c, r) ← dec Bytes r
    some (({ rootKey := a, chainKey := b, pqrKey := c } : DRKey), r)) =
    some (({ rootKey := rk, chainKey := ck, pqrKey := pk } : DRKey), rest)
  simp only [dec, enc, List.append_assoc]
  rw [lawfulBitCodec_bytes rk]
  dsimp only [Bind.bind, Option.bind]
  rw [lawfulBitCodec_bytes ck]
  dsimp only [Bind.bind, Option.bind]
  rw [lawfulBitCodec_bytes pk]

private theorem lawfulBitCodec_sigmaCodec {ι : Type} (spec : OracleSpec ι) [BitCodec ι]
    [∀ q, BitCodec (spec q)] (hι : LawfulBitCodec ι) (hR : ∀ q, LawfulBitCodec (spec q)) :
    @LawfulBitCodec (Σ q : spec.Domain, spec.Range q) (sigmaCodec spec) := by
  intro ⟨q, a⟩ rest
  change (do
    let (q', r) ← dec ι (enc q ++ enc a ++ rest)
    let (a', r) ← dec (spec q') r
    some ((Sigma.mk (β := spec.Range) q' a'), r)) =
    some ((Sigma.mk (β := spec.Range) q a), rest)
  simp only [dec, enc, List.append_assoc]
  rw [hι q]
  dsimp only [Bind.bind, Option.bind]
  rw [hR q a]

theorem lawfulBitCodec_kemCcaQuery : LawfulBitCodec KemCcaQuery := by
  intro ⟨ct⟩ rest
  change (dec Bytes (enc ct ++ rest)).map (fun (ct', r) => (KemCcaQuery.decaps ct', r)) =
    some (.decaps ct, rest)
  simp only [dec, enc]
  rw [lawfulBitCodec_bytes ct]
  rfl

theorem lawfulBitCodec_kemCcaSigma :
    LawfulBitCodec (Σ q : kemCcaSpec.Domain, kemCcaSpec.Range q) :=
  lawfulBitCodec_sigmaCodec kemCcaSpec lawfulBitCodec_kemCcaQuery
    (fun _ => lawfulBitCodec_option lawfulBitCodec_bytes)

theorem lawfulBitCodec_hkdfPrfQuery : LawfulBitCodec HkdfPrfQuery := by
  intro q rest
  cases q with
  | eval3 d1 d2 d3 =>
      change (do
        let (t, r) ← dec Nat (enc (0 : Nat) ++ enc d1 ++ enc d2 ++ enc d3 ++ rest)
        match t with
        | 0 => do
            let (a1, r) ← dec (List.Vector UInt8 32) r
            let (a2, r) ← dec (List.Vector UInt8 32) r
            let (a3, r) ← dec (List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval3 a1 a2 a3, r)
        | 1 => do
            let (a1, r) ← dec (List.Vector UInt8 32) r
            let (a2, r) ← dec (List.Vector UInt8 32) r
            let (a3, r) ← dec (List.Vector UInt8 32) r
            let (a4, r) ← dec (List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval4 a1 a2 a3 a4, r)
        | _ => none) = some (HkdfPrfQuery.eval3 d1 d2 d3, rest)
      simp only [dec, enc, List.append_assoc]
      rw [lawfulBitCodec_nat 0]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d1]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d2]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d3]
      rfl
  | eval4 d1 d2 d3 d4 =>
      change (do
        let (t, r) ← dec Nat (enc (1 : Nat) ++ enc d1 ++ enc d2 ++ enc d3 ++ enc d4 ++ rest)
        match t with
        | 0 => do
            let (a1, r) ← dec (List.Vector UInt8 32) r
            let (a2, r) ← dec (List.Vector UInt8 32) r
            let (a3, r) ← dec (List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval3 a1 a2 a3, r)
        | 1 => do
            let (a1, r) ← dec (List.Vector UInt8 32) r
            let (a2, r) ← dec (List.Vector UInt8 32) r
            let (a3, r) ← dec (List.Vector UInt8 32) r
            let (a4, r) ← dec (List.Vector UInt8 32) r
            some (HkdfPrfQuery.eval4 a1 a2 a3 a4, r)
        | _ => none) = some (HkdfPrfQuery.eval4 d1 d2 d3 d4, rest)
      simp only [dec, enc, List.append_assoc]
      rw [lawfulBitCodec_nat 1]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d1]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d2]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d3]
      dsimp only [Bind.bind, Option.bind]
      rw [lawfulBitCodec_vec32 d4]
      rfl

theorem lawfulBitCodec_hkdfPrfSigma :
    LawfulBitCodec (Σ q : hkdfPrfSpec.Domain, hkdfPrfSpec.Range q) :=
  lawfulBitCodec_sigmaCodec hkdfPrfSpec lawfulBitCodec_hkdfPrfQuery (fun _ => lawfulBitCodec_drKey)

theorem lawfulBitCodec_rootKdfPrfQuery : LawfulBitCodec RootKdfPrfQuery := by
  intro ⟨dh⟩ rest
  change (dec Bytes (enc dh ++ rest)).map (fun (dh', r) => (RootKdfPrfQuery.eval dh', r)) =
    some (.eval dh, rest)
  simp only [dec, enc]
  rw [lawfulBitCodec_bytes dh]
  rfl

theorem lawfulBitCodec_rootKdfPrfSigma :
    LawfulBitCodec (Σ q : rootKdfPrfSpec.Domain, rootKdfPrfSpec.Range q) :=
  lawfulBitCodec_sigmaCodec rootKdfPrfSpec lawfulBitCodec_rootKdfPrfQuery
    (fun _ => lawfulBitCodec_prod lawfulBitCodec_bytes lawfulBitCodec_bytes)

/-- **Strict injectivity of `HkdfPrfQuery.buildIkm`:** distinct 3-DH or 4-DH `HkdfPrfQuery` inputs
always produce distinct `ikm` byte strings for any fixed `ss`, ruling out trivial concatenation
collisions against `HkdfPrf`. -/
theorem hkdfPrfQuery_buildIkm_injective (ss : Bytes) :
    Function.Injective (fun q : HkdfPrfQuery => q.buildIkm ss) := by
  intro q₁ q₂ hEq
  cases q₁ with
  | eval3 a1 a2 a3 =>
      cases q₂ with
      | eval3 b1 b2 b3 =>
          simp only [HkdfPrfQuery.buildIkm, buildSecrets, List.append_assoc] at hEq
          have h1 := List.append_cancel_left hEq
          have h2 := List.append_inj h1 (by simp [a1.toList_length, b1.toList_length])
          have h3 := List.append_inj h2.2 (by simp [a2.toList_length, b2.toList_length])
          have h4 := List.append_inj h3.2 (by simp [a3.toList_length, b3.toList_length])
          have e1 : a1 = b1 := Subtype.ext h2.1
          have e2 : a2 = b2 := Subtype.ext h3.1
          have e3 : a3 = b3 := Subtype.ext h4.1
          subst e1; subst e2; subst e3; rfl
      | eval4 b1 b2 b3 b4 =>
          have hlen := congrArg List.length hEq
          simp [HkdfPrfQuery.buildIkm, buildSecrets, F_X25519, a1.toList_length, a2.toList_length,
            a3.toList_length, b1.toList_length, b2.toList_length, b3.toList_length,
            b4.toList_length] at hlen
  | eval4 a1 a2 a3 a4 =>
      cases q₂ with
      | eval3 b1 b2 b3 =>
          have hlen := congrArg List.length hEq
          simp [HkdfPrfQuery.buildIkm, buildSecrets, F_X25519, a1.toList_length, a2.toList_length,
            a3.toList_length, a4.toList_length, b1.toList_length, b2.toList_length,
            b3.toList_length] at hlen
      | eval4 b1 b2 b3 b4 =>
          simp only [HkdfPrfQuery.buildIkm, buildSecrets, List.append_assoc] at hEq
          have h1 := List.append_cancel_left hEq
          have h2 := List.append_inj h1 (by simp [a1.toList_length, b1.toList_length])
          have h3 := List.append_inj h2.2 (by simp [a2.toList_length, b2.toList_length])
          have h4 := List.append_inj h3.2 (by simp [a3.toList_length, b3.toList_length])
          have h5 := List.append_inj h4.2 (by simp [a4.toList_length, b4.toList_length])
          have e1 : a1 = b1 := Subtype.ext h2.1
          have e2 : a2 = b2 := Subtype.ext h3.1
          have e3 : a3 = b3 := Subtype.ext h4.1
          have e4 : a4 = b4 := Subtype.ext h5.1
          subst e1; subst e2; subst e3; subst e4; rfl

/-! ## 4. Honest-Answer `ShortAnsAt` / `ShortAns` Witnesses -/

/-- Stateless per-query answer-length fit: every answer in `support (impl q)` satisfies
`ShortAnsAt spec ansBudget q`. -/
@[expose] def AnswersFitAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) → ShortAnsAt spec ansBudget q a

private theorem encode_uint8_len (b : UInt8) : (BitCodec.encode b).length = 8 := by
  simp [BitCodec.encode]

private theorem encode_uint32_len (u : UInt32) : (BitCodec.encode u).length = 32 := by
  simp [BitCodec.encode]

private theorem encode_option_some_len {α : Type} [BitCodec α] (x : α) :
    (BitCodec.encode (some x)).length = 1 + (BitCodec.encode x).length := by
  simp [BitCodec.encode]; omega

private theorem encode_prod_len {α β : Type} [BitCodec α] [BitCodec β] (p : α × β) :
    (BitCodec.encode p).length = (BitCodec.encode p.1).length + (BitCodec.encode p.2).length :=
  List.length_append

private theorem encode_list_len_eq {α : Type} [BitCodec α] (k : ℕ)
    (h : ∀ x : α, (BitCodec.encode x).length = k) :
    ∀ xs : List α, (BitCodec.encode xs).length = (k + 1) * xs.length + 1
  | [] => rfl
  | x :: rest => by
      have ih := encode_list_len_eq k h rest
      change (instBitCodecList.encodeList rest).length = (k + 1) * rest.length + 1 at ih
      change (true :: (BitCodec.encode x ++ instBitCodecList.encodeList rest)).length =
        (k + 1) * (x :: rest).length + 1
      simp only [List.length_cons, List.length_append, h x, ih]
      ring

private theorem encode_list_len_le {α : Type} [BitCodec α] (k : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (BitCodec.encode x).length ≤ k) →
      (BitCodec.encode xs).length ≤ (k + 1) * xs.length + 1
  | [], _ => by simp [BitCodec.encode, instBitCodecList.encodeList]
  | x :: rest, hx => by
      have hhead := hx x (List.mem_cons_self ..)
      have ih := encode_list_len_le k rest (fun y hy => hx y (List.mem_cons_of_mem x hy))
      change (instBitCodecList.encodeList rest).length ≤ (k + 1) * rest.length + 1 at ih
      change (true :: (BitCodec.encode x ++ instBitCodecList.encodeList rest)).length ≤
        (k + 1) * (x :: rest).length + 1
      simp only [List.length_cons, List.length_append]
      have e : (k + 1) * (rest.length + 1) + 1 = (k + 1) + ((k + 1) * rest.length + 1) := by ring
      omega

private theorem encode_bytes_len (bs : Bytes) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  encode_list_len_eq 8 encode_uint8_len bs

private theorem shortAnsAt_sigmaCodec_iff {ι : Type} (spec : OracleSpec ι) [BitCodec ι]
    [∀ q, BitCodec (spec q)] (b : spec.Domain → ℕ) (q : ι) (a : spec q) :
    @ShortAnsAt _ spec _ (sigmaCodec spec) b q a ↔
      (BitCodec.encode (α := spec q) a).length ≤ b q := by
  unfold ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode (α := spec q) a).length ≤
    (BitCodec.encode q).length + b q ↔ _
  rw [List.length_append]
  omega

private theorem shortAnsAt_singleOracleSigma_iff {Q R : Type} [BitCodec Q] [BitCodec R]
    (b : (Q →ₒ R).Domain → ℕ) (q : Q) (a : R) :
    ShortAnsAt (Q →ₒ R) b q a ↔ (BitCodec.encode a).length ≤ b q := by
  unfold ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + b q ↔ _
  rw [List.length_append]
  omega

private theorem encode_drKey_len_le {dk : DRKey}
    (h : dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32) :
    (BitCodec.encode dk).length ≤ 867 := by
  change (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey).length ≤ 867
  simp only [List.length_append, enc, encode_bytes_len]
  omega

private theorem hkdfDerive96_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (ikm : Bytes) :
    (P.hkdfDerive96 ikm).rootKey.length = 32 ∧
      (P.hkdfDerive96 ikm).chainKey.length = 32 ∧
      (P.hkdfDerive96 ikm).pqrKey.length = 32 := by
  rw [hP.hkdfDerive96_eq_ref]
  simp [hkdfDerive96Ref, hkdfExpand96Ref, hmacSha256Ref, sha256Ref, fitBytesRef_length]

private theorem rootCreateChain_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (rk dh : Bytes) :
    (P.rootCreateChain rk dh).1.length = 32 ∧ (P.rootCreateChain rk dh).2.length = 32 := by
  rw [hP.rootCreateChain_eq_ref]
  simp [rootCreateChainRef, hmacSha256Ref, sha256Ref, fitBytesRef_length]

/-- **Honest `kemIndCcaExp` challenge input fits inside `ramWireMin = 2 ^ 16`:** under
`CryptoWellFormedPrimitivesδ P`, `(pk, ctStar, ssStar)` encodes in `28,515 ≤ 65,536` bits,
discharging `KemIndCcaNativeRAMWithin`'s input-size premise. -/
theorem kemIndCca_chall_fits {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (seed r : Bytes) (ss0 ctStar ss1 : Bytes) (b : Bool)
    (hEnc : P.kemEncaps (P.kemKeyGen seed).1 r = some (ss0, ctStar))
    (hss1 : ss1.length = 32) :
    (BitCodec.encode ((P.kemKeyGen seed).1, ctStar, if b then ss0 else ss1)).length ≤
      ramWireMin := by
  have hpk := (hP.kemKeyGen_valid seed).1
  have hct := hP.kemEncaps_len (P.kemKeyGen seed).1 r ss0 ctStar hEnc
  rw [encode_prod_len, encode_prod_len, encode_bytes_len, encode_bytes_len, encode_bytes_len,
    hpk, hct.2]
  dsimp only [kyberPkLen, ramWireMin]
  cases b <;> simp [hct.1, hss1]

/-- **Honest `kemIndCcaExp` decapsulation oracle answers satisfy `AnswersFitAt kemCcaAnsBudget`**
(`≤ 290 ≤ 2 ^ 17` bits) under `CryptoWellFormedPrimitivesδ P`. -/
theorem kemCca_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk ctStar : Bytes) :
    let decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
      if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
    AnswersFitAt kemCcaAnsBudget decImpl := by
  intro decImpl ⟨ct⟩ a ha
  rw [shortAnsAt_sigmaCodec_iff]
  change (BitCodec.encode a).length ≤ 2 ^ 17
  dsimp only [decImpl] at ha
  split_ifs at ha
  · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
    change 1 ≤ 2 ^ 17; decide
  · simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha
    rcases heq : P.kemDecaps sk ct with _ | ss
    · change 1 ≤ 2 ^ 17; decide
    · have hsl := hP.kemDecaps_len sk ct ss heq
      rw [encode_option_some_len, encode_bytes_len, hsl]; decide

/-- Cache invariant for `hkdfPrfExp`'s lazy random-world cache. -/
@[expose] def HkdfCacheShort (cache : List (HkdfPrfQuery × DRKey)) : Prop :=
  ∀ e ∈ cache, e.2.rootKey.length ≤ 32 ∧ e.2.chainKey.length ≤ 32 ∧ e.2.pqrKey.length ≤ 32

/-- **Honest `hkdfPrfExp` oracle answers satisfy `ShortAnsAt hkdfPrfSpec hkdfPrfAnsBudget`**
(`≤ 867 ≤ 2 ^ 17` bits) and preserve `HkdfCacheShort`. -/
theorem hkdfPrf_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (ss : Bytes) :
    let impl : QueryImpl hkdfPrfSpec (StateT (List (HkdfPrfQuery × DRKey)) ProbComp) :=
      fun q => do
        if b then
          return P.hkdfDerive96 (q.buildIkm ss)
        else
          let cache ← get
          match cache.find? (fun (q', _) => q' == q) with
          | some (_, dk) => return dk
          | none =>
            let dk ← liftM sampleDRKey96
            set ((q, dk) :: cache)
            return dk
    ∀ s, HkdfCacheShort s → ∀ q out, out ∈ support ((impl q).run s) →
      ShortAnsAt hkdfPrfSpec hkdfPrfAnsBudget q out.1 ∧ HkdfCacheShort out.2 := by
  intro impl s hs q out hout
  rw [shortAnsAt_sigmaCodec_iff]
  change (BitCodec.encode out.1).length ≤ 2 ^ 17 ∧ HkdfCacheShort out.2
  cases b
  · dsimp only [impl] at hout
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? (fun x => x.1 == q) with _ | ⟨q', dk⟩
    · rw [hfind] at hout
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨dk, s'⟩, hdk, _, rfl, rfl⟩ := hout
      have hdkLen : dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 := by
        change (dk, s') ∈ support (sampleDRKey96 >>= fun a => pure (a, s)) at hdk
        simp only [sampleDRKey96, sampleBytes32, support_bind, Set.mem_iUnion, support_map,
          Set.mem_image, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hdk
        obtain ⟨dk', ⟨rk, ⟨_, -, rfl⟩, ck, ⟨_, -, rfl⟩, pk, ⟨_, -, rfl⟩, rfl⟩, rfl, -⟩ := hdk
        simp [word256ToBytes]
      refine ⟨(encode_drKey_len_le hdkLen).trans (by decide), fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hdkLen
      · exact hs e hrest
    · rw [hfind] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hdk := hs (q', dk) (List.mem_of_find?_eq_some hfind)
      exact ⟨(encode_drKey_len_le hdk).trans (by decide), hs⟩
  · dsimp only [impl] at hout
    simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    have hd := hkdfDerive96_byte_lens hP (q.buildIkm ss)
    exact ⟨(encode_drKey_len_le ⟨hd.1.le, hd.2.1.le, hd.2.2.le⟩).trans (by decide), hs⟩

/-- Cache invariant for `rootKdfPrfExp`'s lazy random-world cache. -/
@[expose] def RootKdfCacheShort (cache : List (Bytes × (Bytes × Bytes))) : Prop :=
  ∀ e ∈ cache, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32

/-- **Honest `rootKdfPrfExp` oracle answers satisfy `ShortAnsAt rootKdfPrfSpec rootKdfPrfAnsBudget`**
(`≤ 578 ≤ 2 ^ 17` bits) and preserve `RootKdfCacheShort`. -/
theorem rootKdfPrf_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (rk : Bytes) :
    let impl : QueryImpl rootKdfPrfSpec (StateT (List (Bytes × (Bytes × Bytes))) ProbComp) :=
      fun (.eval dh) => do
        if b then
          return P.rootCreateChain rk dh
        else
          let cache ← get
          match cache.find? (fun (d, _) => d == dh) with
          | some (_, out) => return out
          | none =>
            let rk1 ← liftM sampleBytes32
            let ck1 ← liftM sampleBytes32
            set ((dh, (rk1, ck1)) :: cache)
            return (rk1, ck1)
    ∀ s, RootKdfCacheShort s → ∀ q out, out ∈ support ((impl q).run s) →
      ShortAnsAt rootKdfPrfSpec rootKdfPrfAnsBudget q out.1 ∧ RootKdfCacheShort out.2 := by
  intro impl s hs ⟨dh⟩ out hout
  rw [shortAnsAt_sigmaCodec_iff]
  change (BitCodec.encode out.1).length ≤ 2 ^ 17 ∧ RootKdfCacheShort out.2
  cases b
  · dsimp only [impl] at hout
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? (fun x => x.1 == dh) with _ | ⟨d, p⟩
    · rw [hfind] at hout
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨rk1, s1⟩, hrk1, ⟨ck1, s2⟩, hck1, _, rfl, rfl⟩ := hout
      have h1 : rk1.length ≤ 32 := by
        change (rk1, s1) ∈ support (sampleBytes32 >>= fun a => pure (a, s)) at hrk1
        simp only [sampleBytes32, support_bind, Set.mem_iUnion, support_map, Set.mem_image,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrk1
        obtain ⟨_, ⟨_, -, rfl⟩, rfl, -⟩ := hrk1
        simp [word256ToBytes]
      have h2 : ck1.length ≤ 32 := by
        change (ck1, s2) ∈ support (sampleBytes32 >>= fun a => pure (a, s1)) at hck1
        simp only [sampleBytes32, support_bind, Set.mem_iUnion, support_map, Set.mem_image,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hck1
        obtain ⟨_, ⟨_, -, rfl⟩, rfl, -⟩ := hck1
        simp [word256ToBytes]
      refine ⟨?_, fun e he => ?_⟩
      · dsimp only
        rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
        dsimp only
        omega
      · rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨h1, h2⟩
        · exact hs e hrest
    · rw [hfind] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hp := hs (d, p) (List.mem_of_find?_eq_some hfind)
      dsimp only at hp
      refine ⟨?_, hs⟩
      dsimp only
      rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
      omega
  · dsimp only [impl] at hout
    simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    have hr := rootCreateChain_byte_lens hP rk dh
    refine ⟨?_, hs⟩
    dsimp only
    rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hr.1, hr.2]
    decide

private theorem natToBits_length_le : ∀ m k, k < 2 ^ m → (natToBits k).length ≤ m
  | 0, k, hk => by
      have : k = 0 := by omega
      subst this; simp [natToBits]
  | m + 1, 0, _ => by simp [natToBits]
  | m + 1, k + 1, hk => by
      rw [natToBits, List.length_cons]
      have hdiv : (k + 1) / 2 < 2 ^ m := by
        rw [Nat.pow_succ] at hk; omega
      have := natToBits_length_le m ((k + 1) / 2) hdiv
      omega

private theorem encode_nat_len_le {m k : ℕ} (hk : k < 2 ^ m) :
    (enc k).length ≤ 2 * m + 2 := by
  change (((natToBits k).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * m + 2
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [List.length_append, hfm]
  have := natToBits_length_le m k hk
  simp; omega

private theorem encode_tag_len_le {k : ℕ} (hk : k < 16) : (enc k).length ≤ 10 :=
  encode_nat_len_le (m := 4) (by omega)

private theorem encode_scalar_list_len_le (xs : List Bytes) (hxs : ∀ x ∈ xs, x.length ≤ 32) :
    (BitCodec.encode xs).length ≤ 290 * xs.length + 1 := by
  refine encode_list_len_le 289 xs fun x hx => ?_
  rw [encode_bytes_len]
  have := hxs x hx
  omega

/-- **Honest `.dhSecretsResp` fits inside `hndlKeyIndAnsBound S b n`:** whenever every returned
X25519 scalar has length `≤ 32` bytes and total active DH key count is at most
`min (min b.q_on b.q_total) S.N_dh`, `.dhSecretsResp` satisfies
`ShortAns (keyIndSpec S) (hndlKeyIndAnsBound S b n)` for every `n`. -/
theorem hndlKeyInd_dhSecretsResp_shortAns (S : Setup) (b : QueryBudget) (n : ℕ)
    (q : KeyIndQuery S) (ikDhSks spkSks opkSks ekSks : List Bytes)
    (hik : ∀ x ∈ ikDhSks, x.length ≤ 32)
    (hspk : ∀ x ∈ spkSks, x.length ≤ 32)
    (hopk : ∀ x ∈ opkSks, x.length ≤ 32)
    (hek : ∀ x ∈ ekSks, x.length ≤ 32)
    (hcnt : ikDhSks.length + spkSks.length + opkSks.length + ekSks.length ≤
      min (min b.q_on b.q_total) S.N_dh) :
    ShortAns (keyIndSpec S) (hndlKeyIndAnsBound S b n) q
      (.dhSecretsResp ikDhSks spkSks opkSks ekSks) := by
  unfold ShortAns
  rw [shortAnsAt_singleOracleSigma_iff]
  change (enc (9 : Nat) ++ enc ikDhSks ++ enc spkSks ++ enc opkSks ++ enc ekSks).length ≤
    hndlKeyIndAnsBound S b n
  have h9 : (enc (9 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
  have h1 := encode_scalar_list_len_le ikDhSks hik
  have h2 := encode_scalar_list_len_le spkSks hspk
  have h3 := encode_scalar_list_len_le opkSks hopk
  have h4 := encode_scalar_list_len_le ekSks hek
  simp only [List.length_append]
  unfold hndlKeyIndAnsBound
  change (enc (9 : Nat)).length + (BitCodec.encode ikDhSks).length + (BitCodec.encode spkSks).length +
    (BitCodec.encode opkSks).length + (BitCodec.encode ekSks).length ≤ _
  omega

/-- **All 11 nominal `KeyIndResponse` constructors** (including `.dhSecretsResp`) satisfy
`ShortAns (keyIndSpec S) (hndlKeyIndAnsBound S b n)` for every `n`. -/
theorem hndlKeyInd_nominal_shortAns (S : Setup) (b : QueryBudget) (n : ℕ)
    (q : KeyIndQuery S) (r : KeyIndResponse)
    (hr : match r with
      | .noneResp | .acceptFreshResp => True
      | .initPrinResp a x | .corrResp a x => a.length ≤ 32 ∧ x.length ≤ 32
      | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
      | .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .initUnfreshResp dk h =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .bundleResp pb =>
          pb.ikB.length ≤ 32 ∧ pb.spkB.length ≤ 32 ∧ pb.spkSig.length ≤ 64 ∧
          (∀ p, pb.opkB? = some p → p.2.length ≤ 32) ∧ pb.pqspkB.length ≤ 1568 ∧
          pb.pqspkSig.length ≤ 64
      | .dhSecretsResp a x c d =>
          (∀ y ∈ a, y.length ≤ 32) ∧ (∀ y ∈ x, y.length ≤ 32) ∧
          (∀ y ∈ c, y.length ≤ 32) ∧ (∀ y ∈ d, y.length ≤ 32) ∧
          a.length + x.length + c.length + d.length ≤ min (min b.q_on b.q_total) S.N_dh) :
    ShortAns (keyIndSpec S) (hndlKeyIndAnsBound S b n) q r := by
  have hopt32 : ∀ o : Option UInt32, (enc o).length ≤ 33 := fun o => by
    rcases o with _ | u
    · simp [enc, BitCodec.encode]
    · change (true :: BitCodec.encode u).length ≤ 33
      simp [encode_uint32_len]
  cases r with
  | dhSecretsResp a x c d =>
      exact hndlKeyInd_dhSecretsResp_shortAns S b n q a x c d hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1
        hr.2.2.2.2
  | noneResp =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h0 : (enc (0 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (0 : Nat)).length ≤ _; omega
  | acceptFreshResp =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h7 : (enc (7 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (7 : Nat)).length ≤ _; omega
  | initPrinResp a x =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h1 : (enc (1 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (1 : Nat) ++ enc a ++ enc x).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h1 ⊢; omega
  | pkResp pk =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h2 : (enc (2 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (2 : Nat) ++ enc pk).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h2 ⊢; omega
  | corrResp a x =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h3 : (enc (3 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (3 : Nat) ++ enc a ++ enc x).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h3 ⊢; omega
  | spkSkResp sk =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h10 : (enc (10 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (10 : Nat) ++ enc sk).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h10 ⊢; omega
  | drKeyResp dk =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h8 : (enc (8 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (8 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h8 ⊢; omega
  | hdrResp h =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h5 : (enc (5 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      have ho := hopt32 h.opkId?
      change (enc (5 : Nat) ++ (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
        enc h.pqspkId ++ enc h.kemCt)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h5 ho ⊢
      omega
  | initUnfreshResp dk h =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      have h6 : (enc (6 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      have ho := hopt32 h.opkId?
      change (enc (6 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey) ++
        (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
          enc h.pqspkId ++ enc h.kemCt)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h6 ho ⊢
      omega
  | bundleResp pb =>
      unfold ShortAns hndlKeyIndAnsBound; rw [shortAnsAt_singleOracleSigma_iff]
      obtain ⟨h1, h2, h3, hopk, h5, h6⟩ := hr
      have hopkB : (enc pb.opkB?).length ≤ 323 := by
        rcases hop : pb.opkB? with _ | ⟨uid, opk⟩
        · simp [enc, BitCodec.encode]
        · have hp := hopk (uid, opk) hop
          dsimp only at hp
          change (true :: (BitCodec.encode uid ++ BitCodec.encode opk)).length ≤ 323
          simp only [List.length_cons, List.length_append, encode_uint32_len, encode_bytes_len]
          omega
      have h4 : (enc (4 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (4 : Nat) ++ (enc pb.ikB ++ enc pb.spkId ++ enc pb.spkB ++ enc pb.spkSig ++
        enc pb.opkB? ++ enc pb.pqspkId ++ enc pb.pqspkB ++ enc pb.pqspkSig)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h4 hopkB ⊢
      omega

/-- **Per-query `ShortAnsAt` for `hndlKeyIndAnsBudget S b n`:** every honest nominal
`KeyIndResponse` emitted by `pqxdhKeyIndImpl1KeyHndl` on query `q` satisfies
`ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) q r` (`.dhSecretsResp` on
`.revealDhSecrets`, bundle/header responses `≤ 17,000 ≤ 2 ^ 15` on `.genSPK`/`.initiate*`, and
lightweight responses `≤ 880 ≤ 2 ^ 10` on all 10 remaining queries). -/
theorem hndlKeyInd_nominal_shortAnsAt (S : Setup) (b : QueryBudget) (n : ℕ)
    (q : KeyIndQuery S) (r : KeyIndResponse)
    (hMatch : match q, r with
      | .revealDhSecrets, .dhSecretsResp _ _ _ _ => True
      | _, .dhSecretsResp _ _ _ _ => False
      | .genSPK _ _, .bundleResp _ => True
      | .initiateOPK _ _ _, .hdrResp _ | .initiateOPK _ _ _, .initUnfreshResp _ _ => True
      | .initiateNoOPK _ _ _, .hdrResp _ | .initiateNoOPK _ _ _, .initUnfreshResp _ _ => True
      | _, .bundleResp _ | _, .hdrResp _ | _, .initUnfreshResp _ _ => False
      | _, _ => True)
    (hr : match r with
      | .noneResp | .acceptFreshResp => True
      | .initPrinResp a x | .corrResp a x => a.length ≤ 32 ∧ x.length ≤ 32
      | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
      | .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .initUnfreshResp dk h =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .bundleResp pb =>
          pb.ikB.length ≤ 32 ∧ pb.spkB.length ≤ 32 ∧ pb.spkSig.length ≤ 64 ∧
          (∀ p, pb.opkB? = some p → p.2.length ≤ 32) ∧ pb.pqspkB.length ≤ 1568 ∧
          pb.pqspkSig.length ≤ 64
      | .dhSecretsResp a x c d =>
          (∀ y ∈ a, y.length ≤ 32) ∧ (∀ y ∈ x, y.length ≤ 32) ∧
          (∀ y ∈ c, y.length ≤ 32) ∧ (∀ y ∈ d, y.length ≤ 32) ∧
          a.length + x.length + c.length + d.length ≤ min (min b.q_on b.q_total) S.N_dh) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b n) q r := by
  have hge1024 : 2 ^ 10 ≤ hndlKeyIndAnsBudget S b n q := by
    cases q <;> (simp only [hndlKeyIndAnsBudget, hndlKeyIndAnsBound]; omega)
  have hopt32 : ∀ o : Option UInt32, (enc o).length ≤ 33 := fun o => by
    rcases o with _ | u
    · simp [enc, BitCodec.encode]
    · change (true :: BitCodec.encode u).length ≤ 33
      simp [encode_uint32_len]
  rw [shortAnsAt_singleOracleSigma_iff]
  cases r with
  | dhSecretsResp a x c d =>
      cases q <;> try exact False.elim hMatch
      have h := hndlKeyInd_dhSecretsResp_shortAns S b n .revealDhSecrets a x c d
        hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
      unfold ShortAns at h; rw [shortAnsAt_singleOracleSigma_iff] at h
      simpa [hndlKeyIndAnsBudget] using h
  | noneResp =>
      have h0 : (enc (0 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (0 : Nat)).length ≤ _; omega
  | acceptFreshResp =>
      have h7 : (enc (7 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (7 : Nat)).length ≤ _; omega
  | initPrinResp a x =>
      have h1 : (enc (1 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (1 : Nat) ++ enc a ++ enc x).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h1 ⊢; omega
  | pkResp pk =>
      have h2 : (enc (2 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (2 : Nat) ++ enc pk).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h2 ⊢; omega
  | corrResp a x =>
      have h3 : (enc (3 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (3 : Nat) ++ enc a ++ enc x).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h3 ⊢; omega
  | spkSkResp sk =>
      have h10 : (enc (10 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (10 : Nat) ++ enc sk).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h10 ⊢; omega
  | drKeyResp dk =>
      have h8 : (enc (8 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (8 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len] at h8 ⊢; omega
  | hdrResp h =>
      have hge15 : 2 ^ 15 ≤ hndlKeyIndAnsBudget S b n q := by
        cases q <;> try exact False.elim hMatch
        all_goals simp [hndlKeyIndAnsBudget]
      have h5 : (enc (5 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      have ho := hopt32 h.opkId?
      change (enc (5 : Nat) ++ (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
        enc h.pqspkId ++ enc h.kemCt)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h5 ho ⊢
      omega
  | initUnfreshResp dk h =>
      have hge15 : 2 ^ 15 ≤ hndlKeyIndAnsBudget S b n q := by
        cases q <;> try exact False.elim hMatch
        all_goals simp [hndlKeyIndAnsBudget]
      have h6 : (enc (6 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      have ho := hopt32 h.opkId?
      change (enc (6 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey) ++
        (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
          enc h.pqspkId ++ enc h.kemCt)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h6 ho ⊢
      omega
  | bundleResp pb =>
      have hge15 : 2 ^ 15 ≤ hndlKeyIndAnsBudget S b n q := by
        cases q <;> try exact False.elim hMatch
        simp [hndlKeyIndAnsBudget]
      obtain ⟨h1, h2, h3, hopk, h5, h6⟩ := hr
      have hopkB : (enc pb.opkB?).length ≤ 323 := by
        rcases hop : pb.opkB? with _ | ⟨uid, opk⟩
        · simp [enc, BitCodec.encode]
        · have hp := hopk (uid, opk) hop
          dsimp only at hp
          change (true :: (BitCodec.encode uid ++ BitCodec.encode opk)).length ≤ 323
          simp only [List.length_cons, List.length_append, encode_uint32_len, encode_bytes_len]
          omega
      have h4 : (enc (4 : Nat)).length ≤ 10 := encode_tag_len_le (by omega)
      change (enc (4 : Nat) ++ (enc pb.ikB ++ enc pb.spkId ++ enc pb.spkB ++ enc pb.spkSig ++
        enc pb.opkB? ++ enc pb.pqspkId ++ enc pb.pqspkB ++ enc pb.pqspkSig)).length ≤ _
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_len] at h4 hopkB ⊢
      omega

/-! ## 5. Concrete `piMin`-Style Sanity Check (`pqxdhHndlKeyIndBoundδ < 1 / 4`), `w = 64` Window,
Hybrid ROM Non-Vacuity, and Freshness Separation -/

/-- Small `piMin`-style multi-user, multi-session setup (`4` principals, `16` PQSPK bundles, `32`
initiator sessions, `128` responder slots). -/
@[expose] def hndlPiMinSetup : Setup where
  N_id          := 4
  N_recv        := 4
  N_opk         := 4
  N_no_opk      := 4
  N_send_opk    := 4
  N_send_no_opk := 4

/-- Small `piMin`-style query budget (`16` online queries, `0` random-oracle queries). -/
@[expose] def hndlPiMinBudget : QueryBudget where
  q_ro     := 0
  q_roRoot := 0
  q_total  := 16
  q_on     := 16

/-- **Concrete `piMin`-style quantitative sanity check (`pqxdhHndlKeyIndBoundδ < 1 / 4`):** under
conservative `≤ 2 ^ -40` bounds on `InSecKemIndCca`, `InSecHkdfPrf`, `InSecKemShCr`, and Kyber
decapsulation failure `δ`, `pqxdhHndlKeyIndBoundδ` evaluates strictly below `1 / 4` (in fact
`< 2 ^ -28`). -/
theorem pqxdhHndlKeyIndBoundδ_lt_quarter (P : Primitives) (δ : ℝ≥0∞) (w T D : ℕ)
    (hCca : InSecKemIndCca P w T D (hndlKemDecQueryBudget hndlPiMinSetup hndlPiMinBudget)
              (primQueryBudget hndlPiMinSetup hndlPiMinBudget) ≤ 1 / (2 : ℝ≥0∞) ^ 40)
    (hPrf : InSecHkdfPrf P w T D (hndlHkdfPrfQueryBudget hndlPiMinSetup hndlPiMinBudget)
              (primQueryBudget hndlPiMinSetup hndlPiMinBudget) ≤ 1 / (2 : ℝ≥0∞) ^ 40)
    (hShCr : InSecKemShCr P w (2 * T) D
              (primQueryBudget hndlPiMinSetup hndlPiMinBudget) ≤ 1 / (2 : ℝ≥0∞) ^ 40)
    (hδ : δ ≤ 1 / (2 : ℝ≥0∞) ^ 40) :
    pqxdhHndlKeyIndBoundδ hndlPiMinSetup P hndlPiMinBudget δ w T D < 1 / 4 := by
  unfold pqxdhHndlKeyIndBoundδ pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive
    kemDecapsFailureTerm activeSpkCount activeSendCount
  have hn1 : min hndlPiMinBudget.q_on hndlPiMinSetup.N_spk_tot = 16 := by decide
  have hn2 : min hndlPiMinBudget.q_on hndlPiMinSetup.N_send_tot = 16 := by decide
  have hn3 : hndlPiMinSetup.N_send_tot = 32 := by decide
  have hn4 : hndlPiMinSetup.N_spk_tot = 16 := by decide
  rw [hn1, hn2, hn3, hn4]
  dsimp only
  have h16 : ((16 : ℕ) : ℝ≥0∞) = 16 := by norm_num
  have h32 : ((32 : ℕ) : ℝ≥0∞) = 32 := by norm_num
  have h240 : ((16 * (16 - 1) : ℕ) : ℝ≥0∞) = 240 := by norm_num
  rw [h16, h32, h240]
  have hMono :
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) *
        InSecKemIndCca P w T D (hndlKemDecQueryBudget hndlPiMinSetup hndlPiMinBudget)
          (primQueryBudget hndlPiMinSetup hndlPiMinBudget) +
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) *
        InSecHkdfPrf P w T D (hndlHkdfPrfQueryBudget hndlPiMinSetup hndlPiMinBudget)
          (primQueryBudget hndlPiMinSetup hndlPiMinBudget) +
      (16 : ℝ≥0∞) * (16 : ℝ≥0∞) *
        InSecKemShCr P w (2 * T) D (primQueryBudget hndlPiMinSetup hndlPiMinBudget) +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
      2 * (32 : ℝ≥0∞) * (16 : ℝ≥0∞) * δ ≤
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
      2 * (32 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) := by
    gcongr
  refine lt_of_le_of_lt hMono ?_
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2neTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hPow256 : (2 : ℝ≥0∞) ^ 256 = (2 : ℝ≥0∞) ^ 216 * (2 : ℝ≥0∞) ^ 40 := by rw [← pow_add]
  have hPow251 : (2 : ℝ≥0∞) ^ 251 = (2 : ℝ≥0∞) ^ 211 * (2 : ℝ≥0∞) ^ 40 := by rw [← pow_add]
  have hPow40 : (2 : ℝ≥0∞) ^ 40 = (2 : ℝ≥0∞) ^ 38 * (2 : ℝ≥0∞) ^ 2 := by rw [← pow_add]
  have hColl1 : (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
    rw [ENNReal.div_le_iff (ENNReal.pow_ne_zero h2ne0 256) (ENNReal.pow_ne_top h2neTop)]
    calc (240 : ℝ≥0∞)
        ≤ (2 : ℝ≥0∞) ^ 8 := by norm_num
      _ ≤ (2 : ℝ≥0∞) ^ 216 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = 1 / (2 : ℝ≥0∞) ^ 40 * (2 : ℝ≥0∞) ^ 256 := by
          rw [mul_comm, mul_one_div, hPow256,
            ENNReal.mul_div_cancel_right (ENNReal.pow_ne_zero h2ne0 40) (ENNReal.pow_ne_top h2neTop)]
  have hColl2 : (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
    rw [ENNReal.div_le_iff (ENNReal.pow_ne_zero h2ne0 251) (ENNReal.pow_ne_top h2neTop)]
    calc (240 : ℝ≥0∞)
        ≤ (2 : ℝ≥0∞) ^ 8 := by norm_num
      _ ≤ (2 : ℝ≥0∞) ^ 211 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = 1 / (2 : ℝ≥0∞) ^ 40 * (2 : ℝ≥0∞) ^ 251 := by
          rw [mul_comm, mul_one_div, hPow251,
            ENNReal.mul_div_cancel_right (ENNReal.pow_ne_zero h2ne0 40) (ENNReal.pow_ne_top h2neTop)]
  have hSumLe :
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
      2 * (32 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) ≤
      (2306 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) := by
    have hStep :
        2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        (240 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        2 * (32 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) ≤
        2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        2 * (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        (16 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) +
        1 / (2 : ℝ≥0∞) ^ 40 +
        1 / (2 : ℝ≥0∞) ^ 40 +
        2 * (32 : ℝ≥0∞) * (16 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 40) := by gcongr
    refine hStep.trans_eq ?_
    ring
  refine lt_of_le_of_lt hSumLe ?_
  rw [mul_one_div, ENNReal.div_lt_iff (Or.inl (ENNReal.pow_ne_zero h2ne0 40))
    (Or.inl (ENNReal.pow_ne_top h2neTop))]
  have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 := by norm_num
  calc (2306 : ℝ≥0∞)
      < (2 : ℝ≥0∞) ^ 12 := by norm_num
    _ ≤ (2 : ℝ≥0∞) ^ 38 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ = 1 / 4 * (2 : ℝ≥0∞) ^ 40 := by
        rw [mul_comm, mul_one_div, hPow40, h4,
          ENNReal.mul_div_cancel_right (ENNReal.pow_ne_zero h2ne0 2) (ENNReal.pow_ne_top h2neTop)]

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- **Concrete `w = 64` Satisfiability Witness for `PqxdhHndlKeyIndAbstractδ`:** at `w = 64`,
`n = 2 ^ 16`, `T_A = 1024`, `D_A = 1024`, `S = hndlPiMinSetup`, `b = hndlPiMinBudget`, every
side condition of `PqxdhHndlKeyIndAbstractδ` (`RAMWordWindow 64`, `SetupFits32`, wire bounds,
`Fits 64 D_A`, and `RAMWidthOK 64 (16 * pqxdhAddrBudget S b T_A nIO) nIO`) holds simultaneously. -/
theorem w64_hndl_headline_window_nonempty :
    let n := 2 ^ 16
    let nIO := hndlKeyIndIOBound hndlPiMinSetup hndlPiMinBudget n
    RAMWordWindow 64 ∧
    SetupFits32 hndlPiMinSetup ∧
    ramWireMin ≤ n ∧ n ≤ ramWireMax ∧
    Fits 64 1024 ∧
    RAMWidthOK 64 (16 * pqxdhAddrBudget hndlPiMinSetup hndlPiMinBudget 1024 nIO) nIO := by
  dsimp only [RAMWordWindow, SetupFits32, hndlPiMinSetup]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact ramWidthOK_of_mul_lt_pow (by decide)

/-- High-offline-query budget (`q_ro = q_roRoot = 2 ^ 80`, `q_on = 2 ^ 14`, `q_total = 2 ^ 81 + 2 ^ 14`)
for testing HNDL `pqxdhAddrBudget` inside `RAMWordWindow`. -/
@[expose] def hndlQro80Budget : QueryBudget where
  q_ro     := 2 ^ 80
  q_roRoot := 2 ^ 80
  q_total  := 2 ^ 81 + 2 ^ 14
  q_on     := 2 ^ 14

/-- **Split-Aware `q_ro = 2 ^ 80` Satisfiability Witness for `PqxdhHndlKeyIndAbstractδ`:**
at `q_ro = q_roRoot = 2 ^ 80`, `q_on = 2 ^ 14`, `n = 2 ^ 20`, `T_A = 2 ^ 80`, `D_A = 2 ^ 20`, every
word width `160 ≤ w ≤ 192` inside `RAMWordWindow` simultaneously satisfies all side conditions of
`PqxdhHndlKeyIndAbstractδ`. -/
theorem qro80_hndl_headline_window_nonempty (w : ℕ) (hwLo : 160 ≤ w) (hwHi : w ≤ 192) :
    let n := 2 ^ 20
    let nIO := hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget n
    RAMWordWindow w ∧
    SetupFits32 hndlPiMinSetup ∧
    ramWireMin ≤ n ∧ n ≤ ramWireMax ∧
    Fits w (2 ^ 20) ∧
    RAMWidthOK w (16 * pqxdhAddrBudget hndlPiMinSetup hndlQro80Budget (2 ^ 80) nIO) nIO := by
  have hPow160 : (2 : ℕ) ^ 160 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwLo
  have hlogLe : ∀ {x k : ℕ}, x < 2 ^ (k + 1) → Nat.log 2 x ≤ k := fun {x k} h => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hx h)
  have hS_dh : hndlPiMinSetup.N_dh = 116 := rfl
  have hS_sess : hndlPiMinSetup.N_sess_tot = 160 := rfl
  have hIOEq : hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20) ≤ 2 ^ 21 := by
    unfold hndlKeyIndIOBound hndlKeyIndAnsBound
    rw [hS_dh]
    dsimp only [hndlQro80Budget]
    norm_num
  have hSplit : SignalPqxdh.Security.stepCostBudgetSplitRAM hndlPiMinSetup hndlQro80Budget
      (hndlQro80Budget.q_ro + hndlQro80Budget.q_roRoot) ≤ 2 ^ 110 := by
    unfold SignalPqxdh.Security.stepCostBudgetSplitRAM
    rw [hS_dh, hS_sess]
    dsimp only [hndlQro80Budget]
    have hAuthW : (SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
    rw [hAuthW]
    have hlog1 : Nat.log 2 116 ≤ 10 := hlogLe (by norm_num)
    have hlog2 : Nat.log 2 160 ≤ 10 := hlogLe (by norm_num)
    have hm1 : min (2 ^ 14) (2 ^ 81 + 2 ^ 14) = 2 ^ 14 := by norm_num
    have hm2 : min (2 ^ 80 + 2 ^ 80) (2 ^ 81 + 2 ^ 14) = 2 ^ 81 := by norm_num
    rw [hm1, hm2]
    have hlog4 : Nat.log 2 (2 ^ 81 + 2 * 2 ^ 14 + 1) ≤ 82 := hlogLe (by norm_num)
    have hA := Nat.mul_le_mul_left (2 ^ 10 * (2 ^ 14 + 2 ^ 81 + 1))
      (show Nat.log 2 116 + Nat.log 2 160 ≤ 20 by linarith)
    have hC := Nat.mul_le_mul_left (2 ^ 13 * (2 ^ 81 + 2 ^ 14))
      (show Nat.log 2 (2 ^ 81 + 2 * 2 ^ 14 + 1) + 1 + 4 ≤ 87 by linarith)
    norm_num at hA hC ⊢
    linarith
  have hAddrLe : pqxdhAddrBudget hndlPiMinSetup hndlQro80Budget (2 ^ 80)
      (hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20)) ≤ 2 ^ 134 := by
    unfold pqxdhAddrBudget SignalPqxdh.Security.Abstract.pqxdhTimeH
    dsimp only
    have hc : min (SignalPqxdh.Security.stepCostBudgetRAM hndlPiMinSetup hndlQro80Budget)
        (SignalPqxdh.Security.stepCostBudgetSplitRAM hndlPiMinSetup hndlQro80Budget
          (hndlQro80Budget.q_ro + hndlQro80Budget.q_roRoot)) ≤ 2 ^ 110 :=
      le_trans (Nat.min_le_right _ _) hSplit
    have hQ : hndlQro80Budget.q_total = 2 ^ 81 + 2 ^ 14 := rfl
    have hIOmul : (hndlQro80Budget.q_total + 1) *
        (hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20) + 1) ≤
        (2 ^ 81 + 2 ^ 14 + 1) * (2 ^ 21 + 1) := by
      rw [hQ]
      exact Nat.mul_le_mul le_rfl (by omega)
    have hCMul : min (SignalPqxdh.Security.stepCostBudgetRAM hndlPiMinSetup hndlQro80Budget)
        (SignalPqxdh.Security.stepCostBudgetSplitRAM hndlPiMinSetup hndlQro80Budget
          (hndlQro80Budget.q_ro + hndlQro80Budget.q_roRoot)) *
        (hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20) + 64) ≤
        2 ^ 110 * (2 ^ 21 + 64) := Nat.mul_le_mul hc (by omega)
    unfold MainSecurity.ramTime MainSecurity.ramTimeK MainSecurity.ramQueryIOK MainSecurity.ramTime0
      MainSecurity.linkOverhead
    linarith
  refine ⟨⟨by omega, hwHi⟩, by dsimp only [SetupFits32, hndlPiMinSetup]; decide, by decide, by decide,
    by unfold Fits; exact lt_of_lt_of_le (by norm_num : (2 : ℕ) ^ 20 < 2 ^ 160) hPow160, ?_⟩
  refine ramWidthOK_of_mul_lt_pow ?_
  have h1 : (16 * pqxdhAddrBudget hndlPiMinSetup hndlQro80Budget (2 ^ 80)
        (hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20)) +
      hndlKeyIndIOBound hndlPiMinSetup hndlQro80Budget (2 ^ 20) + 1) * (w + 1) ≤
      (16 * 2 ^ 134 + 2 ^ 21 + 1) * 193 :=
    Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by norm_num : (16 * 2 ^ 134 + 2 ^ 21 + 1) * 193 < 2 ^ 160) hPow160)

/-- Unconditional non-vacuity of `KeyIndHybridRoSoundAt` at `ε_ro = 1`. -/
theorem keyIndHybridRoSoundAt_one (S : Setup) (P : Primitives) (w n T D : ℕ) (b : QueryBudget) :
    KeyIndHybridRoSoundAt S P w n T D b 1 := by
  intro B _
  calc KeyInd1KeyHybrid S P B.1
      ≤ 1 := evalDist_boolBias_le_one _
    _ ≤ KeyInd1KeyHybridRo S P B.1 + 1 := le_add_self

private def keyIndStatelessImpl (S : Setup) (P : Primitives) :
    QueryImpl (unifSpec + keyIndSpec S) ProbComp
  | .inl u => query (spec := unifSpec) u
  | .inr (.roQuery secrets) => pure (.drKeyResp (P.hkdfDerive96 secrets))
  | .inr _ => pure .noneResp

private theorem simulateQ_keyIndReal_of_q_on_zero {S : Setup} (P : Primitives) {α : Type}
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (hQ : IsQueryBoundP oa SignalPqxdh.isKeyIndOnlineQuery 0) (st : SignalPqxdh.KeyIndState S) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (SignalPqxdh.KeyIndState S) ProbComp) + pqxdhKeyIndImpl1KeyReal S P) oa).run st =
      (simulateQ (keyIndStatelessImpl S P) oa) >>= fun a => pure (a, st) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q k ih =>
    rcases q with u | kq
    · have hQ' : ∀ r, IsQueryBoundP (k r) SignalPqxdh.isKeyIndOnlineQuery 0 := by
        simpa [SignalPqxdh.isKeyIndOnlineQuery] using hQ
      simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_liftM,
        bind_assoc, pure_bind, keyIndStatelessImpl]
      exact bind_congr fun r => ih r (hQ' r) st
    · cases kq with
      | roQuery secrets =>
        have hQ' : ∀ r, IsQueryBoundP (k r) SignalPqxdh.isKeyIndOnlineQuery 0 := by
          simpa [SignalPqxdh.isKeyIndOnlineQuery] using hQ
        simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply,
          pqxdhKeyIndImpl1KeyReal, SignalPqxdh.evalHkdfOrRo, StateT.run_bind, StateT.run_get,
          StateT.run_liftM, StateT.run_set, StateT.run_pure, pure_bind, keyIndStatelessImpl]
        exact ih _ (hQ' _) st
      | _ =>
        simp [SignalPqxdh.isKeyIndOnlineQuery] at hQ

private theorem boolBias_uniformBool_beq_const (m : ProbComp Bool) :
    𝒟[do let secb ← ($ᵗ Bool : ProbComp Bool)
         let b' ← m
         pure (b' == secb)].boolBias = 0 := by
  have hSwap :
      𝒟[do let secb ← ($ᵗ Bool : ProbComp Bool); let b' ← m; pure (b' == secb)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] := by
    have h1 := OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) m
      (fun secb b' => (pure (b' == secb) : ProbComp Bool))
    have h2 :
        (do let b' ← m; let secb ← ($ᵗ Bool : ProbComp Bool); pure (b' == secb)) =ᵈ
        (do let _ ← m; ($ᵗ Bool : ProbComp Bool)) := by
      refine EvalDistEq.bind_right m fun b' => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_def, Bool.beq_comm] using
        Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq b'
    have h3 : 𝒟[do let _ ← m; ($ᵗ Bool : ProbComp Bool)] = 𝒟[($ᵗ Bool : ProbComp Bool)] :=
      OracleComp.evalDist_bind_const m ($ᵗ Bool : ProbComp Bool)
    exact h1.trans (h2.evalDist_eq.trans h3)
  rw [hSwap]
  exact Computational.Proofs.GameHop.Advantage.boolBias_uniformBool

/-- Genuinely realizable `ε_ro = 0` non-vacuity witness for `KeyIndHybridRoSoundAt`: whenever
`b.q_on = 0` (the adversary makes zero online handshake queries, only uniform coins and `.roQuery`
calls), `pqxdhKeyIndImpl1KeyReal` never touches `secb` and leaves `sessions`/`respSessions` empty,
so `KeyInd1KeyHybrid S P B.1 = 0 ≤ KeyInd1KeyHybridRo S P B.1 + 0` with zero vacuous hypotheses. -/
theorem keyIndHybridRoSoundAt_zero_of_q_on_zero (S : Setup) (P : Primitives) (w n T D : ℕ)
    {b : QueryBudget} (hq : b.q_on = 0) :
    KeyIndHybridRoSoundAt S P w n T D b 0 := by
  intro B _
  have hQ0 : IsQueryBoundP B.1.run SignalPqxdh.isKeyIndOnlineQuery 0 := by
    simpa [hq] using B.2.2.2.2.2
  have hExp : pqxdhKeyInd1KeyHybridExp S P B.1 =
      (do let secb ← ($ᵗ Bool : ProbComp Bool)
          let b' ← simulateQ (keyIndStatelessImpl S P) B.1.run
          pure (b' == secb)) := by
    unfold pqxdhKeyInd1KeyHybridExp pqxdhKeyInd1KeyHybridExpForHandshake
    refine bind_congr fun secb => ?_
    dsimp only
    rw [simulateQ_keyIndReal_of_q_on_zero P B.1.run hQ0 (SignalPqxdh.KeyIndState.empty S secb)]
    simp [SignalPqxdh.KeyIndState.empty]
  have hZero : KeyInd1KeyHybrid S P B.1 = 0 := by
    unfold KeyInd1KeyHybrid
    rw [hExp]
    exact boolBias_uniformBool_beq_const _
  rw [hZero, add_zero]
  exact bot_le

/-- Trivial `Primitives` instance used only for the `decide` freshness-separation witness below. -/
@[expose] def dummyPrims : Primitives where
  x25519 _ _ := []
  x25519Base _ := []
  isCanonical _ := true
  sigPkGen _ := []
  sigSign _ _ _ := []
  sigVerify _ _ _ := true
  sha512 _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  scalarFromBytesModOrder _ := []
  scalarFromWide _ := []
  montToEd _ _ := none
  isTorsionFree _ := true
  edNeg p := p
  doubleScalarMulBasepoint _ p _ := p
  compress _ := []
  kemKeyGen _ := ([], [])
  kemEncaps _ _ := none
  kemDecaps _ _ := none
  hkdfDerive96 _ := ⟨[], [], []⟩
  rootCreateChain _ _ := ([], [])
  chainKdfSeed _ := []
  chainKdfNext _ := []
  spqrInitSend _ _ := none
  spqrInitRecv _ _ := none
  deriveMsgKeys _ _ := ⟨[], [], []⟩
  aeadEnc _ _ _ := []
  aeadDec _ _ _ := none
  pow8 bs := bs
  isValidDhTriple _ _ _ := false
  sha256Compress _ _ := []
  sha512Compress _ _ := []
  aesEncBlock _ _ := []
  aesDecBlock _ _ := []

/-- **Freshness separation sanity witness:** in the HNDL regime (`useRo = false`), an initiator
session with `s.fresh = true` and `s.pqspkHonest = true` stays fresh even when all DH keys are
compromised (`principals = []`, `spkHonest = false`, `opkHonest = false`); an initiator session
with `s.pqspkHonest = false` is unfresh in HNDL even when `spkHonest = true` and `opkHonest = true`;
an unpartnered responder session is unfresh in HNDL; and a partnered responder session whose
partner satisfies HNDL freshness is fresh. -/
theorem hndl_freshness_separation_witness :
    let sidInit : SessionId hndlPiMinSetup := .sendNoOPK ⟨0, by decide⟩ ⟨0, by decide⟩
    let sidResp : SessionId hndlPiMinSetup := .recvNoOPK ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    let hdr : HandshakeHdr :=
      { ikAPk := [1], ekAPk := [2], spkId := 0, opkId? := none, pqspkId := 0, kemCt := [3] }
    let dk : DRKey := ⟨[], [], []⟩
    let pqOnlySess : KeyIndInitiatorEntry hndlPiMinSetup :=
      { sid := sidInit, honestPeer := some 1, peerIkPk := [4], peerSpkPk := [5],
        peerOpkPk? := none, peerPqspkPk := [6], spkHonest := false, opkHonest := false,
        pqspkHonest := true, ekASk := [7], fresh := true, drKeyReal := dk, drKeyRand := dk,
        hdr := hdr, tested := true }
    let dhOnlySess : KeyIndInitiatorEntry hndlPiMinSetup :=
      { pqOnlySess with spkHonest := true, opkHonest := true, pqspkHonest := false }
    let partnerResp : KeyIndRespEntry hndlPiMinSetup :=
      { sid := sidResp, respIkPk := [4], spkPk := [5], opkPk? := none, pqspkPk := [6],
        hdr := hdr, senderHonest := true, drKeyReal := dk, drKeyRand := dk, tested := true }
    isKeyIndInitStillFresh dummyPrims false [] [] [] pqOnlySess = true ∧
    isKeyIndInitStillFresh dummyPrims true [] [] [] pqOnlySess = false ∧
    isKeyIndInitStillFresh dummyPrims false [] [] [] dhOnlySess = false ∧
    isKeyIndInitStillFresh dummyPrims true [] [] [] dhOnlySess = true ∧
    isKeyIndRespStillFresh dummyPrims false [] [] [] partnerResp = false ∧
    isKeyIndRespStillFresh dummyPrims false [] [] [pqOnlySess] partnerResp = true := by
  decide

/-- Concrete 4-query online HNDL `KeyInd` query list at `hndlPiMinSetup`. -/
def w64HndlFourQueries : List (keyIndSpec hndlPiMinSetup).Domain :=
  [.initPrin ⟨0, by decide⟩,
   .corruptIK ⟨0, by decide⟩,
   .initPrin ⟨1, by decide⟩,
   .corruptIK ⟨1, by decide⟩]

private theorem enc_hndl_init0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.encode (KeyIndQuery.initPrin ⟨0, h0⟩ : KeyIndQuery S) = [false, false, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_hndl_init0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [false, false, false, false] =
      some (.initPrin ⟨0, h0⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h0]

private theorem enc_hndl_corr0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.encode (KeyIndQuery.corruptIK ⟨0, h0⟩ : KeyIndQuery S) =
      [true, true, false, false, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_hndl_corr0 (S : Setup) (h0 : 0 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [true, true, false, false, false, false] =
      some (.corruptIK ⟨0, h0⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h0]

private theorem enc_hndl_init1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.encode (KeyIndQuery.initPrin ⟨1, h1⟩ : KeyIndQuery S) =
      [false, false, true, true, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_hndl_init1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [false, false, true, true, false, false] =
      some (.initPrin ⟨1, h1⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h1]

private theorem enc_hndl_corr1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.encode (KeyIndQuery.corruptIK ⟨1, h1⟩ : KeyIndQuery S) =
      [true, true, false, false, true, true, false, false] := by
  simp [BitCodec.encode, enc, natToBits]

private theorem dec_hndl_corr1 (S : Setup) (h1 : 1 < S.N_id) :
    BitCodec.decode (α := KeyIndQuery S) [true, true, false, false, true, true, false, false] =
      some (.corruptIK ⟨1, h1⟩, []) := by
  simp [BitCodec.decode, dec, instBitCodecNat.decodeFramedBits, bitsToNat, h1]

/-- **4-query HNDL non-vacuity witness at `w = 64, T_A = 1024, D_A = 1024, n = 2 ^ 16`:**
under per-query `hndlKeyIndAnsBudget hndlPiMinSetup hndlPiMinBudget (2 ^ 16)`, a genuine 4-query
online HNDL adversary (`¬ IsQueryBoundP _ _ 3`, actual step count `95 ≤ 1024`) is admitted directly
by `GameAdvRAMWithinBudget` (and hence `InSecKeyInd1KeyHndl`). -/
theorem w64_hndl_fourQuery_smallT :
    ∃ oa : OracleComp (unifSpec + keyIndSpec hndlPiMinSetup) Bool,
      ¬ IsQueryBoundP oa (fun q => q matches .inr _) 3 ∧
      GameAdvRAMWithinBudget (keyIndSpec hndlPiMinSetup) 64 (2 ^ 16)
        (hndlKeyIndAnsBudget hndlPiMinSetup hndlPiMinBudget (2 ^ 16)) 1024 4 1024 oa := by
  have he0 := enc_hndl_init0 hndlPiMinSetup (by decide)
  have hd0 := dec_hndl_init0 hndlPiMinSetup (by decide)
  have he1 := enc_hndl_corr0 hndlPiMinSetup (by decide)
  have hd1 := dec_hndl_corr0 hndlPiMinSetup (by decide)
  have he2 := enc_hndl_init1 hndlPiMinSetup (by decide)
  have hd2 := dec_hndl_init1 hndlPiMinSetup (by decide)
  have he3 := enc_hndl_corr1 hndlPiMinSetup (by decide)
  have hd3 := dec_hndl_corr1 hndlPiMinSetup (by decide)
  have hMap : w64HndlFourQueries.map BitCodec.encode =
      [[false, false, false, false],
       [true, true, false, false, false, false],
       [false, false, true, true, false, false],
       [true, true, false, false, true, true, false, false]] := by
    simp [w64HndlFourQueries, he0, he1, he2, he3]
  refine ⟨Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.seqQueriesComp
      (keyIndSpec hndlPiMinSetup) w64HndlFourQueries,
    by
      intro hB
      refine Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.not_isQueryBoundP_seqQueriesComp_lt
        (keyIndSpec hndlPiMinSetup) w64HndlFourQueries
        (by intro q hq; simp only [w64HndlFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨.noneResp⟩)
        3 (by decide) ?_
      convert hB using 1
      funext q; cases q <;> rfl,
    Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.gameAdvRAMWithinAt_seqQueries
      (keyIndSpec hndlPiMinSetup)
      (hndlKeyIndAnsBudget hndlPiMinSetup hndlPiMinBudget (2 ^ 16))
      w64HndlFourQueries (by decide) le_rfl ?_ ?_ (by decide)
      (by rw [hMap]
          exact Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.ramProgramBits_pMultiQuery_le
            _ (by decide) (by decide))⟩
  · intro q hq
    simp only [w64HndlFourQueries, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [he0, hd0]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he1, hd1]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he2, hd2]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
    · rw [he3, hd3]; refine ⟨by decide, by decide, by decide, rfl, by decide⟩
  · simp only [w64HndlFourQueries, List.map_cons, List.map_nil, he0, he1, he2, he3]
    decide

end Computational.Proofs.Hndl.Spec.NonVacuityWitness
