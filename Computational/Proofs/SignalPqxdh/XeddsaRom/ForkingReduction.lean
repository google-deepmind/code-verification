/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim -- proof-setup: allow-public-import
public import VCVio.CryptoFoundations.ReplayForkCost
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import Mathlib.Algebra.Field.ZMod

/-!
# Forking-lemma reduction from `GapSigEufCmaRo` to standalone `GapDH`

**Checked by Lean.** Reduces XEdDSA EUF-CMA unforgeability in the SHA-512 random-oracle model with
an X25519 decisional Diffie-Hellman oracle (`GapSigEufCmaRo`) to standalone `GapDH` via conditional
challenge-digest lifting (`xeddsaModLoss`), 2-special soundness with clamped `±a` scalar recovery,
and a replay-forking reduction (`GapSigEufCmaRoBoundQuad` and `GapSigEufCmaRoBound`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.ForkingReduction

open OracleComp OracleSpec
open scoped MeasureTheory ENNReal OracleSpec.PrimitiveQuery
open MeasureTheory (
  Measure lintegral_mono lintegral_add_right lintegral_const lintegral_const_mul measure_ne_top
)
open ProbabilityTheory (uniformOn_univ_prod map_uniformOn_univ_of_bijective)
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec PrimBaseSpec primImpl primBaseImpl isPrimQuery
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec sigAndDdhSpec
  GapDhAdv gapDhExp GapDH WellFormedPrimitivesδ onCurveKey
  clampScalar25519 fitBytesRef fitBytesRef_length scalarIsInRange
  word256ToBytes sampleBytes32 sampleScalar32 sampleRandom64
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (
  l25519 l25519_pos l25519_lt_two_pow_253
  natOfBytesLE bytesOfNatLE bytesOfNatLE_length natOfBytesLE_bytesOfNatLE
  encodeScalarBytes decodeScalarBytes encodeScalarBytes_length decodeScalarBytes_encodeScalarBytes
  xeddsaHashPrefix xeddsaHashPrefix_length clearSignBit32 clearSignBit32_length
  scalarIsInRange_clearSignBit32_xeddsaHashPrefix append_ne_xeddsaHashPrefix_append
  clampedScalarZMod recoverClampedScalar recoverClampedScalar_length recoverClampedScalar_spec
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  edDummy edBaseMul
  sha512RoSpec sha512RoBaseImpl Sha512RoComp sha512RoImpl
  xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl primBaseRoImpl
  XeddsaRomOracleSpec isRomPrimQuery isRomPrimVerifyQuery isRomPrimSigSignQuery
  isRomDirectRoQuery isRomSigChalQuery isRomDdhChalQuery
  GapSigEufCmaRoAdv gapSigEufCmaRoExp GapSigEufCmaRo
  XeddsaCurveWitness XeddsaCurveLaws
  wideRem deltaWide xeddsaChalBudget xeddsaSimLoss xeddsaModLoss
  GapSigEufCmaRoBoundQuad GapSigEufCmaRoBound
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim (
  xeddsaSimSign gapSigEufCmaSimExpOnPk gapSigEufCmaSimExpAt gapSigEufCmaSimExp
  gapSigEufCmaRo_le_sim
)

/-! ## Shared `unifSpec` lift helpers -/

private theorem simulateQ_comp_ofLift_unif {ι α : Type} {spec : OracleSpec ι}
    [MonadLiftT (OracleQuery unifSpec) (OracleComp spec)] (impl : QueryImpl spec ProbComp)
    (h : ∀ n, simulateQ impl (QueryImpl.ofLift unifSpec (OracleComp spec) n) = liftM (unifSpec.query n))
    (oa : ProbComp α) :
    simulateQ impl (simulateQ (QueryImpl.ofLift unifSpec (OracleComp spec)) oa) = oa := by
  rw [← QueryImpl.simulateQ_compose]
  have hid : impl ∘ₛ QueryImpl.ofLift unifSpec (OracleComp spec) = QueryImpl.id' unifSpec := by
    funext n
    rw [QueryImpl.apply_compose]
    exact h n
  rw [hid, simulateQ_id']

private theorem isQueryBoundP_ofLift_unif {ι α : Type} {spec : OracleSpec ι}
    [MonadLiftT (OracleQuery unifSpec) (OracleComp spec)] (oa : ProbComp α) (pred : ι → Prop) [DecidablePred pred]
    (hpred : ∀ n, OracleComp.IsQueryBoundP (QueryImpl.ofLift unifSpec (OracleComp spec) n) pred 0) :
    OracleComp.IsQueryBoundP (simulateQ (QueryImpl.ofLift unifSpec (OracleComp spec)) oa) pred 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind n _ ih =>
    rw [simulateQ_query_bind]
    exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hpred n) fun u _ => ih u).mono (by omega)

/-! ## Real-algebra bounds for the forking inequality -/

theorem quad_le_of_le_of_nonneg_rhs {x y Q c B : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hy : y * (y / Q - c) ≤ B) : x * (x / Q - c) ≤ B := by
  by_cases hneg : x / Q - c ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hx hneg).trans hB
  · push Not at hneg
    exact (mul_le_mul hxy
        (by have := div_le_div_of_nonneg_right hxy hQ.le; linarith) hneg.le (hx.trans hxy)).trans hy

theorem quad_to_sqrt_bound {eps' Q L G : ℝ}
    (_heps : 0 ≤ eps') (hQ : 0 < Q) (hL : 0 < L) (hG : 0 ≤ G)
    (hquad : eps' * (eps' / Q - 1 / L) ≤ 2 * G) :
    eps' ≤ Real.sqrt (2 * Q * G) + Q / L := by
  have hQne : Q ≠ 0 := ne_of_gt hQ
  have h1 := mul_le_mul_of_nonneg_left hquad hQ.le
  have h2 : Q * (eps' * (eps' / Q - 1 / L)) = eps' * (eps' - Q / L) := by
    calc Q * (eps' * (eps' / Q - 1 / L)) = eps' * (Q * (eps' / Q) - Q * (1 / L)) := by ring
      _ = eps' * (eps' - Q / L) := by rw [mul_div_cancel₀ eps' hQne, mul_one_div]
  have hR_sq : Real.sqrt (2 * Q * G) ^ 2 = 2 * Q * G := Real.sq_sqrt (by positivity)
  have h3 : eps' * (eps' - Q / L) ≤ Real.sqrt (2 * Q * G) ^ 2 := by linarith
  by_contra hlt; push Not at hlt
  have hR_nn : 0 ≤ Real.sqrt (2 * Q * G) := Real.sqrt_nonneg _
  have hQL_nn : 0 ≤ Q / L := div_nonneg hQ.le hL.le
  nlinarith

/-- Derives the closed-form square-root bound `GapSigEufCmaRoBound` from `GapSigEufCmaRoBoundQuad`. -/
theorem gapSigEufCmaRoBound_of_quad (hQuad : GapSigEufCmaRoBoundQuad) : GapSigEufCmaRoBound := by
  intro P hWF hCurve A hA
  obtain ⟨B₂, hB₂_bound, hB₂_ddh, hB₂_prim, hB₂_quad⟩ := hQuad P hWF hCurve A hA
  refine ⟨B₂, hB₂_bound, hB₂_ddh, hB₂_prim, ?_⟩
  set q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  have hsqrt := quad_to_sqrt_bound (le_max_left _ _) (by positivity) (Nat.cast_pos.mpr l25519_pos)
    ENNReal.toReal_nonneg hB₂_quad
  change _ ≤ Real.sqrt (2 * ((q_H : ℝ) + 1) * GapDH P P.isValidDhTriple P.pow8 B₂) +
      ((q_H : ℝ) + 1) / (l25519 : ℝ) at hsqrt
  have := le_max_right (0 : ℝ) (GapSigEufCmaRo P P.isValidDhTriple A - xeddsaSimLoss A.q_sig q_H - xeddsaModLoss
      q_H)
  linarith

/-! ## Conditional 64-byte preimage sampler and `deltaWide` TV bound -/

def wideQuot : ℕ := 2 ^ 512 / l25519

theorem wideQuot_pos : 0 < wideQuot :=
  Nat.div_pos (le_of_lt (lt_trans l25519_lt_two_pow_253 (Nat.pow_lt_pow_right (by decide) (by decide)))) l25519_pos

theorem wideRem_lt_l25519 : wideRem < l25519 := Nat.mod_lt _ l25519_pos
theorem two_pow_512_eq : l25519 * wideQuot + wideRem = 2 ^ 512 := Nat.div_add_mod (2 ^ 512) l25519

instance instNeZeroWideQuot : NeZero wideQuot := ⟨Nat.ne_of_gt wideQuot_pos⟩
instance instNeZeroTwoPow512 : NeZero (2 ^ 512) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩

theorem add_mul_lt_two_pow_512_of_lt_wideRem {r q : ℕ} (hr : r < wideRem) (hq : q < wideQuot + 1) :
    r + l25519 * q < 2 ^ 512 := by
  have := Nat.mul_le_mul_left l25519 (Nat.lt_succ_iff.mp hq)
  have := two_pow_512_eq
  omega

theorem add_mul_lt_two_pow_512_of_ge_wideRem {r q : ℕ} (hr : r < l25519) (hq : q < wideQuot) :
    r + l25519 * q < 2 ^ 512 := by
  have := Nat.mul_le_mul_left l25519 (show q + 1 ≤ wideQuot from hq)
  have : l25519 * (q + 1) = l25519 * q + l25519 := by ring
  have := two_pow_512_eq
  omega

@[expose] def liftChalFin (h : ZMod l25519) : ProbComp (Fin (2 ^ 512)) :=
  if hlt : h.val < wideRem then
    (fun q : Fin (wideQuot + 1) =>
      ⟨h.val + l25519 * q.val, add_mul_lt_two_pow_512_of_lt_wideRem hlt q.isLt⟩) <$>
      ($ᵗ (Fin (wideQuot + 1)))
  else
    (fun q : Fin wideQuot =>
      ⟨h.val + l25519 * q.val, add_mul_lt_two_pow_512_of_ge_wideRem h.val_lt q.isLt⟩) <$>
      ($ᵗ (Fin wideQuot))

/-- Conditional uniform 64-byte little-endian preimage sampler lifting `h : ZMod l25519` into `Bytes`. -/
@[expose] def liftChalTo64 (h : ZMod l25519) : ProbComp Bytes :=
  (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftChalFin h

theorem liftChalFin_mod_eq {h : ZMod l25519} {k : Fin (2 ^ 512)} (hk : k ∈ support (liftChalFin h)) :
    (k.val : ZMod l25519) = h := by
  unfold liftChalFin at hk; split_ifs at hk <;> (rw [support_map] at hk; obtain ⟨_, _, rfl⟩ := hk; simp)

theorem liftChalTo64_length {h : ZMod l25519} {w : Bytes} (hw : w ∈ support (liftChalTo64 h)) :
    w.length = 64 := by
  rw [liftChalTo64, support_map] at hw
  obtain ⟨k, _, rfl⟩ := hw
  exact bytesOfNatLE_length 64 k.val

theorem decodeScalarBytes_fit64_liftChalTo64 {h : ZMod l25519} {w : Bytes}
    (hw : w ∈ support (liftChalTo64 h)) : decodeScalarBytes (fitBytesRef 64 w) = h := by
  rw [show fitBytesRef 64 w = w by simp [fitBytesRef, liftChalTo64_length hw]]
  rw [liftChalTo64, support_map] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  unfold decodeScalarBytes
  rw [natOfBytesLE_bytesOfNatLE, show (256 : ℕ) ^ 64 = 2 ^ 512 by rw [show (256 : ℕ) = 2 ^ 8 by decide,
                                                                  ← Nat.pow_mul],
    Nat.mod_eq_of_lt k.isLt]
  exact liftChalFin_mod_eq hk

private theorem word256ToBytes_eq_bytesOfNatLE (w : BitVec 256) :
    word256ToBytes w = bytesOfNatLE 32 w.toNat := by
  refine List.ext_getElem (by simp [word256ToBytes]) fun i hi1 hi2 => UInt8.toNat_inj.mp ?_
  simp only [word256ToBytes, List.getElem_ofFn]
  rw [show (bytesOfNatLE 32 w.toNat)[i]'hi2 = (bytesOfNatLE 32 w.toNat).getD i 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some],
    PrimeL25519.getD_toNat_eq_div_mod, natOfBytesLE_bytesOfNatLE,
    Nat.mod_eq_of_lt (show w.toNat < 256 ^ 32 by rw [show (256 : ℕ) ^ 32 = 2 ^ 256 by decide]; exact w.isLt),
    Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ i = 2 ^ (8 * i) by rw [show (256 : ℕ) = 2 ^ 8 by decide,
                                                                   ← Nat.pow_mul],
    UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]

private def pairBitVec256ToFin512 (b1 b2 : BitVec 256) : Fin (2 ^ 512) :=
  ⟨b1.toNat + 2 ^ 256 * b2.toNat, by
    have := b1.isLt
    have := b2.isLt
    have hmul : 2 ^ 256 * (b2.toNat + 1) ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_left _ this
    rw [← Nat.pow_add] at hmul
    linarith⟩

private theorem pairBitVec256ToFin512_bijective :
    Function.Bijective (Function.uncurry pairBitVec256ToFin512) := by
  let inv : Fin (2 ^ 512) → BitVec 256 × BitVec 256 := fun k =>
    (BitVec.ofNatLT (k.val % 2 ^ 256) (Nat.mod_lt _ (Nat.pow_pos (by decide))),
     BitVec.ofNatLT (k.val / 2 ^ 256) ((Nat.div_lt_iff_lt_mul
         (Nat.pow_pos (by decide))).2 (by rw [← Nat.pow_add]; exact k.isLt)))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun ⟨b1, b2⟩ => ?_, fun k => Fin.ext ?_⟩
  · have := b1.isLt
    have := b2.isLt
    apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;> simp only [inv, Function.uncurry, pairBitVec256ToFin512,
        BitVec.toNat_ofNatLT] <;> omega
  · simp only [inv, Function.uncurry, pairBitVec256ToFin512, BitVec.toNat_ofNatLT]
    exact Nat.mod_add_div k.val (2 ^ 256)

theorem sampleRandom64_evalDist_eq :
    letI : MeasurableSpace Bytes := ⊤
    𝒟[sampleRandom64] =
      𝒟[(fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> ($ᵗ (Fin (2 ^ 512)))] := by
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace (BitVec 256) := ⊤
  let _ : MeasurableSpace (Fin (2 ^ 512)) := ⊤
  have hbytes (b1 b2 : BitVec 256) :
      word256ToBytes b1 ++ word256ToBytes b2 = bytesOfNatLE 64 (pairBitVec256ToFin512 b1 b2).val := by
    rw [word256ToBytes_eq_bytesOfNatLE, word256ToBytes_eq_bytesOfNatLE]
    set lhs := bytesOfNatLE 32 b1.toNat ++ bytesOfNatLE 32 b2.toNat
    rw [← PrimeL25519.bytesOfNatLE_natOfBytesLE lhs, show lhs.length = 64 by simp [lhs]]
    apply congrArg (bytesOfNatLE 64)
    simp only [lhs, pairBitVec256ToFin512, PrimeL25519.natOfBytesLE_append, bytesOfNatLE_length,
        natOfBytesLE_bytesOfNatLE,
      show (256 : ℕ) ^ 32 = 2 ^ 256 by decide, Nat.mod_eq_of_lt b1.isLt, Nat.mod_eq_of_lt b2.isLt]
  have hpair : sampleRandom64 = (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$>
      (Function.uncurry pairBitVec256ToFin512 <$> (do
        let b1 ← $ᵗ (BitVec 256)
        let b2 ← $ᵗ (BitVec 256)
        return (b1, b2))) := by
    unfold sampleRandom64 sampleBytes32
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Function.uncurry, hbytes]
  rw [hpair, evalDist_map_of_discrete, evalDist_map_of_discrete, evalDist_map_of_discrete]
  congr 1
  rw [evalDist_pair, SampleableType.evalDist_uniformSample, SampleableType.evalDist_uniformSample,
      ← uniformOn_univ_prod]
  exact map_uniformOn_univ_of_bijective Measurable.of_discrete pairBitVec256ToFin512_bijective

def liftChalSampleFin : ProbComp (Fin (2 ^ 512)) := do let h ← $ᵗ (ZMod l25519); liftChalFin h

private theorem div_lt_wideQuot_add_one (k : Fin (2 ^ 512)) : k.val / l25519 < wideQuot + 1 := by
  have := wideRem_lt_l25519
  have := two_pow_512_eq
  have := k.isLt
  exact (Nat.div_lt_iff_lt_mul l25519_pos).2 (by nlinarith)

private theorem div_lt_wideQuot_of_not_lt_wideRem (k : Fin (2 ^ 512)) (hge : ¬ k.val % l25519 < wideRem) :
    k.val / l25519 < wideQuot := by
  by_contra hnot; push Not at hnot
  have := Nat.mul_le_mul_left l25519 hnot
  have := Nat.div_add_mod k.val l25519
  have := two_pow_512_eq
  have := k.isLt
  omega

private theorem prEvent_affine_fin {m : ℕ} [NeZero m] (k : Fin (2 ^ 512))
    (f : Fin m → Fin (2 ^ 512)) (hf : ∀ q, (f q).val = k.val % l25519 + l25519 * q.val)
    (hq0 : k.val / l25519 < m) : Pr{let x ← f <$> ($ᵗ (Fin m))}[x = k] = (m : ℝ≥0∞)⁻¹ := by
  rw [prEvent_map]
  have hdiv := Nat.div_add_mod k.val l25519
  have hpos := l25519_pos
  have heq : (fun q : Fin m => f q = k) = (· = ⟨k.val / l25519, hq0⟩) := by
    ext q; simp only [Fin.ext_iff, hf]; constructor <;> intro h <;> nlinarith
  rw [heq, SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]

private theorem evalDist_liftChalSampleFin_singleton (k : Fin (2 ^ 512)) :
    letI : MeasurableSpace (Fin (2 ^ 512)) := ⊤
    𝒟[liftChalSampleFin] {k} =
      if k.val % l25519 < wideRem then (l25519 : ℝ≥0∞)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ≥0∞)⁻¹
      else (l25519 : ℝ≥0∞)⁻¹ * (wideQuot : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (Fin (2 ^ 512)) := ⊤
  rw [← prEvent_eq_evalDist_singleton, liftChalSampleFin,
    OracleComp.prEvent_bind_eq_mul_of_unique ($ᵗ (ZMod l25519)) liftChalFin
      (k.val : ZMod l25519) k (fun _ _ hk' => (liftChalFin_mod_eq hk').symm),
    SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  have hval : ((k.val : ZMod l25519)).val = k.val % l25519 := ZMod.val_natCast l25519 k.val
  unfold liftChalFin
  by_cases hlt : k.val % l25519 < wideRem
  · simp only [show ((k.val : ZMod l25519)).val < wideRem by rwa [hval], ↓reduceDIte, hlt, ↓reduceIte]
    rw [prEvent_affine_fin k _ (fun _ => by simp [hval]) (div_lt_wideQuot_add_one k)]
  · simp only [show ¬ ((k.val : ZMod l25519)).val < wideRem by rwa [hval], ↓reduceDIte, hlt, ↓reduceIte]
    rw [prEvent_affine_fin k _ (fun _ => by simp [hval]) (div_lt_wideQuot_of_not_lt_wideRem k hlt)]

private theorem card_filter_pair_le {α β : Type} [Fintype α] [Fintype β]
    (S : Finset (Fin (2 ^ 512))) (f : {k // k ∈ S} → α × β) (hf : Function.Injective f) :
    S.card ≤ Fintype.card α * Fintype.card β := by
  classical
  calc S.card = (S.attach.image f).card := by rw [Finset.card_image_of_injective _ hf, S.card_attach]
    _ ≤ Fintype.card (α × β) := Finset.card_le_univ _
    _ = Fintype.card α * Fintype.card β := Fintype.card_prod _ _

private theorem card_filter_lt_wideRem_le (S : Finset (Fin (2 ^ 512))) :
    (S.filter (fun k => k.val % l25519 < wideRem)).card ≤ wideRem * (wideQuot + 1) := by
  classical
  simpa only [Fintype.card_fin] using card_filter_pair_le (S.filter (fun k => k.val % l25519 < wideRem))
    (fun x => ((⟨x.1.val % l25519, (Finset.mem_filter.mp x.2).2⟩ : Fin wideRem),
      (⟨x.1.val / l25519, div_lt_wideQuot_add_one x.1⟩ : Fin (wideQuot + 1))))
    fun x1 x2 h => by
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Subtype.ext (Fin.ext
          (by rw [← Nat.div_add_mod x1.1.val l25519, ← Nat.div_add_mod x2.1.val l25519, h.1, h.2]))

private theorem card_filter_ge_wideRem_le (S : Finset (Fin (2 ^ 512))) :
    (S.filter (fun k => ¬ k.val % l25519 < wideRem)).card ≤ (l25519 - wideRem) * wideQuot := by
  classical
  simpa only [Fintype.card_fin] using card_filter_pair_le (S.filter (fun k => ¬ k.val % l25519 < wideRem))
    (fun x => ((⟨x.1.val % l25519 - wideRem,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp (Finset.mem_filter.mp x.2).2)
          (by rw [Nat.add_sub_of_le (le_of_lt wideRem_lt_l25519)]; exact Nat.mod_lt x.1.val l25519_pos)⟩ : Fin (l25519 - wideRem)),
      (⟨x.1.val / l25519, div_lt_wideQuot_of_not_lt_wideRem x.1 (Finset.mem_filter.mp x.2).2⟩ : Fin wideQuot)))
    fun x1 x2 h => by
      have hr1 := Nat.not_lt.mp (Finset.mem_filter.mp x1.2).2
      have hr2 := Nat.not_lt.mp (Finset.mem_filter.mp x2.2).2
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Subtype.ext (Fin.ext (by
        rw [← Nat.div_add_mod x1.1.val l25519, ← Nat.div_add_mod x2.1.val l25519, h.2,
            show x1.1.val % l25519 = x2.1.val % l25519 by omega]))

private theorem deltaWide_abs_bound {a0 a1 : ℕ}
    (ha0 : a0 ≤ wideRem * (wideQuot + 1)) (ha1 : a1 ≤ (l25519 - wideRem) * wideQuot) :
    let x : ℝ := (a0 : ℝ) * ((2 : ℝ) ^ 512)⁻¹ + (a1 : ℝ) * ((2 : ℝ) ^ 512)⁻¹
    let y : ℝ := (a0 : ℝ) * ((l25519 : ℝ)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ)⁻¹) +
        (a1 : ℝ) * ((l25519 : ℝ)⁻¹ * (wideQuot : ℝ)⁻¹)
    x ≤ y + deltaWide ∧ y ≤ x + deltaWide := by
  intro x y
  set L : ℝ := (l25519 : ℝ)
  set Q : ℝ := (wideQuot : ℝ)
  set R : ℝ := (wideRem : ℝ)
  set D : ℝ := ((l25519 - wideRem : ℕ) : ℝ)
  set P512 : ℝ := (2 : ℝ) ^ 512
  have hL_pos : 0 < L := Nat.cast_pos.mpr l25519_pos
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr wideQuot_pos
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hP_pos : 0 < P512 := pow_pos zero_lt_two 512
  have hP_eq : L * Q + R = P512 := by
    dsimp only [L, Q, R, P512]
    exact_mod_cast two_pow_512_eq
  have hD_eq : D = L - R := Nat.cast_sub (le_of_lt wideRem_lt_l25519)
  have ha0_r : (a0 : ℝ) ≤ R * (Q + 1) := by
    dsimp only [R, Q]
    exact_mod_cast ha0
  have ha1_r : (a1 : ℝ) ≤ D * Q := by
    dsimp only [D, Q]
    exact_mod_cast ha1
  have hdiff : x - y = (a0 : ℝ) * D / (P512 * L * (Q + 1)) - (a1 : ℝ) * R / (P512 * L * Q) := by
    have hQ1 : ((wideQuot + 1 : ℕ) : ℝ) = Q + 1 := by
      push_cast
      rfl
    dsimp only [x, y]
    rw [hQ1]
    change (a0 : ℝ) * P512⁻¹ + (a1 : ℝ) * P512⁻¹ -
      ((a0 : ℝ) * (L⁻¹ * (Q + 1)⁻¹) + (a1 : ℝ) * (L⁻¹ * Q⁻¹)) = _
    field_simp
    rw [← hP_eq, hD_eq]
    ring
  have ht1_nn : 0 ≤ (a0 : ℝ) * D / (P512 * L * (Q + 1)) := by positivity
  have ht2_nn : 0 ≤ (a1 : ℝ) * R / (P512 * L * Q) := by positivity
  have ht1_le : (a0 : ℝ) * D / (P512 * L * (Q + 1)) ≤ deltaWide :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha0_r (Nat.cast_nonneg _))
        (by positivity)).trans_eq (by
      show (R * (Q + 1)) * D / (P512 * L * (Q + 1)) = R * D / (L * P512)
      field_simp)
  have ht2_le : (a1 : ℝ) * R / (P512 * L * Q) ≤ deltaWide :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha1_r (Nat.cast_nonneg _))
        (by positivity)).trans_eq (by
      show (D * Q) * R / (P512 * L * Q) = R * D / (L * P512)
      field_simp)
  exact ⟨by linarith, by linarith⟩

/-- Total-variation distance between a uniform 64-byte digest `sampleRandom64` and a uniform
    `ZMod l25519` challenge lifted via `liftChalTo64` is at most `deltaWide`. -/
theorem measureETVDist_sampleRandom64_liftChalTo64 :
    letI : MeasurableSpace Bytes := ⊤
    measureETVDist sampleRandom64
      (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h) ≤ ENNReal.ofReal deltaWide := by
  classical
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace (Fin (2 ^ 512)) := ⊤
  rw [show (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h) =
        (fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftChalSampleFin by
      simp only [liftChalTo64, liftChalSampleFin, map_eq_bind_pure_comp, bind_assoc]]
  rw [show measureETVDist sampleRandom64 ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftChalSampleFin) =
        measureETVDist ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> ($ᵗ (Fin (2 ^ 512))))
          ((fun k : Fin (2 ^ 512) => bytesOfNatLE 64 k.val) <$> liftChalSampleFin) by
      simp only [measureETVDist, sampleRandom64_evalDist_eq]]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (iSup_le fun s => ?_)
  let S : Finset (Fin (2 ^ 512)) := Finset.univ.filter (· ∈ s.1)
  have hs_eq : s.1 = (↑S : Set (Fin (2 ^ 512))) := by
    ext k
    simp [S]
  let p : Fin (2 ^ 512) → Prop := fun k => k.val % l25519 < wideRem
  set a0 := (S.filter p).card
  set a1 := (S.filter (fun k => ¬ p k)).card
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 512 := pow_pos zero_lt_two 512
  have hL_pos : (0 : ℝ) < (l25519 : ℝ) := Nat.cast_pos.mpr l25519_pos
  have hQ_pos : (0 : ℝ) < (wideQuot : ℝ) := Nat.cast_pos.mpr wideQuot_pos
  have hQ1_pos : (0 : ℝ) < ((wideQuot + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hmu : 𝒟[($ᵗ (Fin (2 ^ 512)) : ProbComp (Fin (2 ^ 512)))] s.1 =
      ENNReal.ofReal ((a0 : ℝ) * ((2 : ℝ) ^ 512)⁻¹ + (a1 : ℝ) * ((2 : ℝ) ^ 512)⁻¹) := by
    rw [hs_eq, ← MeasureTheory.sum_measure_singleton, ← Finset.sum_filter_add_sum_filter_not S p]
    simp only [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos hP_pos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hnu : 𝒟[liftChalSampleFin] s.1 =
      ENNReal.ofReal ((a0 : ℝ) * ((l25519 : ℝ)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ)⁻¹) +
        (a1 : ℝ) * ((l25519 : ℝ)⁻¹ * (wideQuot : ℝ)⁻¹)) := by
    have h1 : ∑ x ∈ S.filter p, 𝒟[liftChalSampleFin] {x} =
        ∑ _x ∈ S.filter p, ((l25519 : ℝ≥0∞)⁻¹ * ((wideQuot + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
      Finset.sum_congr rfl fun x hx => by
        have hpx : x.val % l25519 < wideRem := (Finset.mem_filter.mp hx).2
        simp only [evalDist_liftChalSampleFin_singleton, hpx, ↓reduceIte]
    have h2 : ∑ x ∈ S.filter (fun x => ¬ p x), 𝒟[liftChalSampleFin] {x} =
        ∑ _x ∈ S.filter (fun x => ¬ p x), ((l25519 : ℝ≥0∞)⁻¹ * (wideQuot : ℝ≥0∞)⁻¹) :=
      Finset.sum_congr rfl fun x hx => by
        have hpx : ¬ (x.val % l25519 < wideRem) := (Finset.mem_filter.mp hx).2
        simp only [evalDist_liftChalSampleFin_singleton, hpx, ↓reduceIte]
    rw [hs_eq, ← MeasureTheory.sum_measure_singleton, ← Finset.sum_filter_add_sum_filter_not S p, h1, h2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hL_pos, ENNReal.ofReal_inv_of_pos hQ1_pos, ENNReal.ofReal_inv_of_pos hQ_pos]
    simp only [ENNReal.ofReal_natCast]
    rfl
  rw [hmu, hnu]
  have hbounds := deltaWide_abs_bound (card_filter_lt_wideRem_le S) (card_filter_ge_wideRem_le S)
  have hdn : 0 ≤ deltaWide :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_pos hL_pos hP_pos).le
  refine ENNReal.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) hdn]; exact ENNReal.ofReal_le_ofReal hbounds.1
  · rw [← ENNReal.ofReal_add (by positivity) hdn]; exact ENNReal.ofReal_le_ofReal hbounds.2

/-! ## `H_1` domain separation and `xeddsaModLoss` hop -/

@[expose] def isH1Input (bs : Bytes) : Bool := bs.take 32 == xeddsaHashPrefix

theorem isH1Input_xeddsaHashPrefix_append (rest : Bytes) : isH1Input (xeddsaHashPrefix ++ rest) = true := by
  unfold isH1Input
  rw [List.take_left' xeddsaHashPrefix_length]
  exact beq_self_eq_true _

theorem isH1Input_false_of_scalarIsInRange {capR rest : Bytes}
    (hlen : capR.length = 32) (hinRange : scalarIsInRange (clearSignBit32 capR) = true) :
    isH1Input (capR ++ rest) = false := by
  unfold isH1Input
  rw [List.take_left' hlen]
  exact beq_false_of_ne fun heq =>
      by rw [heq, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at hinRange; cases hinRange

def isChalRomQuery (q : (((ℕ ⊕ PrimQuery) ⊕ Bytes) ⊕ (SigQuery ⊕ DdhQuery))) : Bool :=
  isRomDirectRoQuery q || isRomPrimVerifyQuery q || isRomPrimSigSignQuery q

private theorem isQueryBoundP_or_of_disjoint {ι α : Type} {spec : OracleSpec ι}
    {oa : OracleComp spec α} {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {n₁ n₂ : ℕ} (hdisj : ∀ t, ¬ (p₁ t ∧ p₂ t))
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP (fun t => p₁ t ∨ p₂ t) (n₁ + n₂) := by
  refine OracleComp.IsQueryBoundP.proj (fun b : ℕ × ℕ => b.1 + b.2) (fun t b hcan hp => ?_) (fun t b hcan => ?_)
    (OracleComp.IsQueryBoundP.and_isQueryBound_pair h₁ h₂)
  · rcases hp with hp1 | hp2
    · have := hcan.1.resolve_left (not_not.mpr hp1)
      omega
    · have := hcan.2.resolve_left (not_not.mpr hp2)
      omega
  · by_cases hp1 : p₁ t <;> by_cases hp2 : p₂ t
    · exact (hdisj t ⟨hp1, hp2⟩).elim
    · have := hcan.1.resolve_left (not_not.mpr hp1)
      simp only [hp1, hp2, or_false, ↓reduceIte]
      omega
    · have := hcan.2.resolve_left (not_not.mpr hp2)
      simp only [hp1, hp2, false_or, ↓reduceIte]
      omega
    · simp [hp1, hp2]

theorem isQueryBoundP_isChalRomQuery {A : GapSigEufCmaRoAdv} (hA : A.Bounded) (pk : Bytes) :
    OracleComp.IsQueryBoundP (A.run pk) (fun q => isChalRomQuery q = true)
      (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  obtain ⟨_, _, _, hro, hver, hsig⟩ := hA
  have h12 := isQueryBoundP_or_of_disjoint
    (fun t ⟨h1, h2⟩ => by rcases t with (((_ | p) | _) | (_ | _)) <;> simp [isRomDirectRoQuery,
                          isRomPrimVerifyQuery] at h1 h2)
    (hro pk) (hver pk)
  have h123 := isQueryBoundP_or_of_disjoint
    (fun t ⟨h1, h2⟩ => by
      rcases t with (((_ | p) | _) | (_ | _))
      · simp [isRomPrimSigSignQuery] at h2
      · cases p <;> simp only [isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery,
          Bool.false_eq_true, or_self] at h1 h2
      · simp [isRomPrimSigSignQuery] at h2
      · simp [isRomPrimSigSignQuery] at h2
      · simp [isRomPrimSigSignQuery] at h2)
    h12 (hsig pk)
  exact (OracleComp.isQueryBoundP_congr_pred fun _ => by simp [isChalRomQuery, Bool.or_eq_true]).1 h123

abbrev ChalDigestSpec : OracleSpec (ℕ ⊕ Unit) := unifSpec + (Unit →ₒ Bytes)
abbrev ChalRoComp : Type → Type := StateT sha512RoSpec.QueryCache (OracleComp ChalDigestSpec)

@[expose] noncomputable def liftProbToChal {α : Type} (oa : ProbComp α) : OracleComp ChalDigestSpec α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp ChalDigestSpec)) oa

@[expose] noncomputable def splitRoBaseImpl : QueryImpl sha512RoSpec (OracleComp ChalDigestSpec) :=
  fun bs => if isH1Input bs then liftProbToChal sampleRandom64 else liftM (ChalDigestSpec.query (Sum.inr ()))

@[expose] noncomputable def splitRoImpl : QueryImpl sha512RoSpec ChalRoComp := splitRoBaseImpl.withCaching

@[expose] noncomputable def xeddsaSimSignChal (P : Primitives) (pk : Bytes) (bSim : UInt8) (m : Bytes) :
    ChalRoComp Bytes := do
  let edPk := (P.montToEd pk bSim).getD (edDummy P)
  let capA := P.compress edPk
  let minusCapA := P.edNeg edPk
  let sVal ← liftM (m := OracleComp ChalDigestSpec) (liftProbToChal ($ᵗ (ZMod l25519)))
  let hDigest ← liftM (m := OracleComp ChalDigestSpec) (liftProbToChal sampleRandom64)
  let h := P.scalarFromWide hDigest
  let s := encodeScalarBytes sVal
  let capR := P.compress (P.doubleScalarMulBasepoint h minusCapA s)
  let signBitByte : UInt8 := (bSim &&& 1) <<< 7
  modify fun cache =>
    match cache (capR ++ capA ++ m) with
    | some _ => cache
    | none   => cache.cacheQuery (capR ++ capA ++ m) hDigest
  return (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte])

noncomputable def primSplitRoImpl (P : Primitives) : QueryImpl primSpec ChalRoComp :=
  fun q => simulateQ splitRoImpl (primRoStep P q)

@[expose] noncomputable def primBaseSplitRoImpl (P : Primitives) :
    QueryImpl (PrimBaseSpec + sha512RoSpec) ChalRoComp :=
  ((QueryImpl.ofLift unifSpec (OracleComp ChalDigestSpec)).liftTarget ChalRoComp +
    primSplitRoImpl P) + splitRoImpl

/-- Simulated-signing EUF-CMA experiment factored through `ChalDigestSpec`. -/
@[expose] noncomputable def simWithChalDigest (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : OracleComp ChalDigestSpec Bool := do
  let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ChalRoComp) :=
    fun (.sign m) => do
      let sig ← liftM (m := ChalRoComp) (xeddsaSimSignChal P pk bSim m)
      modify (m :: ·)
      return sig
  let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ChalRoComp) :=
    fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImpl :=
    (primBaseSplitRoImpl P).liftTarget (StateT (List Bytes) ChalRoComp) + (sigImpl + ddhImpl)
  let checkInRo : ChalRoComp Bool := do
    let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
    let ok ← simulateQ splitRoImpl (xeddsaVerifyRo P pk mStar sigStar)
    return (ok && decide (mStar ∉ signedMsgs))
  checkInRo.run' ∅

@[expose] noncomputable def implReal : QueryImpl ChalDigestSpec ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + fun () => sampleRandom64

@[expose] noncomputable def implLifted : QueryImpl ChalDigestSpec ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + fun () => do let h ← $ᵗ (ZMod l25519); liftChalTo64 h

private theorem simulateQ_implReal_liftProbToChal {α : Type} (oa : ProbComp α) :
    simulateQ implReal (liftProbToChal oa) = oa :=
  simulateQ_comp_ofLift_unif implReal
    (fun n => by change simulateQ implReal (liftM (ChalDigestSpec.query (Sum.inl n))) = _; rw [simulateQ_spec_query]; rfl) oa

private theorem mapStateTBase_implReal_splitRoImpl : implReal.mapStateTBase splitRoImpl = sha512RoImpl := by
  funext bs
  apply StateT.ext
  intro cache
  simp only [QueryImpl.mapStateTBase, StateT.run_mk, splitRoImpl, sha512RoImpl, QueryImpl.withCaching_apply]
  have hbase : simulateQ implReal (splitRoBaseImpl bs) = sha512RoBaseImpl bs := by
    unfold splitRoBaseImpl sha512RoBaseImpl
    split_ifs
    · exact simulateQ_implReal_liftProbToChal sampleRandom64
    · rw [simulateQ_spec_query]
      rfl
  cases h : cache bs <;> simp [h, simulateQ_map, hbase]

private theorem mapStateTBase_implReal_primSplitRoImpl (P : Primitives) :
    implReal.mapStateTBase (primSplitRoImpl P) = primRoImpl P := by
  funext q
  apply StateT.ext
  intro cache
  simp only [QueryImpl.mapStateTBase, StateT.run_mk, primSplitRoImpl, primRoImpl,
    QueryImpl.simulateQ_mapStateTBase_run, mapStateTBase_implReal_splitRoImpl]

theorem simulateQ_implReal_simWithChalDigest_eq
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    simulateQ implReal (simWithChalDigest P isValidDhTriple pk bSim A) =
      gapSigEufCmaSimExpOnPk P isValidDhTriple pk bSim A := by
  have hsimSign (m : Bytes) (cache : sha512RoSpec.QueryCache) :
      simulateQ implReal ((xeddsaSimSignChal P pk bSim m).run cache) = (xeddsaSimSign P pk bSim m).run cache := by
    unfold xeddsaSimSignChal xeddsaSimSign
    simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, simulateQ_implReal_liftProbToChal]; rfl
  let sigImplC : QueryImpl sigOracleSpec (StateT (List Bytes) ChalRoComp) :=
    fun (.sign m) =>
        do let sig ← liftM (m := ChalRoComp) (xeddsaSimSignChal P pk bSim m); modify (m :: ·); return sig
  let ddhImplC : QueryImpl gapDhOracleSpec (StateT (List Bytes) ChalRoComp) :=
      fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImplC := (primBaseSplitRoImpl P).liftTarget (StateT (List Bytes) ChalRoComp) + (sigImplC + ddhImplC)
  let sigImplR : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (.sign m) =>
        do let sig ← liftM (m := Sha512RoComp) (xeddsaSimSign P pk bSim m); modify (m :: ·); return sig
  let ddhImplR : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
      fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImplR := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImplR + ddhImplR)
  have hstep : ∀ t s c, simulateQ implReal (((fullImplC t).run s).run c) = ((fullImplR t).run s).run c := by
    intro t s c
    rcases t with (((n | p) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
    · dsimp only [fullImplC, fullImplR, primBaseSplitRoImpl, primBaseRoImpl]
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        OracleComp.liftM_run_StateT, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc,
            pure_bind]
      change (simulateQ implReal (liftM (ChalDigestSpec.query (Sum.inl n))) >>= _) = _
      rw [simulateQ_spec_query]
      rfl
    · have hp := congrArg (fun (impl : QueryImpl primSpec Sha512RoComp) =>
        (impl p).run c) (mapStateTBase_implReal_primSplitRoImpl P)
      simp only [QueryImpl.mapStateTBase, StateT.run_mk] at hp
      simp [fullImplC, fullImplR, primBaseSplitRoImpl, primBaseRoImpl, hp]
    · have hbs := congrArg (fun (impl : QueryImpl sha512RoSpec Sha512RoComp) =>
        (impl bs).run c) mapStateTBase_implReal_splitRoImpl
      simp only [QueryImpl.mapStateTBase, StateT.run_mk] at hbs
      simp [fullImplC, fullImplR, primBaseSplitRoImpl, primBaseRoImpl, hbs]
    · simp [fullImplC, fullImplR, sigImplC, sigImplR, StateT.run_bind, StateT.run_modify, hsimSign]
    · simp [fullImplC, fullImplR, ddhImplC, ddhImplR]
  have hrun : ∀ {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) msgs cache,
      simulateQ implReal (((simulateQ fullImplC oa).run msgs).run cache) =
          ((simulateQ fullImplR oa).run msgs).run cache := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        simp [simulateQ_pure]
    | query_bind t _ ih =>
      intro msgs cache
      rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind, StateT.run_bind,
          StateT.run_bind,
        simulateQ_bind, hstep t msgs cache]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
  unfold simWithChalDigest gapSigEufCmaSimExpOnPk
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
  congr 1
  rw [hrun]
  refine bind_congr fun ⟨⟨⟨mStar, sigStar⟩, signedMsgs⟩, cache⟩ => ?_
  have hv := QueryImpl.simulateQ_mapStateTBase_run implReal splitRoImpl (xeddsaVerifyRo P pk mStar sigStar) cache
  rw [mapStateTBase_implReal_splitRoImpl] at hv
  simp [hv]

private theorem isQueryBoundP_liftProbToChal {α : Type} (oa : ProbComp α) :
    OracleComp.IsQueryBoundP (liftProbToChal oa) (· = Sum.inr ()) 0 :=
  isQueryBoundP_ofLift_unif oa _ fun n => by
    change OracleComp.IsQueryBoundP (liftM (ChalDigestSpec.query (Sum.inl n))) _ 0
    simp [OracleComp.isQueryBoundP_query_iff]

private theorem isQueryBoundP_splitRoImpl_gen (bs : Bytes) (cache : sha512RoSpec.QueryCache) (k : ℕ)
    (hk : isH1Input bs = false → 0 < k) :
    OracleComp.IsQueryBoundP ((splitRoImpl bs).run cache) (· = Sum.inr ()) k := by
  simp only [splitRoImpl, QueryImpl.withCaching_apply]
  cases h : cache bs with
  | some _ => simp [h]
  | none =>
    simp only [h, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_modifyGet,
      OracleComp.liftM_run_StateT, bind_assoc, splitRoBaseImpl]
    rw [show ∀ (mx : OracleComp ChalDigestSpec Bytes), (do let u ← mx; pure (u, cache.cacheQuery bs u)) =
        (fun u => (u, cache.cacheQuery bs u)) <$> mx from fun _ => by simp [map_eq_bind_pure_comp],
      OracleComp.isQueryBoundP_map_iff]
    cases hh : isH1Input bs
    · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.isQueryBoundP_query_iff]
      exact fun _ => hk hh
    · simp only [↓reduceIte]
      exact (isQueryBoundP_liftProbToChal sampleRandom64).mono (Nat.zero_le k)

private theorem isQueryBoundP_xeddsaVerifyRo_split (P : Primitives) (pk m sig : Bytes)
    (cache : sha512RoSpec.QueryCache) :
    OracleComp.IsQueryBoundP ((simulateQ splitRoImpl (xeddsaVerifyRo P pk m sig)).run cache) (· = Sum.inr ()) 1 :=
        by
  unfold xeddsaVerifyRo
  split_ifs
  · dsimp only
    cases P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) with
    | none => simp [simulateQ_pure]
    | some _ =>
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      exact (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_splitRoImpl_gen _ cache 1
          (fun _ => Nat.zero_lt_one))
        (fun _ _ => by simp)).mono (by omega)
  · simp [simulateQ_pure]

private theorem isQueryBoundP_xeddsaSignRo_split (P : Primitives) (sk m rand : Bytes)
    (cache : sha512RoSpec.QueryCache) :
    OracleComp.IsQueryBoundP ((simulateQ splitRoImpl (xeddsaSignRo P sk m rand)).run cache) (· = Sum.inr ()) 1 :=
        by
  unfold xeddsaSignRo
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  exact (OracleComp.isQueryBoundP_bind (m := 1)
    (isQueryBoundP_splitRoImpl_gen _ cache 0 (by simp [isH1Input_xeddsaHashPrefix_append])) fun z1 _ =>
    (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_splitRoImpl_gen _ z1.2 1 (fun _ => Nat.zero_lt_one))
      (fun _ _ => by simp)).mono (by omega)).mono (by omega)

private theorem isQueryBoundP_nested_run_of_step {ι α σ τ : Type} {spec : OracleSpec ι}
    {p : ι → Prop} [DecidablePred p] {impl : QueryImpl spec (StateT σ (StateT τ (OracleComp ChalDigestSpec)))}
    {oa : OracleComp spec α} {n : ℕ} (h : oa.IsQueryBoundP p n)
    (hstep : ∀ t s c, OracleComp.IsQueryBoundP (((impl t).run s).run c) (· = Sum.inr ()) (if p t then 1 else 0))
    (s : σ) (c : τ) : OracleComp.IsQueryBoundP (((simulateQ impl oa).run s).run c) (· = Sum.inr ()) n := by
  induction oa using OracleComp.inductionOn generalizing n s c with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h
    rw [OracleComp.run_simulateQ_query_bind, StateT.run_bind]
    refine (OracleComp.isQueryBoundP_bind (hstep t s c) fun z _ => ih z.1.1 (h.2 z.1.1) z.1.2 z.2).mono ?_
    by_cases hpt : p t
    · have := h.1.resolve_left (not_not.mpr hpt)
      simp only [hpt, ↓reduceIte]
      omega
    · simp [hpt]

theorem simWithChalDigest_isQueryBoundP
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (simWithChalDigest P isValidDhTriple pk bSim A)
      (· = Sum.inr ()) (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign + 1) := by
  unfold simWithChalDigest
  simp only [StateT.run'_eq, OracleComp.isQueryBoundP_map_iff, StateT.run_bind, StateT.run_pure]
  refine OracleComp.isQueryBoundP_bind ?_ fun ⟨⟨⟨mStar, sigStar⟩, _⟩, cache⟩ _ =>
    (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_xeddsaVerifyRo_split P pk mStar sigStar cache) fun _ _ =>
        by simp).mono (by omega)
  refine isQueryBoundP_nested_run_of_step (isQueryBoundP_isChalRomQuery hA pk) (fun t msgs cache => ?_) [] ∅
  rcases t with (((n | p) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
  · simp only [isChalRomQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      primBaseSplitRoImpl, OracleComp.liftM_run_StateT, StateT.run_bind, StateT.run_pure, QueryImpl.ofLift_apply,
          bind_assoc, pure_bind]
    change OracleComp.IsQueryBoundP (liftM (ChalDigestSpec.query (Sum.inl n)) >>= fun a =>
        pure ((a, msgs), cache)) (· = Sum.inr ()) 0
    rw [OracleComp.isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun _ => trivial⟩
  · simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseSplitRoImpl, QueryImpl.add_apply_inr,
      OracleComp.liftM_run_StateT, StateT.run_bind, StateT.run_pure]
    refine (OracleComp.isQueryBoundP_bind (n := if isChalRomQuery (.inl (.inl (.inr p))) =
        true then 1 else 0) (m := 0)
      ?_ fun _ _ => by simp).mono (by omega)
    cases p <;> simp only [isChalRomQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery,
      Bool.false_or, Bool.or_false, ↓reduceIte, Bool.false_eq_true, primSplitRoImpl, primRoStep, simulateQ_pure,
      StateT.run_pure, OracleComp.isQueryBoundP_pure]
    · exact isQueryBoundP_xeddsaSignRo_split P _ _ _ cache
    · exact isQueryBoundP_xeddsaVerifyRo_split P _ _ _ cache
  · simp only [isChalRomQuery, isRomDirectRoQuery, Bool.true_or, ↓reduceIte, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, primBaseSplitRoImpl, QueryImpl.add_apply_inr, OracleComp.liftM_run_StateT,
      StateT.run_bind, StateT.run_pure]
    exact (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_splitRoImpl_gen bs cache 1
        (fun _ => Nat.zero_lt_one))
      fun _ _ => by simp).mono (by omega)
  · simp only [isChalRomQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind,
          xeddsaSimSignChal]
    exact (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_liftProbToChal _) fun _ _ =>
      (OracleComp.isQueryBoundP_bind (m := 0) (isQueryBoundP_liftProbToChal _) fun _ _ =>
          by simp).mono (by omega)).mono (by omega)
  · simp [isChalRomQuery, isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery]

private theorem prEvent_gapSigEufCmaSimExpOnPk_le_lifted_add
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    Pr{let ok ← gapSigEufCmaSimExpOnPk P isValidDhTriple pk bSim A}[ok = true] ≤
      Pr{let ok ← simulateQ implLifted (simWithChalDigest P isValidDhTriple pk bSim A)}[ok = true] +
        ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide := by
  intro q_H
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Bool × PUnit) := ⊤
  rw [← simulateQ_implReal_simWithChalDigest_eq]
  set oa := simWithChalDigest P isValidDhTriple pk bSim A
  have hrun_eq (impl : QueryImpl ChalDigestSpec ProbComp) :
      simulateQ impl oa = Prod.fst <$> (simulateQ (impl.liftTarget (StateT PUnit ProbComp)) oa).run () := by
    rw [← StateT.run'_eq, StateT.run'_eq, simulateQ_liftTarget (m := ProbComp) (n := StateT PUnit ProbComp),
      show (liftM (simulateQ impl oa) : StateT PUnit ProbComp Bool).run () = (·, ()) <$> simulateQ impl oa by
        simp [map_eq_bind_pure_comp], Functor.map_map]
    simp
  refine (prEvent_le_prEvent_add_measureETVDist _ _ (· = true) Measurable.of_discrete).trans (add_le_add le_rfl ?_)
  rw [hrun_eq implReal, hrun_eq implLifted]
  refine (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans
    (OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
      (implReal.liftTarget (StateT PUnit ProbComp)) (implLifted.liftTarget (StateT PUnit ProbComp)) (· =
          Sum.inr ()) ?_ ?_ oa
      (simWithChalDigest_isQueryBoundP P isValidDhTriple pk bSim hA) ())
  · rintro (_ | ⟨⟩) hS ⟨⟩
    · cases hS
    · let _ : MeasurableSpace Bytes := ⊤
      let _ : MeasurableSpace (Bytes × Unit) := ⊤
      simp only [QueryImpl.liftTarget_apply, implReal, implLifted, OracleComp.liftM_run_StateT, bind_pure_comp]
      change measureETVDist ((·, ()) <$> sampleRandom64) ((·,
          ()) <$> (do let h ← $ᵗ (ZMod l25519); liftChalTo64 h)) ≤ _
      exact (measureETVDist_map_le _ _ (·,
          ()) Measurable.of_discrete).trans measureETVDist_sampleRandom64_liftChalTo64
  · rintro (_ | ⟨⟩) hS ⟨⟩
    · rfl
    · exact (hS rfl).elim

abbrev ChalZModSpec : OracleSpec (ℕ ⊕ Unit) := unifSpec + (Unit →ₒ ZMod l25519)

noncomputable local instance : OracleSpec.UniformAnswerMeasure (Unit →ₒ ZMod l25519) :=
  OracleSpec.UniformAnswerMeasure.ofFiniteNonempty (Unit →ₒ ZMod l25519)

@[expose] noncomputable def liftChalImpl : QueryImpl ChalDigestSpec (OracleComp ChalZModSpec)
  | .inl n  => liftM (ChalZModSpec.query (Sum.inl n))
  | .inr () => do
      let h ← liftM (ChalZModSpec.query (Sum.inr ()))
      simulateQ (QueryImpl.ofLift unifSpec (OracleComp ChalZModSpec)) (liftChalTo64 h)

noncomputable def evalChalZMod : QueryImpl ChalZModSpec ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ ZMod l25519))

theorem evalChalZMod_evalDistEq {α : Type} (oa : OracleComp ChalZModSpec α) :
    simulateQ evalChalZMod oa =ᵈ oa := by
  let _ : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq (evalDist_simulateQ_eq_of_forall _ (fun t => ?_) oa)
  rw [OracleSpec.AnswerMeasure.toMeasure_eq_uniformOn]
  rcases t with n | u
  · simp only [evalChalZMod, QueryImpl.add_apply_inl, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply]
    exact evalDist_liftM_query_uniform (spec := unifSpec) n
  · let _ : MeasurableSpace (ZMod l25519) := ⊤
    let _ : MeasurableSpace (ChalZModSpec.Range (Sum.inr u)) := ⊤
    simp only [evalChalZMod, QueryImpl.add_apply_inr, uniformSampleImpl_apply]
    exact SampleableType.evalDist_uniformSample

theorem evalChalZMod_comp_liftChalImpl : evalChalZMod ∘ₛ liftChalImpl = implLifted := by
  funext t
  rcases t with (n | ⟨⟩)
  · rw [QueryImpl.apply_compose, liftChalImpl, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, liftChalImpl, implLifted, simulateQ_bind, simulateQ_spec_query]
    change ((uniformSampleImpl (spec := (Unit →ₒ ZMod l25519))) () >>= _) = ($ᵗ (ZMod l25519) >>= _)
    rw [uniformSampleImpl_apply]
    exact bind_congr fun h => simulateQ_comp_ofLift_unif evalChalZMod
      (fun n => by change simulateQ evalChalZMod (liftM (ChalZModSpec.query (Sum.inl n))) = _; rw [simulateQ_spec_query]; rfl)
      (liftChalTo64 h)

/-! ## 2-special soundness and clamped `±a` scalar recovery -/

def sigRespBytes (sig : Bytes) : Bytes := let sRaw := sig.drop 32; sRaw.take 31 ++ [sRaw.getD 31 0 &&& 0x7F]
def sigRespScalar (sig : Bytes) : ZMod l25519 := decodeScalarBytes (fitBytesRef 32 (sigRespBytes sig))

def xeddsaVerifyChalInput? (P : Primitives) (pk m sig : Bytes) : Option Bytes :=
  if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
    match P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) with
    | none => none
    | some edPk => some (sig.take 32 ++ P.compress edPk ++ m)
  else none

def xeddsaVerifyWithDigest (P : Primitives) (pk _m sig hDigest : Bytes) : Bool :=
  if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
    match P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) with
    | none => false
    | some edPk =>
      let minusCapA := P.edNeg edPk
      let capR := sig.take 32
      let sClamped := sigRespBytes sig
      let h := P.scalarFromWide hDigest
      let sScalar := P.scalarFromBytesModOrder sClamped
      P.compress (P.doubleScalarMulBasepoint h minusCapA sScalar) == capR
  else false

theorem xeddsaVerifyRo_eq (P : Primitives) (pk m sig : Bytes) :
    xeddsaVerifyRo P pk m sig =
      match xeddsaVerifyChalInput? P pk m sig with
      | none => pure false
      | some chalIn => do
          let hDigest ← liftM (OracleSpec.query (spec := sha512RoSpec) chalIn)
          return xeddsaVerifyWithDigest P pk m sig hDigest := by
  unfold xeddsaVerifyRo xeddsaVerifyChalInput? xeddsaVerifyWithDigest sigRespBytes
  split_ifs
  · dsimp only; cases P.montToEd pk ((sig.getD 63 0 &&& 0x80) >>> 7) <;> simp
  · simp

theorem xeddsaVerifyWithDigest_spec {P : Primitives} (C : XeddsaCurveWitness P)
    {sk m sig hDigest : Bytes} (hacc : xeddsaVerifyWithDigest P (P.x25519Base sk) m sig hDigest = true) :
    sig.length = 64 ∧ ∃ y : ZMod l25519,
      (y = clampedScalarZMod sk ∨ y = -clampedScalarZMod sk) ∧
      xeddsaVerifyChalInput? P (P.x25519Base sk) m sig = some (sig.take 32 ++ C.compressEd y ++ m) ∧
      sig.take 32 = C.compressEd (decodeScalarBytes (fitBytesRef 64 hDigest) * (-y) + sigRespScalar sig) ∧
      isH1Input (sig.take 32 ++ C.compressEd y ++ m) = false ∧
      (sig.take 32 ++ C.compressEd y ++ m).drop 64 = m := by
  unfold xeddsaVerifyWithDigest at hacc
  split_ifs at hacc with hg
  have hsig_len : sig.length = 64 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact hg.1.2
  have hsb : ((sig.getD 63 0 &&& 0x80) >>> 7) = 0 ∨ ((sig.getD 63 0 &&& 0x80) >>> 7) = 1 := by
    set b := sig.getD 63 0
    simpa [UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)] using
      (by decide : ∀ i : Fin 256, ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 0 ∨ ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 1)
        ⟨b.toNat, b.toBitVec.isLt⟩
  obtain ⟨edPk, hmont, hrep⟩ := C.montToEd_base sk _ hsb
  set y : ZMod l25519 := if ((sig.getD 63 0 &&& 0x80) >>> 7) == C.edSign (clampedScalarZMod sk)
    then clampedScalarZMod sk else -clampedScalarZMod sk
  rw [hmont] at hacc
  dsimp only at hacc
  rw [beq_iff_eq] at hacc
  have hdsmb := C.dsmb_represents (decodeScalarBytes (fitBytesRef 64 hDigest)) (sigRespScalar sig)
      (C.edNeg_represents hrep)
  have hsm : encodeScalarBytes (sigRespScalar sig) = P.scalarFromBytesModOrder (sigRespBytes sig) :=
    (C.scalarMod_eq (sigRespBytes sig)).symm
  rw [← C.scalarWide_eq hDigest, hsm] at hdsmb
  have hcapR_eq : sig.take 32 =
      C.compressEd (decodeScalarBytes (fitBytesRef 64 hDigest) * (-y) + sigRespScalar sig) := by
    rw [← hacc, C.compress_of_represents hdsmb]
  have hcapR_len : (sig.take 32).length = 32 := hcapR_eq ▸ C.compressEd_len _
  refine ⟨hsig_len, y, by dsimp only [y]; split_ifs <;> simp,
    by unfold xeddsaVerifyChalInput?; rw [ite_eq_left hg, hmont]; dsimp only; rw [C.compress_of_represents hrep],
    hcapR_eq, by rw [List.append_assoc]; exact isH1Input_false_of_scalarIsInRange hcapR_len (hcapR_eq ▸ C.compressEd_inRange _),
    by exact List.drop_left' (by simp [hcapR_len, C.compressEd_len y])⟩

/-- Recovers a 32-byte clamped X25519 scalar from two signatures `(sig₁, sig₂)` and distinct
    challenges `(h₁, h₂)` in `ZMod l25519`. -/
def extractClampedKey (sig₁ sig₂ : Bytes) (h₁ h₂ : ZMod l25519) : Bytes :=
  recoverClampedScalar ((sigRespScalar sig₁ - sigRespScalar sig₂) * (h₁ - h₂)⁻¹)

/-- Two accepting verifications on `P.x25519Base sk` sharing the same challenge input under distinct
    challenges `h₁ ≠ h₂` recover `±clampedScalarZMod sk`. -/
theorem extractScalar_pm_of_two_accepts {P : Primitives} (C : XeddsaCurveWitness P)
    {sk m₁ sig₁ w₁ m₂ sig₂ w₂ : Bytes} {h₁ h₂ : ZMod l25519}
    (hacc₁ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₁ sig₁ w₁ = true)
    (hacc₂ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₂ sig₂ w₂ = true)
    (hchal : xeddsaVerifyChalInput? P (P.x25519Base sk) m₁ sig₁ =
      xeddsaVerifyChalInput? P (P.x25519Base sk) m₂ sig₂)
    (hh₁ : decodeScalarBytes (fitBytesRef 64 w₁) = h₁)
    (hh₂ : decodeScalarBytes (fitBytesRef 64 w₂) = h₂) (hne : h₁ ≠ h₂) :
    let aExt := (sigRespScalar sig₁ - sigRespScalar sig₂) * (h₁ - h₂)⁻¹
    aExt = clampedScalarZMod sk ∨ aExt = -clampedScalarZMod sk := by
  obtain ⟨hsig₁, y₁, hy₁_pm, hchal₁, hcapR₁, _, _⟩ := xeddsaVerifyWithDigest_spec C hacc₁
  obtain ⟨hsig₂, y₂, _, hchal₂, hcapR₂, _, _⟩ := xeddsaVerifyWithDigest_spec C hacc₂
  rw [hh₁] at hcapR₁
  rw [hh₂] at hcapR₂
  have hconcat : sig₁.take 32 ++ (C.compressEd y₁ ++ m₁) = sig₂.take 32 ++ (C.compressEd y₂ ++ m₂) := by
    rw [hchal₁, hchal₂] at hchal
    simpa [List.append_assoc] using Option.some.inj hchal
  have hlenR₁ : (sig₁.take 32).length = 32 := by simp [hsig₁]
  have hlenR₂ : (sig₂.take 32).length = 32 := by simp [hsig₂]
  have hR_eq : sig₁.take 32 = sig₂.take 32 := by
    simpa only [List.take_left' hlenR₁, List.take_left' hlenR₂] using congrArg (List.take 32) hconcat
  have hA_eq : C.compressEd y₁ = C.compressEd y₂ := by
    simpa only [List.drop_left' hlenR₁, List.drop_left' hlenR₂, List.take_left' (C.compressEd_len y₁),
      List.take_left' (C.compressEd_len y₂)] using congrArg (fun l => (l.drop 32).take 32) hconcat
  obtain rfl : y₁ = y₂ := C.compressEd_inj hA_eq
  have hlin : h₁ * (-y₁) + sigRespScalar sig₁ = h₂ * (-y₁) + sigRespScalar sig₂ :=
    C.compressEd_inj (by rw [← hcapR₁, ← hcapR₂, hR_eq])
  have hsub : sigRespScalar sig₁ - sigRespScalar sig₂ = (h₁ - h₂) * y₁ := by
    calc sigRespScalar sig₁ - sigRespScalar sig₂
        = (h₁ * (-y₁) + sigRespScalar sig₁) - (h₂ * (-y₁) + sigRespScalar sig₂) + (h₁ - h₂) * y₁ := by ring
      _ = (h₁ - h₂) * y₁ := by rw [hlin, sub_self, zero_add]
  dsimp only
  rwa [hsub, mul_right_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]

/-- On a successful fork of `P.x25519Base sk` against `P.x25519Base v`, `extractClampedKey` computes
    the shared secret `P.x25519 sk (P.x25519Base v)`. -/
theorem x25519_extractClampedKey_eq {P : Primitives}
    (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P)
    {sk v m₁ sig₁ w₁ m₂ sig₂ w₂ : Bytes} {h₁ h₂ : ZMod l25519}
    (hsk_len : sk.length = 32)
    (hacc₁ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₁ sig₁ w₁ = true)
    (hacc₂ : xeddsaVerifyWithDigest P (P.x25519Base sk) m₂ sig₂ w₂ = true)
    (hchal : xeddsaVerifyChalInput? P (P.x25519Base sk) m₁ sig₁ =
        xeddsaVerifyChalInput? P (P.x25519Base sk) m₂ sig₂)
    (hh₁ : decodeScalarBytes (fitBytesRef 64 w₁) = h₁)
    (hh₂ : decodeScalarBytes (fitBytesRef 64 w₂) = h₂) (hne : h₁ ≠ h₂) :
    P.x25519 (extractClampedKey sig₁ sig₂ h₁ h₂) (P.x25519Base v) = P.x25519 sk (P.x25519Base v) := by
  obtain ⟨_, hpm⟩ := recoverClampedScalar_spec (extractScalar_pm_of_two_accepts C hacc₁ hacc₂ hchal hh₁ hh₂ hne)
  exact hWF.x25519_congr_of_base_eq _ sk (P.x25519Base v) (recoverClampedScalar_length _) hsk_len
    (Or.inl (hWF.canon_base v)) (C.x25519Base_eq_of_clamped_pm _ _ hpm)

/-! ## Deterministic side-oracle commutation with `OracleComp.contextFork` -/

abbrev ForkSpec : OracleSpec (((ℕ ⊕ PrimQuery) ⊕ DdhQuery) ⊕ Unit) :=
  (PrimBaseSpec + gapDhOracleSpec) + (Unit →ₒ ZMod l25519)

@[expose] def primEval (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend q r      => P.spqrInitSend q r
  | .spqrInitRecv q m      => P.spqrInitRecv q m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

def sideImpl (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    QueryImpl ForkSpec (OracleComp ChalZModSpec)
  | .inl (.inl (.inl n))  => PFunctor.FreeM.lift (P := ChalZModSpec.toPFunctor) (Sum.inl n)
  | .inl (.inl (.inr p))  => pure (primEval P p)
  | .inl (.inr (X, Y, Z)) => pure (isValidDhTriple X Y Z)
  | .inr ()               => PFunctor.FreeM.lift (P := ChalZModSpec.toPFunctor) (Sum.inr ())

/-- Eliminates deterministic side queries from an `OracleComp ForkSpec` tree by structural
    recursion, preserving `implicit_reducible` path indices. -/
@[expose, implicit_reducible]
def elimSide (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) {α : Type} :
    OracleComp ForkSpec α → OracleComp ChalZModSpec α
  | .pure x => .pure x
  | .liftBind (.inl (.inl (.inl n))) next =>
      .liftBind (.inl n) (fun ans => elimSide P isValidDhTriple (next ans))
  | .liftBind (.inl (.inl (.inr p))) next => elimSide P isValidDhTriple (next (primEval P p))
  | .liftBind (.inl (.inr (X, Y, Z))) next => elimSide P isValidDhTriple (next (isValidDhTriple X Y Z))
  | .liftBind (.inr ()) next => .liftBind (.inr ()) (fun ans => elimSide P isValidDhTriple (next ans))

theorem simulateQ_sideImpl_eq_elimSide (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    {α : Type} (m : OracleComp ForkSpec α) :
    simulateQ (sideImpl P isValidDhTriple) m = elimSide P isValidDhTriple m := by
  change PFunctor.FreeM.liftM (sideImpl P isValidDhTriple) m = elimSide P isValidDhTriple m
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind a _ ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n)) (funext ih)
    · exact ih (primEval P p)
    · exact ih (isValidDhTriple X Y Z)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ())) (funext ih)

def answerChalOnBase : QueryImpl ForkSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))
  | .inl q  => liftM ((PrimBaseSpec + gapDhOracleSpec).query q)
  | .inr () => simulateQ (QueryImpl.ofLift unifSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))) ($ᵗ (ZMod
      l25519))

theorem evalSide_comp_answerChalOnBase (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    (primBaseImpl P + ddhImpl) ∘ₛ answerChalOnBase = evalChalZMod ∘ₛ sideImpl P isValidDhTriple := by
  intro ddhImpl
  funext t
  rcases t with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, simulateQ_spec_query]
    rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl, simulateQ_spec_query,
      simulateQ_pure]
    change primImpl P p = pure (primEval P p); cases p <;> rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl, simulateQ_spec_query,
      simulateQ_pure]
    rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, answerChalOnBase, sideImpl,
      simulateQ_comp_ofLift_unif (primBaseImpl P + ddhImpl)
        (fun n => by change simulateQ (primBaseImpl P + ddhImpl) (liftM ((PrimBaseSpec + gapDhOracleSpec).query (Sum.inl (Sum.inl n)))) = _; rw [simulateQ_spec_query]; rfl)]
    change ($ᵗ (ZMod l25519)) = simulateQ evalChalZMod (liftM (ChalZModSpec.query (Sum.inr ())))
    rw [simulateQ_spec_query]
    exact (uniformSampleImpl_apply (spec := (Unit →ₒ ZMod l25519)) ()).symm

section SideElim

attribute [local implicit_reducible] PFunctor.FreeM.bind PFunctor.FreeM.lift PFunctor.FreeM.map

private theorem contextFork_eq_bind_withPath {ι α : Type} {spec : OracleSpec ι}
    [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1))) :
    OracleComp.contextFork main qb i cf =
      PFunctor.FreeM.bind (PFunctor.FreeM.withPath main) fun path =>
        match cf (PFunctor.FreeM.output main path) with
        | none => pure none
        | some s =>
            match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with
            | none => pure none
            | some located => PFunctor.FreeM.map (OracleComp.classifyForkView main qb i cf s) located.fork := by
  unfold OracleComp.contextFork OracleComp.contextForkWitness
  rw [PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy]
  unfold PFunctor.FreeM.Cursor.filterMapLocateAndForkBy
  rw [← PFunctor.FreeM.comp_map, PFunctor.FreeM.Cursor.map_locateAndForkBy]
  refine congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.withPath main)) (funext fun path => ?_)
  rcases cf (PFunctor.FreeM.output main path) with _ | s
  · rfl
  · rcases hloc : PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with _ | located
    · simp [hloc]
    · simp only [hloc]
      refine congrArg (fun f => PFunctor.FreeM.map f located.fork) (funext fun view => ?_)
      simp only [Function.comp_apply, Option.join, Option.map]
      unfold OracleComp.acceptContextForkWitness OracleComp.classifyForkView
      split <;> split <;> simp_all; grind

@[implicit_reducible]
private def embedPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type} :
    (m : OracleComp ForkSpec α) → PFunctor.FreeM.Path (elimSide P ddh m) → PFunctor.FreeM.Path m
  | .pure _, _ => ⟨⟩
  | .liftBind (.inl (.inl (.inl _))) next, ⟨ans, suffix⟩ => ⟨ans, embedPath P ddh (next ans) suffix⟩
  | .liftBind (.inl (.inl (.inr p))) next, path => ⟨primEval P p, embedPath P ddh (next (primEval P p)) path⟩
  | .liftBind (.inl (.inr (X, Y, Z))) next, path => ⟨ddh X Y Z, embedPath P ddh (next (ddh X Y Z)) path⟩
  | .liftBind (.inr ()) next, ⟨ans, suffix⟩ => ⟨ans, embedPath P ddh (next ans) suffix⟩

private theorem elimSide_map (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α β : Type} (f : α → β) (m : OracleComp ForkSpec α) :
    elimSide P ddh (PFunctor.FreeM.map f m) = PFunctor.FreeM.map f (elimSide P ddh m) := by
  rw [← simulateQ_sideImpl_eq_elimSide, ← simulateQ_sideImpl_eq_elimSide]
  exact simulateQ_map (sideImpl P ddh) m f

private theorem elimSide_bind (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α β : Type} (m : OracleComp ForkSpec α) (f : α → OracleComp ForkSpec β) :
    elimSide P ddh (PFunctor.FreeM.bind m f) = PFunctor.FreeM.bind (elimSide P ddh m) (fun a =>
        elimSide P ddh (f a)) := by
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind a _ ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n)) (funext ih)
    · exact ih (primEval P p)
    · exact ih (ddh X Y Z)
    · exact congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ())) (funext ih)

private theorem elimSide_withPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type}
    (m : OracleComp ForkSpec α) :
    elimSide P ddh (PFunctor.FreeM.withPath m) =
      PFunctor.FreeM.map (embedPath P ddh m) (PFunctor.FreeM.withPath (elimSide P ddh m)) := by
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind a _ ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · dsimp only [PFunctor.FreeM.withPath, elimSide]
      simp only [elimSide_map, PFunctor.FreeM.map]
      refine congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n)) (funext fun ans => ?_)
      rw [ih ans, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]
      rfl
    · dsimp only [PFunctor.FreeM.withPath, elimSide]
      rw [elimSide_map, ih (primEval P p), ← PFunctor.FreeM.comp_map]
      rfl
    · dsimp only [PFunctor.FreeM.withPath, elimSide]
      rw [elimSide_map, ih (ddh X Y Z), ← PFunctor.FreeM.comp_map]
      rfl
    · dsimp only [PFunctor.FreeM.withPath, elimSide]
      simp only [elimSide_map, PFunctor.FreeM.map]
      refine congrArg (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ())) (funext fun ans => ?_)
      rw [ih ans, ← PFunctor.FreeM.comp_map, ← PFunctor.FreeM.comp_map]
      rfl

private theorem output_embedPath (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) {α : Type} :
    (m : OracleComp ForkSpec α) → (path : PFunctor.FreeM.Path (elimSide P ddh m)) →
      PFunctor.FreeM.output m (embedPath P ddh m path) = PFunctor.FreeM.output (elimSide P ddh m) path
  | .pure _, _ => rfl
  | .liftBind (.inl (.inl (.inl _))) next, ⟨ans, suffix⟩ => output_embedPath P ddh (next ans) suffix
  | .liftBind (.inl (.inl (.inr p))) next, path => output_embedPath P ddh (next (primEval P p)) path
  | .liftBind (.inl (.inr (X, Y, Z))) next, path => output_embedPath P ddh (next (ddh X Y Z)) path
  | .liftBind (.inr ()) next, ⟨ans, suffix⟩ => output_embedPath P ddh (next ans) suffix

abbrev forkQbFork (q_H : ℕ) : ForkSpec.Domain → ℕ | .inr () => q_H | _ => 0
abbrev forkQbChal (q_H : ℕ) : ChalZModSpec.Domain → ℕ | .inr () => q_H | _ => 0

private def classifyForkViewAt {ι α : Type} {spec : OracleSpec ι} [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (q_H : ℕ) (i : ι) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat)
    (view : PFunctor.FreeM.Cursor.ForkView (P := spec.toPFunctor) i main k) : Option (α × α) :=
  let x₁ := PFunctor.FreeM.output main view.firstPath
  let x₂ := PFunctor.FreeM.output main view.secondPath
  if view.firstAnswer = view.secondAnswer then none
  else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂) else none

private theorem classifyForkViewAt_comp_prependOther {ι α : Type} {spec : OracleSpec ι}
    [∀ t, DecidableEq (spec.Range t)] {i a : ι} {next : spec.Range a → OracleComp spec α}
    (hne : a ≠ i) (ans : spec.Range a) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat) :
    classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) a next) q_H i cf s k ∘
      PFunctor.FreeM.Cursor.ForkView.prependOther hne ans = classifyForkViewAt (next ans) q_H i cf s k := rfl

private theorem classifyForkViewAt_comp_prependSame {ι α : Type} {spec : OracleSpec ι}
    [∀ t, DecidableEq (spec.Range t)] {i : ι} {next : spec.Range i → OracleComp spec α}
    (ans : spec.Range i) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) (k : Nat) :
    classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i next) q_H i cf s (k + 1) ∘
      PFunctor.FreeM.Cursor.ForkView.prependSame ans = classifyForkViewAt (next ans) q_H i cf s k := rfl

private theorem located_fork_here {ι α : Type} {spec : OracleSpec ι} [∀ t, DecidableEq (spec.Range t)]
    {target : ι} (next : spec.Range target → OracleComp spec α) (ans : spec.Range target)
    (suffix : PFunctor.FreeM.Path (next ans)) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1)) :
    PFunctor.FreeM.map (P := spec.toPFunctor)
        (classifyForkViewAt (PFunctor.FreeM.liftBind (P := spec.toPFunctor) target next) q_H target cf s 0)
        (PFunctor.FreeM.Cursor.Located.here (P := spec.toPFunctor) (target := target) next ans suffix).fork =
      PFunctor.FreeM.liftBind (P := spec.toPFunctor) target (fun secondAnswer =>
        PFunctor.FreeM.map (fun secondSuffix =>
          let x₁ := PFunctor.FreeM.output (next ans) suffix
          let x₂ := PFunctor.FreeM.output (next secondAnswer) secondSuffix
          if ans = secondAnswer then none else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂) else none)
          (PFunctor.FreeM.withPath (next secondAnswer))) := by
  dsimp only [PFunctor.FreeM.Cursor.Located.fork, PFunctor.FreeM.Cursor.Located.here,
    PFunctor.FreeM.Cursor.Occurrence.resume, PFunctor.FreeM.map]
  exact congrArg _ (funext fun _ => by rw [← PFunctor.FreeM.comp_map]; rfl)

private def forkOrNoneChal {α : Type} {m : OracleComp ChalZModSpec α} {path : PFunctor.FreeM.Path m} {k : Nat}
    (f : PFunctor.FreeM.Cursor.ForkView (P := ChalZModSpec.toPFunctor) (Sum.inr ()) m k → Option (α × α)) :
    Option (PFunctor.FreeM.Cursor.Located (P := ChalZModSpec.toPFunctor) (Sum.inr ()) m path k) →
      OracleComp ChalZModSpec (Option (α × α))
  | none => pure none
  | some loc => PFunctor.FreeM.map f loc.fork

private theorem elimSide_locateAndClassify (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} [DecidableEq ForkSpec.Domain] [∀ t, DecidableEq (ForkSpec.Range t)]
    (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) (s : Fin (q_H + 1))
    (m : OracleComp ForkSpec α) (path : PFunctor.FreeM.Path (elimSide P ddh m)) (k : Nat) :
    (match PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) m (embedPath P ddh m path) k
        with
      | none => pure none
      | some loc => elimSide P ddh (PFunctor.FreeM.map (classifyForkViewAt m q_H (Sum.inr ()) cf s k) loc.fork)) =
      forkOrNoneChal (classifyForkViewAt (elimSide P ddh m) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh m) path k) :=
            by
  induction m using PFunctor.FreeM.rec generalizing k with
  | pure _ => rfl
  | liftBind a next ih =>
    rcases a with (((n | p) | ⟨X, Y, Z⟩) | ⟨⟩)
    · rcases path with ⟨ans, suffix⟩
      dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor)
          (Sum.inl n)
          (fun b => elimSide P ddh (next b))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inl n) (fun b => elimSide P ddh (next b)))
              ⟨ans, suffix⟩ k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp),
          PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih ans suffix k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next ans) (embedPath P
          ddh (next ans) suffix) k with _ | _ <;>
        rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh
            (next ans)) suffix k with _ | _
      · rfl
      all_goals (rw [h1, h2] at ih'; dsimp only [Option.map, forkOrNoneChal] at ih' ⊢; simp only [
          PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
          classifyForkViewAt_comp_prependOther]; exact ih')
    · dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (elimSide P ddh (next (primEval P p))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh
            (next (primEval P p))) path k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih (primEval P p) path k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next (primEval P p))
          (embedPath P ddh (next (primEval P p)) path) k with _ | _
      · rwa [h1] at ih'
      · rw [h1] at ih'
        dsimp only [Option.map]
        rwa [PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
            classifyForkViewAt_comp_prependOther]
    · dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (elimSide P ddh (next (ddh X Y Z))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh
            (next (ddh X Y Z))) path k)
      rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_other (by simp)]
      have ih' := ih (ddh X Y Z) path k
      rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next (ddh X Y Z))
          (embedPath P ddh (next (ddh X Y Z)) path) k with _ | _
      · rwa [h1] at ih'
      · rw [h1] at ih'
        dsimp only [Option.map]
        rwa [PFunctor.FreeM.Cursor.Located.fork_prependOther, ← PFunctor.FreeM.comp_map,
            classifyForkViewAt_comp_prependOther]
    · rcases path with ⟨ans, suffix⟩
      dsimp only [embedPath]
      change _ = forkOrNoneChal (classifyForkViewAt (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor)
          (Sum.inr ())
          (fun b => elimSide P ddh (next b))) q_H (Sum.inr ()) cf s k)
        (PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ())
          (PFunctor.FreeM.liftBind (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (fun b => elimSide P ddh (next b)))
              ⟨ans, suffix⟩ k)
      cases k with
      | zero =>
        rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_same_zero, PFunctor.FreeM.Cursor.locateAt?_liftBind_same_zero]
        dsimp only [forkOrNoneChal]
        rw [located_fork_here, located_fork_here]
        dsimp only [elimSide]
        refine congrArg _ (funext fun secondAnswer => ?_)
        rw [elimSide_map, elimSide_withPath, ← PFunctor.FreeM.comp_map]
        refine congrArg (fun f =>
            PFunctor.FreeM.map f (PFunctor.FreeM.withPath (elimSide P ddh (next secondAnswer)))) (funext fun _ =>
                ?_)
        dsimp only [Function.comp_apply]; by_cases hEq : ans = secondAnswer <;> simp [hEq, output_embedPath]
      | succ k =>
        rw [PFunctor.FreeM.Cursor.locateAt?_liftBind_same_succ, PFunctor.FreeM.Cursor.locateAt?_liftBind_same_succ]
        have ih' := ih ans suffix k
        rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) (next ans) (embedPath P
            ddh (next ans) suffix) k with _ | _ <;>
          rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh
              (next ans)) suffix k with _ | _
        · rfl
        all_goals (rw [h1, h2] at ih'; dsimp only [Option.map, forkOrNoneChal] at ih' ⊢; simp only [
            PFunctor.FreeM.Cursor.Located.fork_prependSame, ← PFunctor.FreeM.comp_map,
            classifyForkViewAt_comp_prependSame]; exact ih')

/-- Evaluating deterministic side queries via `elimSide` commutes with `OracleComp.contextFork` at
    the challenge oracle `.inr ()`. -/
theorem elimSide_contextFork_eq (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α : Type} [DecidableEq ForkSpec.Domain] [∀ t, DecidableEq (ForkSpec.Range t)]
    (main : OracleComp ForkSpec α) (q_H : ℕ) (cf : α → Option (Fin (q_H + 1))) :
    simulateQ (sideImpl P ddh) (OracleComp.contextFork main (forkQbFork q_H) (Sum.inr ()) cf) =
      OracleComp.contextFork (elimSide P ddh main) (forkQbChal q_H) (Sum.inr ()) cf := by
  rw [simulateQ_sideImpl_eq_elimSide, contextFork_eq_bind_withPath, contextFork_eq_bind_withPath,
    elimSide_bind, elimSide_withPath, ← PFunctor.FreeM.bind_pure_comp, PFunctor.FreeM.bind_assoc]
  refine congrArg _ (funext fun path => ?_)
  simp only [Function.comp_apply, PFunctor.FreeM.pure_bind, output_embedPath]
  rcases cf (PFunctor.FreeM.output (elimSide P ddh main) path) with _ | s
  · rfl
  · dsimp only
    have hcfv₁ : OracleComp.classifyForkView main (forkQbFork q_H) (Sum.inr ()) cf s =
        classifyForkViewAt main q_H (Sum.inr ()) cf s s.val := by
      funext v
      simp [OracleComp.classifyForkView, classifyForkViewAt]
    have hcfv₂ : OracleComp.classifyForkView (elimSide P ddh main) (forkQbChal q_H) (Sum.inr ()) cf s =
        classifyForkViewAt (elimSide P ddh main) q_H (Sum.inr ()) cf s s.val := by
      funext v
      simp [OracleComp.classifyForkView, classifyForkViewAt]
    have h := elimSide_locateAndClassify P ddh q_H cf s main path s.val
    rcases h1 : PFunctor.FreeM.Cursor.locateAt? (P := ForkSpec.toPFunctor) (Sum.inr ()) main (embedPath P ddh main
        path) s.val with _ | _ <;>
      rcases h2 : PFunctor.FreeM.Cursor.locateAt? (P := ChalZModSpec.toPFunctor) (Sum.inr ()) (elimSide P ddh main)
          path s.val with _ | _
    · rfl
    · rw [h1, h2] at h
      dsimp only [forkOrNoneChal] at h ⊢
      rw [hcfv₂]
      exact h
    · rw [h1, h2] at h
      dsimp only [forkOrNoneChal] at h ⊢
      rw [hcfv₁]
      exact h
    · rw [h1, h2] at h
      dsimp only [forkOrNoneChal] at h ⊢
      rw [hcfv₁, hcfv₂]
      exact h

end SideElim

/-! ## Trace packaging and fork-transcript invariants -/

/-- Transcript returned by a single simulated-signing EUF-CMA execution inside `contextFork`. -/
structure Trace where
  mStar     : Bytes
  sigStar   : Bytes
  wStar     : Bytes
  targetKey : Bytes
  accepted  : Bool
  queryLog  : List Bytes
  deriving DecidableEq

@[expose] def Trace.hUsed (tr : Trace) : ZMod l25519 := decodeScalarBytes (fitBytesRef 64 tr.wStar)

/-- Fork-index selector locating `tr.targetKey` in `tr.queryLog` when `tr.accepted = true`. -/
def forkPoint (q_H : ℕ) (tr : Trace) : Option (Fin (q_H + 1)) :=
  if tr.accepted then
    if tr.targetKey ∈ tr.queryLog then
      let idx := tr.queryLog.findIdx (· == tr.targetKey)
      if hidx : idx < q_H + 1 then some ⟨idx, hidx⟩ else none
    else none
  else none

private theorem accepted_of_forkPoint_eq_some {q_H : ℕ} {tr : Trace} {s : Fin (q_H + 1)}
    (hs : forkPoint q_H tr = some s) : tr.accepted = true := by simp_all [forkPoint]

private theorem forkPoint_getElem?_eq_some_target {q_H : ℕ} {tr : Trace} {s : Fin (q_H + 1)}
    (hs : forkPoint q_H tr = some s) : tr.queryLog[s.val]? = some tr.targetKey := by grind [forkPoint]

abbrev SimState3 : Type := List Bytes × sha512RoSpec.QueryCache × List Bytes
abbrev ProgSignQuery : Type := ZMod l25519 × Bytes × Bytes
abbrev ProgSignSpec : OracleSpec ProgSignQuery := ProgSignQuery →ₒ Bytes
abbrev InnerSpec : OracleSpec ((ℕ ⊕ ProgSignQuery) ⊕ Bytes) := (unifSpec + ProgSignSpec) + sha512RoSpec

def progSignStep (P : Primitives) (pk : Bytes) (bSim : UInt8) (q : ProgSignQuery) (st : SimState3) :
    Bytes × SimState3 :=
  let (sVal, m, hDigest) := q
  let (msgs, cache, qlog) := st
  let edPk := (P.montToEd pk bSim).getD (edDummy P)
  let capA := P.compress edPk
  let minusCapA := P.edNeg edPk
  let h := P.scalarFromWide hDigest
  let s := encodeScalarBytes sVal
  let capR := P.compress (P.doubleScalarMulBasepoint h minusCapA s)
  let signBitByte : UInt8 := (bSim &&& 1) <<< 7
  let sig := capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte]
  let cache' := match cache (capR ++ capA ++ m) with
    | some _ => cache
    | none   => cache.cacheQuery (capR ++ capA ++ m) hDigest
  (sig, (m :: msgs, cache', qlog))

private theorem progSignStep_invariants {P : Primitives} (C : XeddsaCurveWitness P)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (q : ProgSignQuery) (st : SimState3) :
    let st' := (progSignStep P (P.x25519Base sk) bSim q st).2
    st'.2.2 = st.2.2 ∧ st.2.1 ≤ st'.2.1 ∧ (∀ msg ∈ st.1, msg ∈ st'.1) ∧
      (∀ bs w, st'.2.1 bs = some w → st.2.1 bs = some w ∨ bs.drop 64 ∈ st'.1) := by
  rcases q with ⟨sVal, m, hDigest⟩
  rcases st with ⟨msgs, cache, qlog⟩
  dsimp only [progSignStep]
  obtain ⟨edPk, hmont, hrep⟩ := C.montToEd_base sk bSim hbSim
  have hed : (P.montToEd (P.x25519Base sk) bSim).getD (edDummy P) = edPk := by simp [hmont]
  have hcapA_len : (P.compress edPk).length = 32 := by
    rw [C.compress_of_represents hrep]
    exact C.compressEd_len _
  have hcapR_len :
      (P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
          (encodeScalarBytes sVal))).length = 32 := by
    rw [C.scalarWide_eq hDigest, C.compress_of_represents (C.dsmb_represents _ sVal (C.edNeg_represents hrep))]
    exact C.compressEd_len _
  rw [hed]
  set k := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk) (encodeScalarBytes
      sVal)) ++ P.compress edPk ++ m
  have hdrop64 : k.drop 64 = m := List.drop_left' (by simp [hcapR_len, hcapA_len])
  refine ⟨rfl, fun bs w hw => ?_, fun _ hm => List.mem_cons_of_mem m hm, fun bs w hw => ?_⟩
  · cases hc : cache k with
    | some _ => simpa [hc] using hw
    | none =>
      dsimp only
      by_cases heq : bs = k
      · subst heq
        rw [hc] at hw
        cases hw
      · simpa [QueryCache.cacheQuery_of_ne cache hDigest heq] using hw
  · cases hc : cache k with
    | some _ => exact Or.inl (by simpa [hc] using hw)
    | none =>
      simp only [hc] at hw
      by_cases heq : bs = k
      · subst heq
        exact Or.inr (hdrop64 ▸ List.mem_cons_self)
      · rw [QueryCache.cacheQuery_of_ne cache hDigest heq] at hw
        exact Or.inl hw

noncomputable def liftUnifChal {α : Type} (oa : ProbComp α) : OracleComp ChalZModSpec α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp ChalZModSpec)) oa

def liftUnifFork {α : Type} (oa : ProbComp α) : OracleComp ForkSpec α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp ForkSpec)) oa

private theorem elimSide_monad_bind (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    {α β : Type} (m : OracleComp ForkSpec α) (f : α → OracleComp ForkSpec β) :
    elimSide P ddh (m >>= f) = (elimSide P ddh m >>= fun a => elimSide P ddh (f a)) := by
  rw [← simulateQ_sideImpl_eq_elimSide, simulateQ_bind]
  simp only [simulateQ_sideImpl_eq_elimSide]

private theorem elimSide_liftUnifFork (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) {α : Type} (oa : ProbComp α) :
    elimSide P ddh (liftUnifFork oa) = liftUnifChal oa := by
  rw [← simulateQ_sideImpl_eq_elimSide]
  unfold liftUnifFork liftUnifChal
  rw [← QueryImpl.simulateQ_compose]
  congr 1

private theorem simulateQ_liftChalImpl_liftProbToChal {α : Type} (oa : ProbComp α) :
    simulateQ liftChalImpl (liftProbToChal oa) = liftUnifChal oa := by
  unfold liftProbToChal liftUnifChal
  rw [← QueryImpl.simulateQ_compose]
  congr 1

noncomputable def trackedRoImpl3 : QueryImpl sha512RoSpec (StateT SimState3 (OracleComp ChalZModSpec)) :=
  fun bs => do
    let (msgs, cache, qlog) ← get
    match cache bs with
    | some w => pure w
    | none =>
      if isH1Input bs then
        let w ← liftM (m := OracleComp ChalZModSpec) (liftUnifChal sampleRandom64)
        set (msgs, cache.cacheQuery bs w, qlog)
        pure w
      else
        let h ← liftM (m := OracleComp ChalZModSpec) (ChalZModSpec.query (Sum.inr ()))
        let w ← liftM (m := OracleComp ChalZModSpec) (liftUnifChal (liftChalTo64 h))
        set (msgs, cache.cacheQuery bs w, qlog ++ [bs])
        pure w

noncomputable def trackedInnerImpl (P : Primitives) (pk : Bytes) (bSim : UInt8) :
    QueryImpl InnerSpec (StateT SimState3 (OracleComp ChalZModSpec)) :=
  (((QueryImpl.ofLift unifSpec (OracleComp ChalZModSpec)).liftTarget (StateT SimState3 (OracleComp ChalZModSpec)))
      +
    (fun q => StateT.mk fun st => pure (progSignStep P pk bSim q st) :
      QueryImpl ProgSignSpec (StateT SimState3 (OracleComp ChalZModSpec)))) + trackedRoImpl3

noncomputable def advToInnerImpl (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    QueryImpl XeddsaRomOracleSpec (OracleComp InnerSpec)
  | .inl (.inl (.inl n)) => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))
  | .inl (.inl (.inr p)) => simulateQ (fun bs => liftM (InnerSpec.query (Sum.inr bs))) (primRoStep P p)
  | .inl (.inr bs) => liftM (InnerSpec.query (Sum.inr bs))
  | .inr (.inl (.sign m)) => do
      let sVal ← simulateQ (fun n => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))) ($ᵗ (ZMod l25519))
      let hDigest ← simulateQ (fun n => liftM (InnerSpec.query (Sum.inl (Sum.inl n)))) sampleRandom64
      liftM (InnerSpec.query (Sum.inl (Sum.inr (sVal, m, hDigest))))
  | .inr (.inr (X, Y, Z)) => pure (isValidDhTriple X Y Z)

noncomputable def innerFull (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (A : GapSigEufCmaRoAdv) : OracleComp InnerSpec (Bytes × Bytes × Option Bytes) := do
  let (mStar, sigStar) ← simulateQ (advToInnerImpl P isValidDhTriple) (A.run pk)
  match xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => pure (mStar, sigStar, none)
  | some chalIn =>
      let wStar ← liftM (InnerSpec.query (Sum.inr chalIn))
      pure (mStar, sigStar, some wStar)

def buildTrace (P : Primitives) (pk : Bytes) : (Bytes × Bytes × Option Bytes) × SimState3 → Trace
  | ((mStar, sigStar, none), (_, _, qlog)) =>
      { mStar, sigStar, wStar := [], targetKey := [], accepted := false, queryLog := qlog }
  | ((mStar, sigStar, some wStar), (msgs, _, qlog)) =>
      let chalIn := (xeddsaVerifyChalInput? P pk mStar sigStar).getD []
      let ok := xeddsaVerifyWithDigest P pk mStar sigStar wStar
      { mStar, sigStar, wStar, targetKey := chalIn, accepted := (ok && decide (mStar ∉ msgs)), queryLog := qlog }

/-- Simulated-signing EUF-CMA trace computation over `ChalZModSpec`. -/
noncomputable def wrappedTrace (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : OracleComp ChalZModSpec Trace :=
  buildTrace P pk <$> (simulateQ (trackedInnerImpl P pk bSim) (innerFull P isValidDhTriple pk A)).run ([], ∅, [])

def rawRoImpl3 : QueryImpl sha512RoSpec (StateT SimState3 (OracleComp ForkSpec)) :=
  fun bs => do
    let (msgs, cache, qlog) ← get
    match cache bs with
    | some w => pure w
    | none =>
      if isH1Input bs then
        let w ← liftM (m := OracleComp ForkSpec) (liftUnifFork sampleRandom64)
        set (msgs, cache.cacheQuery bs w, qlog)
        pure w
      else
        let h ← liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inr ()))
        let w ← liftM (m := OracleComp ForkSpec) (liftUnifFork (liftChalTo64 h))
        set (msgs, cache.cacheQuery bs w, qlog ++ [bs])
        pure w

def rawPrimImpl3 (P : Primitives) : QueryImpl primSpec (StateT SimState3 (OracleComp ForkSpec))
  | .sigSign sk m rand  => simulateQ rawRoImpl3 (xeddsaSignRo P sk m rand)
  | .sigVerify pk m sig => simulateQ rawRoImpl3 (xeddsaVerifyRo P pk m sig)
  | q                   => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inl (Sum.inr q))))

def rawAdvImpl (P : Primitives) (pk : Bytes) (bSim : UInt8) :
    QueryImpl XeddsaRomOracleSpec (StateT SimState3 (OracleComp ForkSpec))
  | .inl (.inl (.inl n)) => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inl (Sum.inl n))))
  | .inl (.inl (.inr p)) => rawPrimImpl3 P p
  | .inl (.inr bs) => rawRoImpl3 bs
  | .inr (.inl (.sign m)) => do
      let sVal ← liftM (m := OracleComp ForkSpec) (liftUnifFork ($ᵗ (ZMod l25519)))
      let hDigest ← liftM (m := OracleComp ForkSpec) (liftUnifFork sampleRandom64)
      StateT.mk fun st => pure (progSignStep P pk bSim (sVal, m, hDigest) st)
  | .inr (.inr (X, Y, Z)) => liftM (m := OracleComp ForkSpec) (ForkSpec.query (Sum.inl (Sum.inr (X, Y, Z))))

def rawFull (P : Primitives) (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    StateT SimState3 (OracleComp ForkSpec) (Bytes × Bytes × Option Bytes) := do
  let out ← simulateQ (rawAdvImpl P pk bSim) (A.run pk)
  match xeddsaVerifyChalInput? P pk out.1 out.2 with
  | none => pure (out.1, out.2, none)
  | some chalIn =>
      let wStar ← rawRoImpl3 chalIn
      pure (out.1, out.2, some wStar)

/-- Live simulated-signing EUF-CMA trace computation over `ForkSpec` executed inside `forkGapDhAdv`
    via `OracleComp.contextFork`. -/
def rawTrace (P : Primitives) (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : OracleComp ForkSpec Trace :=
  buildTrace P pk <$> (rawFull P pk bSim A).run ([], ∅, [])

private theorem elimSide_rawRoImpl3_run (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (bs : Bytes) (st : SimState3) : elimSide P ddh ((rawRoImpl3 bs).run st) = (trackedRoImpl3 bs).run st := by
  rcases st with ⟨msgs, cache, qlog⟩
  unfold rawRoImpl3 trackedRoImpl3
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cache bs with
  | some _ => rfl
  | none =>
    dsimp only; split_ifs <;>
      simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, elimSide_monad_bind, elimSide_liftUnifFork]
    · rfl
    · rw [show elimSide P ddh (liftM (ForkSpec.query (Sum.inr ()))) = liftM (ChalZModSpec.query (Sum.inr ())) by
        rw [← simulateQ_sideImpl_eq_elimSide]
        exact simulateQ_spec_query (sideImpl P ddh) _]
      rfl

private theorem simulateQ_trackedInnerImpl_liftRo {α : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (oa : OracleComp sha512RoSpec α) (st : SimState3) :
    (simulateQ (trackedInnerImpl P pk bSim) (simulateQ (fun bs => liftM (InnerSpec.query (Sum.inr bs))) oa)).run st
        =
      (simulateQ trackedRoImpl3 oa).run st := by
  rw [← QueryImpl.simulateQ_compose]
  congr 2
  funext bs
  rw [QueryImpl.apply_compose, simulateQ_spec_query]
  rfl

private theorem simulateQ_trackedInnerImpl_liftUnif {α : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (oa : ProbComp α) (st : SimState3) :
    (simulateQ (trackedInnerImpl P pk bSim) (simulateQ (fun n => liftM (InnerSpec.query (Sum.inl (Sum.inl n))))
        oa)).run st =
      (do let u ← liftUnifChal oa; pure (u, st)) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => simp [liftUnifChal, simulateQ_pure]
  | query_bind n _ ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inl n))).run st >>= _) =
      ((liftM (ChalZModSpec.query (Sum.inl n)) >>= fun u => liftUnifChal _) >>= fun u => pure (u, st))
    simp only [trackedInnerImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
    exact bind_congr fun u => ih u st

theorem elimSide_rawTrace_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    elimSide P isValidDhTriple (rawTrace P pk bSim A) = wrappedTrace P isValidDhTriple pk bSim A := by
  have hro : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) st,
      elimSide P isValidDhTriple ((simulateQ rawRoImpl3 oa).run st) = (simulateQ trackedRoImpl3 oa).run st := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        rfl
    | query_bind bs _ ih =>
      intro st
      rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind,
        elimSide_monad_bind, elimSide_rawRoImpl3_run]; exact bind_congr fun z => ih z.1 z.2
  have hstep : ∀ t st, elimSide P isValidDhTriple (((rawAdvImpl P pk bSim) t).run st) =
      ((simulateQ (trackedInnerImpl P pk bSim) (advToInnerImpl P isValidDhTriple t)).run st) := by
    intro t st
    rcases t with (((n | p) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
    · simp only [rawAdvImpl, advToInnerImpl, OracleComp.liftM_run_StateT, simulateQ_spec_query, trackedInnerImpl,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, elimSide_monad_bind]; rfl
    · cases p <;> first
        | (simp only [rawAdvImpl, rawPrimImpl3, advToInnerImpl, primRoStep, simulateQ_trackedInnerImpl_liftRo,
            hro]; done)
        | (simp only [rawAdvImpl, rawPrimImpl3, advToInnerImpl, primRoStep, OracleComp.liftM_run_StateT,
            simulateQ_pure, StateT.run_pure, elimSide_monad_bind]; rfl)
    · simp only [rawAdvImpl, advToInnerImpl, simulateQ_spec_query, trackedInnerImpl, QueryImpl.add_apply_inr]
      exact elimSide_rawRoImpl3_run P isValidDhTriple bs st
    · simp only [rawAdvImpl, advToInnerImpl, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_mk,
        simulateQ_bind, bind_assoc, pure_bind, simulateQ_spec_query,
        elimSide_monad_bind, elimSide_liftUnifFork, trackedInnerImpl, QueryImpl.add_apply_inl,
            QueryImpl.add_apply_inr]
      rfl
    · simp only [rawAdvImpl, advToInnerImpl, OracleComp.liftM_run_StateT, simulateQ_pure, StateT.run_pure,
        elimSide_monad_bind]
      rfl
  have hrun : ∀ {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) st,
      elimSide P isValidDhTriple ((simulateQ (rawAdvImpl P pk bSim) oa).run st) =
        (simulateQ (trackedInnerImpl P pk bSim) (simulateQ (advToInnerImpl P isValidDhTriple) oa)).run st := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        rfl
    | query_bind t _ ih =>
      intro st
      rw [OracleComp.run_simulateQ_query_bind, simulateQ_query_bind, simulateQ_bind, StateT.run_bind,
        elimSide_monad_bind, hstep t st]; exact bind_congr fun z => ih z.1 z.2
  unfold rawTrace wrappedTrace rawFull innerFull
  simp only [map_eq_bind_pure_comp, Function.comp_def, elimSide_monad_bind, simulateQ_bind, StateT.run_bind,
      bind_assoc]
  rw [hrun (A.run pk) ([], ∅, [])]
  refine bind_congr fun ⟨⟨mStar, sigStar⟩, st₁⟩ => ?_
  dsimp only
  cases xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => rfl
  | some chalIn =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, trackedInnerImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, elimSide_monad_bind, elimSide_rawRoImpl3_run]; rfl

private theorem proj_trackedRoImpl3_run (bs : Bytes) (st : SimState3) :
    (fun z : Bytes × SimState3 => (z.1, z.2.2.1)) <$> (trackedRoImpl3 bs).run st =
      simulateQ liftChalImpl ((splitRoImpl bs).run st.2.1) := by
  rcases st with ⟨msgs, cache, qlog⟩
  unfold trackedRoImpl3 splitRoImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, QueryImpl.withCaching_apply]
  cases cache bs with
  | some _ => simp [simulateQ_pure]
  | none =>
    dsimp only [splitRoBaseImpl]; split_ifs <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, StateT.run_modifyGet,
          OracleComp.liftM_run_StateT,
        bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, simulateQ_liftChalImpl_liftProbToChal, liftChalImpl, liftUnifChal]

private theorem trackedRoImpl3_msgs_eq {bs : Bytes} {st : SimState3} {z : Bytes × SimState3}
    (hz : z ∈ support ((trackedRoImpl3 bs).run st)) : z.2.1 = st.1 := by
  rcases st with ⟨m₀, c₀, l₀⟩
  unfold trackedRoImpl3 at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hc : c₀ bs with
  | some _ =>
      simp only [hc, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | none =>
    simp only [hc] at hz
    split_ifs at hz
    · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      rfl
    · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, _, _, rfl⟩ := hz
      rfl

private theorem map_congr_support {α β : Type} {oa : OracleComp ChalZModSpec α} {f g : α → β}
    (h : ∀ a ∈ support oa, f a = g a) : f <$> oa = g <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [h x (by simp)]
  | query_bind _ _ ih =>
    simp only [map_bind]
    exact bind_congr fun u => ih u fun a ha =>
        h a (by rw [support_bind]; simp only [Set.mem_iUnion]; exact ⟨u, by simp, ha⟩)

theorem map_accepted_wrappedTrace_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) :
    (fun tr => tr.accepted) <$> wrappedTrace P isValidDhTriple pk bSim A =
      simulateQ liftChalImpl (simWithChalDigest P isValidDhTriple pk bSim A) := by
  have hprojRo : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) st,
      (fun z : α × SimState3 => (z.1, z.2.2.1)) <$> (simulateQ trackedRoImpl3 oa).run st =
        simulateQ liftChalImpl ((simulateQ splitRoImpl oa).run st.2.1) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        simp [simulateQ_pure]
    | query_bind bs _ ih =>
      intro st
      rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind, simulateQ_bind,
        map_bind, ← proj_trackedRoImpl3_run bs st, bind_map_left]; exact bind_congr fun z => ih z.1 z.2
  have hmsgsRo : ∀ {α : Type} {oa : OracleComp sha512RoSpec α} {st : SimState3} {z : α × SimState3},
      z ∈ support ((simulateQ trackedRoImpl3 oa).run st) → z.2.1 = st.1 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro _ _ hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl
    | query_bind bs _ ih =>
      intro st z hz
      simp only [OracleComp.run_simulateQ_query_bind, support_bind, Set.mem_iUnion] at hz
      obtain ⟨z₁, hz₁, hz₂⟩ := hz
      exact (ih z₁.1 hz₂).trans (trackedRoImpl3_msgs_eq hz₁)
  let proj {α : Type} : α × SimState3 → (α × List Bytes) × sha512RoSpec.QueryCache :=
      fun z => ((z.1, z.2.1), z.2.2.1)
  let sigImplC : QueryImpl sigOracleSpec (StateT (List Bytes) ChalRoComp) :=
    fun (.sign m) =>
        do let sig ← liftM (m := ChalRoComp) (xeddsaSimSignChal P pk bSim m); modify (m :: ·); return sig
  let ddhImplC : QueryImpl gapDhOracleSpec (StateT (List Bytes) ChalRoComp) :=
      fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImplC := (primBaseSplitRoImpl P).liftTarget (StateT (List Bytes) ChalRoComp) + (sigImplC + ddhImplC)
  have hbp {α β : Type} (m : OracleComp ChalZModSpec α) (f : α → β) : (m >>= fun x => pure (f x)) = f <$> m := by
    simp [map_eq_bind_pure_comp]
  have hstep : ∀ t st,
      proj <$> ((simulateQ (trackedInnerImpl P pk bSim) (advToInnerImpl P isValidDhTriple t)).run st) =
      simulateQ liftChalImpl (((fullImplC t).run st.1).run st.2.1) := by
    intro t ⟨msgs, cache, qlog⟩
    rcases t with (((n | p) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
    · simp only [advToInnerImpl, simulateQ_spec_query, trackedInnerImpl, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, OracleComp.liftM_run_StateT, fullImplC,
        primBaseSplitRoImpl, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
        simulateQ_pure, map_eq_bind_pure_comp, Function.comp_apply, proj]
      change (_ >>= _) = (simulateQ liftChalImpl (liftM (ChalDigestSpec.query (Sum.inl n))) >>= _)
      rw [simulateQ_spec_query]
      rfl
    · simp only [advToInnerImpl, simulateQ_trackedInnerImpl_liftRo, fullImplC, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, primBaseSplitRoImpl, QueryImpl.add_apply_inr, OracleComp.liftM_run_StateT,
        StateT.run_bind, StateT.run_pure, primSplitRoImpl, simulateQ_bind, simulateQ_pure]
      rw [hbp, ← hprojRo (primRoStep P p) (msgs, cache, qlog), Functor.map_map]
      exact map_congr_support fun z hz => by simp [proj, hmsgsRo hz]
    · simp only [advToInnerImpl, simulateQ_spec_query, trackedInnerImpl, QueryImpl.add_apply_inr, fullImplC,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseSplitRoImpl, OracleComp.liftM_run_StateT,
        StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      rw [hbp, ← proj_trackedRoImpl3_run bs (msgs, cache, qlog), Functor.map_map]
      exact map_congr_support fun z hz => by simp [proj, trackedRoImpl3_msgs_eq hz]
    · simp only [advToInnerImpl, simulateQ_bind, StateT.run_bind, simulateQ_trackedInnerImpl_liftUnif,
        bind_assoc, pure_bind, simulateQ_spec_query, map_eq_bind_pure_comp]
      simp only [fullImplC, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImplC,
        xeddsaSimSignChal, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify, StateT.run_pure,
        simulateQ_bind, simulateQ_pure, simulateQ_liftChalImpl_liftProbToChal, trackedInnerImpl, StateT.run_mk,
        bind_assoc, pure_bind, Function.comp_apply, proj, progSignStep]
    · simp [advToInnerImpl, fullImplC, ddhImplC, simulateQ_pure, proj]
  have hrun : ∀ {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) st,
      proj <$> ((simulateQ (trackedInnerImpl P pk bSim) (simulateQ (advToInnerImpl P isValidDhTriple) oa)).run st)
          =
        simulateQ liftChalImpl (((simulateQ fullImplC oa).run st.1).run st.2.1) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        simp [simulateQ_pure, proj]
    | query_bind t _ ih =>
      intro st
      rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, OracleComp.run_simulateQ_query_bind,
        StateT.run_bind, simulateQ_bind, map_bind, ← hstep t st, bind_map_left]; exact bind_congr fun z =>
            ih z.1 z.2
  unfold wrappedTrace innerFull simWithChalDigest
  simp only [Functor.map_map, StateT.run'_eq, simulateQ_map, StateT.run_bind, StateT.run_pure, simulateQ_bind,
      simulateQ_pure]
  rw [map_bind]
  conv_rhs => rw [map_bind]
  change (_ >>= _) = (simulateQ liftChalImpl (((simulateQ fullImplC (A.run pk)).run []).run ∅) >>= _)
  rw [← hrun (A.run pk) ([], ∅, []), bind_map_left]
  refine bind_congr fun ⟨⟨mStar, sigStar⟩, ⟨msgs, cache, qlog⟩⟩ => ?_
  dsimp only [proj]
  rw [xeddsaVerifyRo_eq]
  cases hchal : xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => simp [buildTrace, simulateQ_pure]
  | some chalIn =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, trackedInnerImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
    rw [hbp, hbp, ← proj_trackedRoImpl3_run chalIn (msgs, cache, qlog)]
    simp only [Functor.map_map]
    exact map_congr_support fun z hz => by simp [buildTrace, hchal, trackedRoImpl3_msgs_eq hz]

theorem wrappedTrace_isQueryBoundP (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (wrappedTrace P isValidDhTriple pk bSim A)
      (· = Sum.inr ()) (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign + 1) := by
  have hlift : ∀ {α : Type} {oa : OracleComp ChalDigestSpec α} {n : ℕ},
      OracleComp.IsQueryBoundP oa (· = Sum.inr ()) n →
          OracleComp.IsQueryBoundP (simulateQ liftChalImpl oa) (· = Sum.inr ()) n := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro _ _
        simp [simulateQ_pure]
    | query_bind t _ ih =>
      intro n h
      rw [OracleComp.isQueryBoundP_query_bind_iff] at h
      rcases t with (k | ⟨⟩)
      · simp only [simulateQ_bind, simulateQ_spec_query, liftChalImpl]
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun u => ih u (by simpa using h.2 u)⟩
      · have hpos : 0 < n := h.1.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, liftChalImpl, bind_assoc]
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hpos, fun hchal => ?_⟩
        simp only [↓reduceIte]
        exact (OracleComp.isQueryBoundP_bind (n := 0) (m := n - 1)
          (isQueryBoundP_ofLift_unif (liftChalTo64 hchal) _ fun k => by
            change OracleComp.IsQueryBoundP (liftM (ChalZModSpec.query (Sum.inl k))) _ 0
            simp [OracleComp.isQueryBoundP_query_iff])
          fun w _ => ih w (by simpa using h.2 w)).mono (by omega)
  rw [← OracleComp.isQueryBoundP_map_iff (f := Trace.accepted), map_accepted_wrappedTrace_eq]
  exact hlift (simWithChalDigest_isQueryBoundP P isValidDhTriple pk bSim hA)

def isForkDdhQuery : ForkSpec.Domain → Bool | .inl (.inr _) => true | _ => false
def isForkPrimQuery : ForkSpec.Domain → Bool | .inl (.inl (.inr _)) => true | _ => false

private theorem rawTrace_isQueryBoundP_gen (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (A : GapSigEufCmaRoAdv) {pIn : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred pIn]
    {pOut : ForkSpec.Domain → Prop} [DecidablePred pOut] {n : ℕ}
    (hA : OracleComp.IsQueryBoundP (A.run pk) pIn n)
    (hunif : ∀ k, ¬ pOut (.inl (.inl (.inl k)))) (hchal : ¬ pOut (.inr ()))
    (hprim : ∀ pq, pOut (.inl (.inl (.inr pq))) → pIn (.inl (.inl (.inr pq))))
    (hddh : ∀ dq, pOut (.inl (.inr dq)) → pIn (.inr (.inr dq))) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) pOut n := by
  have hliftU : ∀ {α : Type} (oa : ProbComp α), OracleComp.IsQueryBoundP (liftUnifFork oa) pOut 0 := fun oa =>
    isQueryBoundP_ofLift_unif oa pOut fun k => by
      change OracleComp.IsQueryBoundP (liftM (ForkSpec.query (.inl (.inl (.inl k))))) pOut 0
      simp [OracleComp.isQueryBoundP_query_iff, hunif k]
  have hro : ∀ bs st, OracleComp.IsQueryBoundP ((rawRoImpl3 bs).run st) pOut 0 := fun bs ⟨msgs, cache, qlog⟩ => by
    unfold rawRoImpl3
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cache bs with
    | some _ => simp
    | none =>
      dsimp only
      split_ifs
      · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc,
          pure_bind]
        exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU sampleRandom64) fun _ _ =>
            by simp).mono (by omega)
      · simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure, bind_assoc,
          pure_bind]
        change OracleComp.IsQueryBoundP (liftM (ForkSpec.query (Sum.inr ())) >>= _) pOut 0
        rw [OracleComp.isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl hchal, fun h => by
          simp only [hchal, ↓reduceIte]
          exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU (liftChalTo64 h)) fun _ _ =>
              by simp).mono (by omega)⟩
  have hroSim : ∀ {α : Type} (oa : OracleComp sha512RoSpec α) st,
      OracleComp.IsQueryBoundP ((simulateQ rawRoImpl3 oa).run st) pOut 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        simp [simulateQ_pure]
    | query_bind bs _ ih =>
      intro st
      rw [OracleComp.run_simulateQ_query_bind]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hro bs st) fun z _ => ih z.1 z.2).mono (by omega)
  have hrun : ∀ {α : Type} {oa : OracleComp XeddsaRomOracleSpec α} {m : ℕ},
      OracleComp.IsQueryBoundP oa pIn m →
          ∀ st, OracleComp.IsQueryBoundP ((simulateQ (rawAdvImpl P pk bSim) oa).run st) pOut m := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intros
        simp [simulateQ_pure]
    | query_bind t _ ih =>
      intro m hm st
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hm
      rw [OracleComp.run_simulateQ_query_bind]
      have hst : OracleComp.IsQueryBoundP (((rawAdvImpl P pk bSim) t).run st) pOut (if pIn t then 1 else 0) := by
        rcases t with (((k | pq) | bs) | (⟨msg⟩ | ⟨X, Y, Z⟩))
        · simp only [rawAdvImpl, OracleComp.liftM_run_StateT]
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (hunif k), fun _ => trivial⟩
        · have hPrimStep (pq' : PrimQuery) :
              OracleComp.IsQueryBoundP
                ((liftM (ForkSpec.query (.inl (.inl (.inr pq')))) : OracleComp ForkSpec _) >>= fun r =>
                    pure (r, st)) pOut
                (if pIn (.inl (.inl (.inr pq'))) then 1 else 0) := by
            rw [OracleComp.isQueryBoundP_query_bind_iff]
            refine ⟨?_, fun _ => trivial⟩
            by_cases hp : pOut (.inl (.inl (.inr pq')))
            · exact Or.inr (by simp [hprim _ hp])
            · exact Or.inl hp
          cases pq <;> simp only [rawAdvImpl, rawPrimImpl3, OracleComp.liftM_run_StateT] <;>
            (first | exact (hroSim _ st).mono (Nat.zero_le _) | exact hPrimStep _)
        · exact (hro bs st).mono (Nat.zero_le _)
        · simp only [rawAdvImpl, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_mk, bind_assoc,
            pure_bind]
          exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU ($ᵗ (ZMod l25519))) fun _ _ =>
            (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hliftU sampleRandom64) fun _ _ =>
                by simp).mono (by omega)).mono (by omega)
        · simp only [rawAdvImpl, OracleComp.liftM_run_StateT]
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          refine ⟨?_, fun _ => trivial⟩
          by_cases hd : pOut (.inl (.inr (X, Y, Z)))
          · exact Or.inr (by simp [hddh _ hd])
          · exact Or.inl hd
      refine (OracleComp.isQueryBoundP_bind hst fun z _ => ih z.1 (hm.2 z.1) z.2).mono ?_
      by_cases hpt : pIn t
      · have := hm.1.resolve_left (not_not.mpr hpt)
        simp only [hpt, ↓reduceIte]
        omega
      · simp [hpt]
  unfold rawTrace rawFull
  rw [OracleComp.isQueryBoundP_map_iff, StateT.run_bind]
  refine (OracleComp.isQueryBoundP_bind (n := n) (m := 0) (hrun hA ([], ∅, [])) fun ⟨⟨mStar, sigStar⟩, st₁⟩ _ =>
      ?_).mono (by omega)
  dsimp only
  cases xeddsaVerifyChalInput? P pk mStar sigStar with
  | none => simp
  | some chalIn =>
      rw [StateT.run_bind]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hro chalIn st₁) fun _ _ => by simp).mono (by omega)

theorem rawTrace_isQueryBoundP_ddh (P : Primitives) (pk : Bytes) (bSim : UInt8)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) (fun q => isForkDdhQuery q = true) A.q_ddh :=
  rawTrace_isQueryBoundP_gen P pk bSim A (hA.2.1 pk) (by simp [isForkDdhQuery]) (by simp [isForkDdhQuery])
    (by simp [isForkDdhQuery]) (by simp [isRomDdhChalQuery])

theorem rawTrace_isQueryBoundP_prim (P : Primitives) (pk : Bytes) (bSim : UInt8)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    OracleComp.IsQueryBoundP (rawTrace P pk bSim A) (fun q => isForkPrimQuery q = true) A.q_prim :=
  rawTrace_isQueryBoundP_gen P pk bSim A (hA.2.2.1 pk) (by simp [isForkPrimQuery]) (by simp [isForkPrimQuery])
    (by simp [isRomPrimQuery]) (by simp [isForkPrimQuery])

/-! ## Logging-oracle coupling invariants and contextual-fork soundness -/

section Coupling

private theorem log_countQ_le_of_isQueryBoundP {α : Type} {oa : OracleComp ChalZModSpec α} {n : ℕ}
    (h : OracleComp.IsQueryBoundP oa (· = Sum.inr ()) n) {x : α} {log : QueryLog ChalZModSpec}
    (hx : (x, log) ∈ support (simulateQ ChalZModSpec.loggingOracle oa).run) :
    log.countQ (· = Sum.inr ()) ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n x log with
  | pure _ =>
    simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl⟩
    simp [QueryLog.countQ]
  | query_bind t _ ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h
    rw [OracleComp.run_simulateQ_loggingOracle_query_bind] at hx
    simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at hx
    obtain ⟨u, _, ⟨x', log'⟩, hlog', hpair⟩ := hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases t with (k | ⟨⟩)
    · simpa [QueryLog.countQ, QueryLog.getQ_cons] using ih u (by simpa using h.2 u) hlog'
    · have hpos : 0 < n := h.1.resolve_left (by simp)
      have hih := ih u (by simpa using h.2 u) hlog'
      rw [show QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), u⟩ :: log') (· = Sum.inr ()) =
        log'.countQ (· = Sum.inr ()) + 1 by simp [QueryLog.countQ, QueryLog.getQ_cons]]; omega

private theorem exists_log_of_mem_support {α : Type} {oa : OracleComp ChalZModSpec α} {x : α} (hx : x ∈ support oa)
    :
    ∃ log, (x, log) ∈ support (simulateQ ChalZModSpec.loggingOracle oa).run := by
  induction oa using OracleComp.inductionOn generalizing x with
  | pure _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨[], by simp⟩
  | query_bind t _ ih =>
    simp only [support_bind, Set.mem_iUnion] at hx
    obtain ⟨u, _, hxu⟩ := hx
    obtain ⟨log', hlog'⟩ := ih u hxu
    refine ⟨⟨t, u⟩ :: log', ?_⟩
    rw [OracleComp.run_simulateQ_loggingOracle_query_bind]
    simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image]
    exact ⟨u, by simp, (x, log'), hlog', rfl⟩

private theorem countQ_eq_zero_of_forall_ne {l : QueryLog ChalZModSpec} (hl : ∀ e ∈ l, e.1 ≠ Sum.inr ()) :
    l.countQ (· = Sum.inr ()) = 0 := by
  induction l with
  | nil => simp [QueryLog.countQ]
  | cons hd tl ih =>
    simpa [QueryLog.countQ, QueryLog.getQ_cons, hl hd List.mem_cons_self] using ih fun e he =>
        hl e (List.mem_cons_of_mem hd he)

private theorem getQueryValue?_append_of_eq_some {w sfx : QueryLog ChalZModSpec} {i : ℕ} {v : ZMod l25519}
    (h : QueryLog.getQueryValue? w (Sum.inr ()) i = some v) :
    QueryLog.getQueryValue? (w ++ sfx) (Sum.inr ()) i = some v := by
  induction w generalizing i with
  | nil => simp [QueryLog.getQueryValue?] at h
  | cons entry w' ih =>
    rcases entry with ⟨k | ⟨⟩, u⟩
    · rw [QueryLog.getQueryValue?_cons_of_ne _ _ _ _ (by simp)] at h
      rw [List.cons_append, QueryLog.getQueryValue?_cons_of_ne _ _ _ _ (by simp)]; exact ih h
    · cases i with
      | zero =>
          rw [QueryLog.getQueryValue?_cons_self_zero] at h
          rwa [List.cons_append, QueryLog.getQueryValue?_cons_self_zero]
      | succ i' =>
          rw [QueryLog.getQueryValue?_cons_self_succ] at h
          rw [List.cons_append, QueryLog.getQueryValue?_cons_self_succ]
          exact ih h

private theorem liftUnifChal_query_bind {α : Type} (k : ℕ) (mx : Fin (k + 1) → ProbComp α) :
    liftUnifChal (liftM (unifSpec.query k) >>= mx) = (liftM (ChalZModSpec.query (Sum.inl k)) >>= fun u =>
        liftUnifChal (mx u)) := by
  unfold liftUnifChal
  simp only [simulateQ_bind, simulateQ_spec_query, QueryImpl.ofLift]
  rfl

private theorem liftUnifChal_log_spec {α : Type} {oa : ProbComp α} {x : α} {l : QueryLog ChalZModSpec}
    (h : (x, l) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run) :
    x ∈ support oa ∧ ∀ e ∈ l, e.1 ≠ Sum.inr () := by
  induction oa using OracleComp.inductionOn generalizing x l with
  | pure _ =>
    simp only [liftUnifChal, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ hm => by cases hm⟩
  | query_bind _ _ ih =>
    rw [liftUnifChal_query_bind, OracleComp.run_simulateQ_loggingOracle_query_bind] at h
    simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at h
    obtain ⟨u, _, ⟨x', l'⟩, hl', hpair⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hx', hne'⟩ := ih u hl'
    exact ⟨by rw [support_bind]; simp only [Set.mem_iUnion]; exact ⟨u, by simp, hx'⟩,
      fun e he => (List.mem_cons.mp he).elim (fun h => by rw [h]; simp) (hne' e)⟩

private theorem liftUnifChal_log_prefix_det {α : Type} {oa : ProbComp α}
    {x₁ x₂ : α} {l₁ l₂ s₁ s₂ : QueryLog ChalZModSpec}
    (h₁ : (x₁, l₁) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run)
    (h₂ : (x₂, l₂) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal oa)).run)
    (heq : l₁ ++ s₁ = l₂ ++ s₂) : x₁ = x₂ ∧ l₁ = l₂ ∧ s₁ = s₂ := by
  induction oa using OracleComp.inductionOn generalizing x₁ x₂ l₁ l₂ s₁ s₂ with
  | pure _ =>
    simp only [liftUnifChal, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, by simpa using heq⟩
  | query_bind _ _ ih =>
    rw [liftUnifChal_query_bind, OracleComp.run_simulateQ_loggingOracle_query_bind] at h₁ h₂
    simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at h₁ h₂
    obtain ⟨u₁, _, ⟨_, _⟩, hl₁', hp₁⟩ := h₁
    obtain ⟨u₂, _, ⟨_, _⟩, hl₂', hp₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain rfl : u₁ = u₂ := eq_of_heq (Sigma.mk.inj heq.1).2
    obtain ⟨rfl, rfl, rfl⟩ := ih u₁ hl₁' hl₂' heq.2
    exact ⟨rfl, rfl, rfl⟩

private theorem all_inl_append_eq_append_inr {uLog tail p rest : QueryLog ChalZModSpec} {v : ZMod l25519}
    (hl : ∀ e ∈ uLog, e.1 ≠ Sum.inr ()) (heq : uLog ++ tail = p ++ (⟨Sum.inr (), v⟩ :: rest)) :
    ∃ p', p = uLog ++ p' ∧ tail = p' ++ (⟨Sum.inr (), v⟩ :: rest) := by
  induction uLog generalizing p with
  | nil => exact ⟨p, rfl, by simpa using heq⟩
  | cons hd tl ih =>
    cases p with
    | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact absurd (congrArg Sigma.fst heq.1) (hl hd List.mem_cons_self)
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨p', rfl, htail'⟩ := ih (fun e he => hl e (List.mem_cons_of_mem hd he)) htail
      exact ⟨p', rfl, htail'⟩

private theorem support_step_unif (P : Primitives) (pk : Bytes) (bSim : UInt8) (n : ℕ) (st : SimState3)
    {z : (Fin (n + 1) × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inl n))).run st)).run) :
    ∃ u : Fin (n + 1), z = ((u, st), [⟨Sum.inl n, u⟩]) := by
  have hrun : ((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inl n))).run st =
      (liftM (ChalZModSpec.query (Sum.inl n)) >>= fun u => pure (u, st)) := by
    simp only [trackedInnerImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        OracleComp.liftM_run_StateT]
    rfl
  rw [hrun, OracleComp.run_simulateQ_loggingOracle_query_bind] at hz
  simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image, simulateQ_pure, WriterT.run_pure',
      support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨u, _, _, rfl, rfl⟩ := hz
  exact ⟨u, rfl⟩

private theorem support_step_progSign (P : Primitives) (pk : Bytes) (bSim : UInt8) (q : ProgSignQuery) (st :
    SimState3)
    {z : (Bytes × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inr q))).run st)).run) :
    z = (progSignStep P pk bSim q st, []) := by
  rw [show ((trackedInnerImpl P pk bSim) (Sum.inl (Sum.inr q))).run st =
      pure (progSignStep P pk bSim q st) by simp [trackedInnerImpl]] at hz
  simpa [simulateQ_pure, WriterT.run_pure'] using hz

private theorem support_step_ro (bs : Bytes) (st : SimState3) {z : (Bytes × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle ((trackedRoImpl3 bs).run st)).run) :
    (∃ w, st.2.1 bs = some w ∧ z = ((w, st), [])) ∨
    (st.2.1 bs = none ∧ isH1Input bs = true ∧ ∃ w uLog,
      (w, uLog) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal sampleRandom64)).run ∧
      z = ((w, (st.1, st.2.1.cacheQuery bs w, st.2.2)), uLog)) ∨
    (st.2.1 bs = none ∧ isH1Input bs = false ∧ ∃ h w uLog,
      (w, uLog) ∈ support (simulateQ ChalZModSpec.loggingOracle (liftUnifChal (liftChalTo64 h))).run ∧
      z = ((w, (st.1, st.2.1.cacheQuery bs w, st.2.2 ++ [bs])), ⟨Sum.inr (), h⟩ :: uLog)) := by
  rcases st with ⟨msgs, cache, qlog⟩
  have hempty : (∅ : QueryLog ChalZModSpec) = [] := rfl
  unfold trackedRoImpl3 at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases hc : cache bs with
  | some w =>
      simp only [hc, StateT.run_pure, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
      exact Or.inl ⟨w, rfl, hz⟩
  | none =>
    simp only [hc] at hz
    by_cases hh1 : isH1Input bs = true
    · simp only [hh1, ↓reduceIte, StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, WriterT.run_bind', support_bind, Set.mem_iUnion, support_map,
        Set.mem_image, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨w, uLog⟩, hw, _, rfl, hzeq⟩ := hz
      dsimp only [Prod.map, id] at hzeq
      simp only [hempty, List.append_nil] at hzeq
      exact Or.inr (Or.inl ⟨rfl, hh1, w, uLog, hw, hzeq.symm⟩)
    · have hh1_f : isH1Input bs = false := Bool.eq_false_iff.mpr hh1
      simp only [hh1_f, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, OracleComp.liftM_run_StateT,
          StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind] at hz
      change z ∈ support (simulateQ ChalZModSpec.loggingOracle
        (liftM (ChalZModSpec.query (Sum.inr ())) >>= fun h => liftUnifChal (liftChalTo64 h) >>= fun w =>
          pure (w, (msgs, cache.cacheQuery bs w, qlog ++ [bs])))).run at hz
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind] at hz
      simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image, simulateQ_bind, WriterT.run_bind',
        simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨h, _, pw, ⟨⟨w, uLog⟩, hw, _, rfl, hpw⟩, hzeq⟩ := hz
      dsimp only [Prod.map, id] at hpw hzeq
      simp only [hempty, List.append_nil] at hpw
      subst hpw
      exact Or.inr (Or.inr ⟨rfl, hh1_f, h, w, uLog, hw, hzeq.symm⟩)

private theorem preservesInv_inner {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Inv : SimState3 → QueryLog ChalZModSpec → Prop)
    (hstep : ∀ t s w, Inv s w →
      ∀ z ∈ support (simulateQ ChalZModSpec.loggingOracle (((trackedInnerImpl P pk bSim) t).run s)).run,
          Inv z.1.2 (w ++ z.2))
    (Y : OracleComp InnerSpec γ) (s₀ : SimState3) (w₀ : QueryLog ChalZModSpec) (hinit : Inv s₀ w₀)
    {z : (γ × SimState3) × QueryLog ChalZModSpec}
    (hz : z ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run s₀)).run) :
    Inv z.1.2 (w₀ ++ z.2) := by
  induction Y using OracleComp.inductionOn generalizing s₀ w₀ z with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using hinit
  | query_bind t _ ih =>
    rw [OracleComp.run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at hz
    simp only [Set.mem_iUnion, support_map, Set.mem_image] at hz
    obtain ⟨us_w, hus_w, pw, hpw, rfl⟩ := hz
    simp only [Prod.map_fst, Prod.map_snd, id_eq, ← List.append_assoc]
    exact ih us_w.1.1 (s₀ := us_w.1.2) (w₀ := w₀ ++ us_w.2) (hstep t s₀ w₀ hinit us_w hus_w) hpw

private theorem inner_queryLog_length_eq {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Y : OracleComp InnerSpec γ) (s₀ : SimState3) {z : γ × SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (z, outerLog) ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run s₀)).run) :
    z.2.2.2.length = s₀.2.2.length + outerLog.countQ (· = Sum.inr ()) := by
  simpa [List.nil_append] using preservesInv_inner P pk bSim
    (fun s w => s.2.2.length = s₀.2.2.length + w.countQ (· = Sum.inr ())) (fun t s w hI z' hz' => by
      rcases t with ((n | q) | bs)
      · obtain ⟨_, rfl⟩ := support_step_unif P pk bSim n s hz'
        simpa [QueryLog.countQ_append, QueryLog.countQ, QueryLog.getQ_cons] using hI
      · obtain rfl := support_step_progSign P pk bSim q s hz'
        simpa [show (progSignStep P pk bSim q s).2.2.2 = s.2.2 from rfl] using hI
      · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hz'
        rcases support_step_ro bs s hz' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, huLog, rfl⟩ | ⟨_, _, h_new, _, uLog, huLog,
            rfl⟩
        · simpa using hI
        · simpa [QueryLog.countQ_append, countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2] using hI
        · have hzero := countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2
          have h1 : QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), h_new⟩ :: uLog) (· = Sum.inr ()) = 1 := by
            simp [QueryLog.countQ, QueryLog.getQ_cons] at hzero ⊢
            exact hzero
          simp only [List.length_append, List.length_singleton, QueryLog.countQ_append, h1, hI]
          omega)
    Y s₀ [] (by simp [QueryLog.countQ]) hz

private theorem inner_queryLog_extends {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Y : OracleComp InnerSpec γ) (s₀ : SimState3) {z : γ × SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (z, outerLog) ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run s₀)).run) :
    z.2.2.2.take s₀.2.2.length = s₀.2.2 := by
  obtain ⟨sfx, hsfx⟩ := preservesInv_inner P pk bSim (fun s _ => ∃ sfx, s.2.2 = s₀.2.2 ++ sfx)
    (fun t s _ ⟨sfx, hsfx⟩ z' hz' => by
      rcases t with ((n | q) | bs)
      · obtain ⟨_, rfl⟩ := support_step_unif P pk bSim n s hz'
        exact ⟨sfx, hsfx⟩
      · obtain rfl := support_step_progSign P pk bSim q s hz'
        exact ⟨sfx, hsfx⟩
      · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hz'
        rcases support_step_ro bs s hz' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · exact ⟨sfx, hsfx⟩
        · exact ⟨sfx, hsfx⟩
        · exact ⟨sfx ++ [bs], by rw [hsfx, List.append_assoc]⟩)
    Y s₀ [] ⟨[], by simp⟩ hz
  rw [hsfx]
  exact List.take_left

theorem wrappedTrace_forkPoint_cfReachable (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) (q_H : ℕ) :
    OracleComp.CfReachable (wrappedTrace P isValidDhTriple pk bSim A) (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) :=
        by
  intro tr log htr s hs
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog wrappedTrace at htr
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htr
  obtain ⟨⟨⟨out, st⟩, log'⟩, hmem, heq⟩ := htr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hlen : (buildTrace P pk (out, st)).queryLog.length = log'.countQ (· = Sum.inr ()) := by
    rw [show (buildTrace P pk (out, st)).queryLog = st.2.2 by rcases out with ⟨_, _, _ | _⟩ <;> rfl]
    simpa using inner_queryLog_length_eq P pk bSim (innerFull P isValidDhTriple pk A) ([], ∅, []) hmem
  exact QueryLog.getQueryValue?_isSome_of_lt log' (Sum.inr ()) s.val (by
    change s.val < log'.countQ (· = Sum.inr ())
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp (forkPoint_getElem?_eq_some_target hs)).1)

private theorem inner_honest_invariant {γ : Type} {P : Primitives}
    (C : XeddsaCurveWitness P) (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1)
    (Y : OracleComp InnerSpec γ) {z : γ × SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (z, outerLog) ∈ support (simulateQ ChalZModSpec.loggingOracle
      ((simulateQ (trackedInnerImpl P (P.x25519Base sk) bSim) Y).run ([], ∅, []))).run) :
    let st := z.2
    st.2.2.length = outerLog.countQ (· = Sum.inr ()) ∧
    (∀ i (hi : i < st.2.2.length), ∃ d h,
      st.2.1 (st.2.2[i]'hi) = some d ∧ decodeScalarBytes (fitBytesRef 64 d) = h ∧
      QueryLog.getQueryValue? outerLog (Sum.inr ()) i = some h) ∧
    (∀ bs d, st.2.1 bs = some d → bs ∈ st.2.2 ∨ isH1Input bs = true ∨ bs.drop 64 ∈ st.1) := by
  let pk := P.x25519Base sk
  let Inv : SimState3 → QueryLog ChalZModSpec → Prop := fun st w =>
    st.2.2.length = w.countQ (· = Sum.inr ()) ∧
    (∀ i (hi : i < st.2.2.length), ∃ d h,
      st.2.1 (st.2.2[i]'hi) = some d ∧ decodeScalarBytes (fitBytesRef 64 d) = h ∧
      QueryLog.getQueryValue? w (Sum.inr ()) i = some h) ∧
    (∀ bs d, st.2.1 bs = some d → bs ∈ st.2.2 ∨ isH1Input bs = true ∨ bs.drop 64 ∈ st.1)
  simpa [Inv, List.nil_append] using preservesInv_inner P pk bSim Inv (fun t s w ⟨hlen, hlock, hprov⟩ z' hz' => by
    rcases t with ((n | q) | bs)
    · obtain ⟨_, rfl⟩ := support_step_unif P pk bSim n s hz'
      refine ⟨by simpa [QueryLog.countQ_append, QueryLog.countQ, QueryLog.getQ_cons] using hlen, fun i hi => ?_, hprov⟩
      obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hi
      exact ⟨d, h, hc, hdec, getQueryValue?_append_of_eq_some hqv⟩
    · obtain rfl := support_step_progSign P pk bSim q s hz'
      obtain ⟨hqlog_eq, hcache_le, hmsgs_sub, hnew⟩ := progSignStep_invariants C sk hbSim q s
      simp only [List.append_nil]
      refine ⟨(congrArg List.length hqlog_eq).trans hlen, fun i hi => ?_, fun bs d hd => ?_⟩
      · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i (hqlog_eq ▸ hi)
        exact ⟨d, h, by rw [List.getElem_of_eq hqlog_eq _]; exact hcache_le hc, hdec, hqv⟩
      · rcases hnew bs d hd with hd_old | hdrop
        · rcases hprov bs d hd_old with hmem | hh1 | hm_old
          · exact Or.inl (hqlog_eq.symm ▸ hmem)
          · exact Or.inr (Or.inl hh1)
          · exact Or.inr (Or.inr (hmsgs_sub _ hm_old))
        · exact Or.inr (Or.inr hdrop)
    · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hz'
      rcases support_step_ro bs s hz' with ⟨_, _, rfl⟩ | ⟨hnone, hh1, w_new, uLog, huLog, rfl⟩ | ⟨hnone, _, h_new,
          w_new, uLog, huLog, rfl⟩
      · simpa [Inv] using And.intro hlen (And.intro hlock hprov)
      · have hzero := countQ_eq_zero_of_forall_ne (liftUnifChal_log_spec huLog).2
        refine ⟨by simpa [QueryLog.countQ_append, hzero] using hlen, fun i hi => ?_, fun bs' d hd => ?_⟩
        · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hi
          have hne : s.2.2[i]'hi ≠ bs := fun heq => by rw [heq, hnone] at hc; cases hc
          exact ⟨d, h, by rwa [QueryCache.cacheQuery_of_ne _ _ hne], hdec, getQueryValue?_append_of_eq_some hqv⟩
        · by_cases heq : bs' = bs
          · subst heq
            exact Or.inr (Or.inl hh1)
          · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hd
            exact hprov bs' d hd
      · obtain ⟨hw_mem, huLog_ne⟩ := liftUnifChal_log_spec huLog
        have hzero := countQ_eq_zero_of_forall_ne huLog_ne
        have h1 : QueryLog.countQ (spec := ChalZModSpec) (⟨Sum.inr (), h_new⟩ :: uLog) (· = Sum.inr ()) = 1 := by
          simp [QueryLog.countQ, QueryLog.getQ_cons] at hzero ⊢
          exact hzero
        refine ⟨by simp only [List.length_append, List.length_singleton, QueryLog.countQ_append, h1, hlen], fun i hi => ?_, fun bs' d hd => ?_⟩
        · by_cases hlt : i < s.2.2.length
          · obtain ⟨d, h, hc, hdec, hqv⟩ := hlock i hlt
            have hne : s.2.2[i]'hlt ≠ bs := fun heq => by rw [heq, hnone] at hc; cases hc
            exact ⟨d, h, by rw [List.getElem_append_left hlt, QueryCache.cacheQuery_of_ne _ _ hne]; exact hc, hdec, getQueryValue?_append_of_eq_some hqv⟩
          · have hi_eq : i = s.2.2.length := by
              simp only [List.length_append, List.length_singleton] at hi
              omega
            subst hi_eq
            refine ⟨w_new, h_new, ?_, decodeScalarBytes_fit64_liftChalTo64 hw_mem,
              hlen ▸ QueryLog.getQueryValue?_append_self_at_countQ w uLog (Sum.inr ()) h_new⟩
            rw [List.getElem_concat_length]
            · exact QueryCache.cacheQuery_self _ _ _
            · rfl
        · by_cases heq : bs' = bs
          · subst heq
            exact Or.inl (List.mem_append_right _ (List.mem_singleton_self bs'))
          · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hd
            rcases hprov bs' d hd with hmem | hh1' | hm
            · exact Or.inl (List.mem_append_left _ hmem)
            · exact Or.inr (Or.inl hh1')
            · exact Or.inr (Or.inr hm))
    Y ([], ∅, []) [] ⟨by simp [QueryLog.countQ], fun _ hi => by simp at hi, fun _ _ hd => by simp at hd⟩ hz

private theorem innerFull_final_cache {P : Primitives} {isValidDhTriple : Bytes → Bytes → Bytes → Bool}
    {pk : Bytes} {bSim : UInt8} {A : GapSigEufCmaRoAdv}
    {mStar sigStar wStar : Bytes} {st : SimState3} {outerLog : QueryLog ChalZModSpec}
    (hz : (((mStar, sigStar, some wStar), st), outerLog) ∈ support
      (simulateQ ChalZModSpec.loggingOracle
          ((simulateQ (trackedInnerImpl P pk bSim) (innerFull P isValidDhTriple pk A)).run ([], ∅, []))).run) :
    ∃ chalIn, xeddsaVerifyChalInput? P pk mStar sigStar = some chalIn ∧ st.2.1 chalIn = some wStar := by
  unfold innerFull at hz
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, WriterT.run_bind', support_bind] at hz
  simp only [Set.mem_iUnion, support_map, Set.mem_image] at hz
  obtain ⟨⟨⟨⟨m₁, s₁⟩, st₁⟩, _⟩, _, pw, hpw, hpair⟩ := hz
  have hpw1 : pw.1 = ((mStar, sigStar, some wStar), st) := congrArg Prod.fst hpair
  dsimp only at hpw
  rcases hchal : xeddsaVerifyChalInput? P pk m₁ s₁ with _ | chalIn
  · rw [hchal] at hpw
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hpw
    rw [hpw] at hpw1
    simp at hpw1
  · rw [hchal] at hpw
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, trackedInnerImpl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_pure, WriterT.run_bind', support_bind, Set.mem_iUnion, support_map,
          Set.mem_image,
      WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hpw
    obtain ⟨ro_w, hro_w, _, rfl, hpw_eq⟩ := hpw
    have hpw_fst : ((m₁, s₁, some ro_w.1.1), ro_w.1.2) = pw.1 := congrArg Prod.fst hpw_eq
    rw [← hpw_fst] at hpw1
    simp only [Prod.mk.injEq, Option.some.injEq] at hpw1
    rcases hpw1 with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    refine ⟨chalIn, hchal, ?_⟩
    rcases support_step_ro chalIn st₁ hro_w with ⟨_, hc, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact hc
    · exact QueryCache.cacheQuery_self _ _ _
    · exact QueryCache.cacheQuery_self _ _ _

private theorem wrappedTrace_replayFirstRun_props {P : Primitives}
    (C : XeddsaCurveWitness P) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (A : GapSigEufCmaRoAdv) (q_H : ℕ)
    {tr : Trace} {outerLog : QueryLog ChalZModSpec}
    (htr : (tr, outerLog) ∈ support (OracleComp.replayFirstRun
        (wrappedTrace P isValidDhTriple (P.x25519Base sk) bSim A)))
    (hacc : tr.accepted = true) :
    tr.queryLog.length = outerLog.countQ (· = Sum.inr ()) ∧ tr.targetKey ∈ tr.queryLog ∧
    xeddsaVerifyChalInput? P (P.x25519Base sk) tr.mStar tr.sigStar = some tr.targetKey ∧
    xeddsaVerifyWithDigest P (P.x25519Base sk) tr.mStar tr.sigStar tr.wStar = true ∧
    (∀ s : Fin (q_H + 1), forkPoint q_H tr = some s → QueryLog.getQueryValue? outerLog (Sum.inr ()) s.val =
        some tr.hUsed) := by
  let pk := P.x25519Base sk
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog wrappedTrace at htr
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htr
  obtain ⟨⟨⟨⟨mStar, sigStar, wStar?⟩, st⟩, log⟩, hmem, heq⟩ := htr
  obtain ⟨htr_eq, rfl⟩ := Prod.mk.inj heq
  cases wStar? with
  | none =>
      rw [← htr_eq] at hacc
      simp [buildTrace] at hacc
  | some wStar =>
    obtain ⟨chalIn, hchal, hcache_star⟩ := innerFull_final_cache hmem
    obtain ⟨hlen, hlock, hprov⟩ := inner_honest_invariant C sk hbSim (innerFull P isValidDhTriple pk A) hmem
    rw [← htr_eq] at hacc ⊢
    dsimp only [buildTrace] at hacc ⊢
    rw [hchal]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hver, hfresh⟩ := hacc
    obtain ⟨_, y, _, hchal_y, _, hnoH1, hdrop64⟩ := xeddsaVerifyWithDigest_spec C hver
    have hchal_eq : chalIn = sigStar.take 32 ++ C.compressEd y ++ mStar :=
        Option.some.inj (hchal.symm.trans hchal_y)
    have hmem_qlog : chalIn ∈ st.2.2 := by
      rcases hprov chalIn wStar hcache_star with hq | hh1 | hmsg
      · exact hq
      · rw [hchal_eq, hnoH1] at hh1
        cases hh1
      · rw [hchal_eq, hdrop64] at hmsg
        exact absurd hmsg hfresh
    refine ⟨hlen, hmem_qlog, rfl, hver, fun s hs => ?_⟩
    obtain ⟨hslt, hs_elem⟩ :=
        List.getElem?_eq_some_iff.mp (by simpa [buildTrace, hchal] using forkPoint_getElem?_eq_some_target hs)
    obtain ⟨d, h, hd_cache, hd_dec, hqv⟩ := hlock s.val hslt
    rw [hs_elem, hcache_star] at hd_cache
    obtain rfl := Option.some.inj hd_cache
    simpa [Trace.hUsed, buildTrace, hd_dec] using hqv

theorem wrappedTrace_forkPoint_isSome_eq_accepted {P : Primitives}
    (C : XeddsaCurveWitness P) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) {tr : Trace}
    (htr : tr ∈ support (wrappedTrace P isValidDhTriple (P.x25519Base sk) bSim A)) :
    (forkPoint (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) tr).isSome = tr.accepted := by
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  cases hacc : tr.accepted with
  | false => simp [forkPoint, hacc]
  | true =>
    obtain ⟨outerLog, hlog⟩ := exists_log_of_mem_support htr
    have hcount_le :=
        log_countQ_le_of_isQueryBoundP (wrappedTrace_isQueryBoundP P isValidDhTriple (P.x25519Base sk) bSim hA)
            hlog
    obtain ⟨hlen, hmem_qlog, _, _, _⟩ :=
        wrappedTrace_replayFirstRun_props C isValidDhTriple sk hbSim A q_H hlog hacc
    have hidx_lt : tr.queryLog.findIdx (· == tr.targetKey) < q_H + 1 :=
      Nat.lt_of_lt_of_le (List.findIdx_lt_length_of_exists ⟨tr.targetKey, hmem_qlog,
          beq_self_eq_true _⟩) (hlen ▸ hcount_le)
    simp only [forkPoint, hacc, ↓reduceIte, hmem_qlog,
        show tr.queryLog.findIdx (· == tr.targetKey) < xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign +
            1 from hidx_lt,
        ↓reduceDIte, Option.isSome_some]

private theorem inner_prefix_det_one_more_inr {γ : Type} (P : Primitives) (pk : Bytes) (bSim : UInt8)
    (Y : OracleComp InnerSpec γ) (st : SimState3) {z₁ z₂ : γ × SimState3} {outerLog₁ outerLog₂ : QueryLog
        ChalZModSpec}
    (h₁ : (z₁, outerLog₁) ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run st)).run)
    (h₂ : (z₂, outerLog₂) ∈ support (simulateQ ChalZModSpec.loggingOracle
        ((simulateQ (trackedInnerImpl P pk bSim) Y).run st)).run)
    (p : QueryLog ChalZModSpec) {v₁ v₂ : ZMod l25519} {rest₁ rest₂ : QueryLog ChalZModSpec}
    (hlog₁ : outerLog₁ = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁))
    (hlog₂ : outerLog₂ = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂)) :
    z₁.2.2.2.take (st.2.2.length + p.countQ (· = Sum.inr ()) + 1) =
      z₂.2.2.2.take (st.2.2.length + p.countQ (· = Sum.inr ()) + 1) := by
  induction Y using OracleComp.inductionOn generalizing st z₁ z₂ outerLog₁ outerLog₂ p v₁ v₂ rest₁ rest₂ with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    simp at hlog₁
  | query_bind t oa ih =>
    rw [OracleComp.run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at h₁ h₂
    simp only [Set.mem_iUnion, support_map, Set.mem_image] at h₁ h₂
    obtain ⟨us_w₁, hus_w₁, pw₁, hpw₁, hz_eq₁⟩ := h₁
    obtain ⟨us_w₂, hus_w₂, pw₂, hpw₂, hz_eq₂⟩ := h₂
    dsimp only [Prod.map, id] at hz_eq₁ hz_eq₂
    obtain ⟨rfl, hz2₁⟩ := Prod.mk.inj hz_eq₁
    obtain ⟨rfl, hz2₂⟩ := Prod.mk.inj hz_eq₂
    have ho₁ := hz2₁.trans hlog₁
    have ho₂ := hz2₂.trans hlog₂
    rcases t with ((n | q) | bs)
    · obtain ⟨u₁, rfl⟩ := support_step_unif P pk bSim n st hus_w₁
      obtain ⟨u₂, rfl⟩ := support_step_unif P pk bSim n st hus_w₂
      cases p with
      | nil =>
          simp only [List.singleton_append, List.nil_append, List.cons.injEq] at ho₁
          exact absurd (congrArg Sigma.fst ho₁.1) (by simp)
      | cons ph pt =>
        simp only [List.cons_append, List.cons.injEq] at ho₁ ho₂
        obtain rfl : u₁ = u₂ := eq_of_heq (Sigma.mk.inj (ho₁.1.trans ho₂.1.symm)).2
        have hph_ne : ph.1 ≠ Sum.inr () := by
          rw [← ho₁.1]
          simp
        rw [show QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
            QueryLog.countQ (spec := ChalZModSpec) pt (· = Sum.inr ()) by
          simp [QueryLog.countQ, QueryLog.getQ_cons, hph_ne]]
        exact ih u₁ st hpw₁ hpw₂ pt ho₁.2 ho₂.2
    · obtain rfl := support_step_progSign P pk bSim q st hus_w₁
      obtain rfl := support_step_progSign P pk bSim q st hus_w₂
      simp only [List.nil_append] at ho₁ ho₂
      exact ih _ (progSignStep P pk bSim q st).2 hpw₁ hpw₂ p ho₁ ho₂
    · simp only [trackedInnerImpl, QueryImpl.add_apply_inr] at hus_w₁ hus_w₂
      rcases support_step_ro bs st hus_w₁ with ⟨w₁, hc₁, rfl⟩ | ⟨hn₁, ht₁, w₁, uLog₁, hu₁, rfl⟩ | ⟨hn₁, hf₁, hchal₁,
          w₁, uLog₁, hu₁, rfl⟩ <;>
        rcases support_step_ro bs st hus_w₂ with ⟨w₂, hc₂, rfl⟩ | ⟨hn₂, ht₂, w₂, uLog₂, hu₂, rfl⟩ | ⟨hn₂, hf₂,
            hchal₂, w₂, uLog₂, hu₂, rfl⟩
      · obtain rfl := Option.some.inj (hc₁.symm.trans hc₂)
        simp only [List.nil_append] at ho₁ ho₂
        exact ih w₁ st hpw₁ hpw₂ p ho₁ ho₂
      · rw [hc₁] at hn₂
        cases hn₂
      · rw [hc₁] at hn₂
        cases hn₂
      · rw [hn₁] at hc₂
        cases hc₂
      · obtain ⟨_, hne₁⟩ := liftUnifChal_log_spec hu₁
        obtain ⟨_, hne₂⟩ := liftUnifChal_log_spec hu₂
        obtain ⟨p₁', hp₁', htail₁⟩ := all_inl_append_eq_append_inr hne₁ ho₁
        obtain ⟨p₂', hp₂', htail₂⟩ := all_inl_append_eq_append_inr hne₂ ho₂
        obtain ⟨rfl, rfl, rfl⟩ := liftUnifChal_log_prefix_det hu₁ hu₂ (hp₁'.symm.trans hp₂')
        rw [hp₁', QueryLog.countQ_append, countQ_eq_zero_of_forall_ne hne₁, zero_add]
        exact ih w₁ (st.1, st.2.1.cacheQuery bs w₁, st.2.2) hpw₁ hpw₂ p₁' htail₁ htail₂
      · rw [ht₁] at hf₂
        cases hf₂
      · rw [hn₁] at hc₂
        cases hc₂
      · rw [hf₁] at ht₂
        cases ht₂
      · cases p with
        | nil =>
          simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
          have h₁' := inner_queryLog_extends P pk bSim (oa w₁) (st.1, st.2.1.cacheQuery bs w₁, st.2.2 ++ [bs]) hpw₁
          have h₂' := inner_queryLog_extends P pk bSim (oa w₂) (st.1, st.2.1.cacheQuery bs w₂, st.2.2 ++ [bs]) hpw₂
          dsimp only at h₁' h₂'
          rw [show st.2.2.length + 1 = (st.2.2 ++ [bs]).length by simp, h₁', h₂']
        | cons ph pt =>
          simp only [List.cons_append, List.cons.injEq] at ho₁ ho₂
          obtain rfl : hchal₁ = hchal₂ := eq_of_heq (Sigma.mk.inj (ho₁.1.trans ho₂.1.symm)).2
          obtain ⟨_, hne₁⟩ := liftUnifChal_log_spec hu₁
          obtain ⟨_, hne₂⟩ := liftUnifChal_log_spec hu₂
          obtain ⟨p₁', hp₁', htail₁⟩ := all_inl_append_eq_append_inr hne₁ ho₁.2
          obtain ⟨p₂', hp₂', htail₂⟩ := all_inl_append_eq_append_inr hne₂ ho₂.2
          obtain ⟨rfl, rfl, rfl⟩ := liftUnifChal_log_prefix_det hu₁ hu₂ (hp₁'.symm.trans hp₂')
          have hph_fst : ph.1 = Sum.inr () := by simpa using congrArg Sigma.fst ho₁.1.symm
          have hcnt : QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
              p₁'.countQ (· = Sum.inr ()) + 1 := by
            rw [show QueryLog.countQ (spec := ChalZModSpec) (ph :: pt) (· = Sum.inr ()) =
                QueryLog.countQ (spec := ChalZModSpec) pt (· = Sum.inr ()) + 1 by
              simp [QueryLog.countQ, QueryLog.getQ_cons, hph_fst], hp₁', QueryLog.countQ_append,
              countQ_eq_zero_of_forall_ne hne₁, zero_add]
          rw [hcnt,
              show st.2.2.length + (p₁'.countQ (· = Sum.inr ()) + 1) + 1 = (st.2.2 ++ [bs]).length +
                  p₁'.countQ (· = Sum.inr ()) + 1 by simp; omega]
          exact ih w₁ (st.1, st.2.1.cacheQuery bs w₁, st.2.2 ++ [bs]) hpw₁ hpw₂ p₁' htail₁ htail₂

/-- Any successful fork on `wrappedTrace` at `P.x25519Base sk` produces two accepting transcripts
    sharing the same challenge input under distinct `ZMod l25519` challenges `tr₁.hUsed ≠ tr₂.hUsed`. -/
theorem wrappedTrace_contextFork_sound {P : Primitives}
    (C : XeddsaCurveWitness P) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) {bSim : UInt8} (hbSim : bSim = 0 ∨ bSim = 1) (A : GapSigEufCmaRoAdv) (q_H : ℕ)
    {tr₁ tr₂ : Trace}
    (hsup : some (tr₁, tr₂) ∈ support
      (OracleComp.contextFork (wrappedTrace P isValidDhTriple (P.x25519Base sk) bSim A) (forkQbChal q_H) (Sum.inr
          ()) (forkPoint q_H))) :
    xeddsaVerifyWithDigest P (P.x25519Base sk) tr₁.mStar tr₁.sigStar tr₁.wStar = true ∧
      xeddsaVerifyWithDigest P (P.x25519Base sk) tr₂.mStar tr₂.sigStar tr₂.wStar = true ∧
      xeddsaVerifyChalInput? P (P.x25519Base sk) tr₁.mStar tr₁.sigStar =
        xeddsaVerifyChalInput? P (P.x25519Base sk) tr₂.mStar tr₂.sigStar ∧
      tr₁.hUsed ≠ tr₂.hUsed := by
  let pk := P.x25519Base sk
  let main := wrappedTrace P isValidDhTriple pk bSim A
  let P_out : Trace → QueryLog ChalZModSpec → Prop := fun tr log =>
    tr.accepted = true → xeddsaVerifyChalInput? P pk tr.mStar tr.sigStar = some tr.targetKey ∧
      xeddsaVerifyWithDigest P pk tr.mStar tr.sigStar tr.wStar = true ∧
      (∀ s : Fin (q_H + 1), forkPoint q_H tr = some s → QueryLog.getQueryValue? log (Sum.inr ()) s.val =
          some tr.hUsed)
  obtain ⟨_, _, s, hcf₁, hcf₂, hP₁, hP₂, hneq⟩ :=
    OracleComp.contextFork_propertyTransfer main (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) P_out
      (fun hmem hacc =>
          let ⟨_, _, a, b, c⟩ :=
              wrappedTrace_replayFirstRun_props C isValidDhTriple sk hbSim A q_H hmem hacc; ⟨a, b, c⟩) hsup
  obtain ⟨hchal₁, hver₁, hqv₁⟩ := hP₁ (accepted_of_forkPoint_eq_some hcf₁)
  obtain ⟨hchal₂, hver₂, hqv₂⟩ := hP₂ (accepted_of_forkPoint_eq_some hcf₂)
  have hh_ne : tr₁.hUsed ≠ tr₂.hUsed := fun heq => hneq (by rw [hqv₁ s hcf₁, hqv₂ s hcf₂, heq])
  obtain ⟨path, s', located, second, hpath, hcf_path, _, _, _, htr₁, htr₂⟩ :=
    OracleComp.contextFork_success main (forkQbChal q_H) (Sum.inr ()) (forkPoint q_H) hsup
  obtain rfl : s = s' := Option.some.inj ((htr₁ ▸ hcf₁).symm.trans hcf_path)
  let commonLog : QueryLog ChalZModSpec := located.occurrence.before
  have htrlog₁ : (tr₁, (OracleComp.replayPathResult main path).2) ∈ support (OracleComp.replayFirstRun main) := by
    simpa [OracleComp.replayPathResult, OracleComp.pathLogResult, htr₁] using
      OracleComp.replayPathResult_mem_support_replayFirstRun main path hpath
  have htrlog₂ : (tr₂, (OracleComp.replayPathResult main second.path).2) ∈ support (OracleComp.replayFirstRun main) :=
      by
    simpa [OracleComp.replayPathResult, OracleComp.pathLogResult, htr₂] using
      OracleComp.replayPathResult_mem_support_replayFirstRun main second.path
          (OracleComp.mem_support_replayFirstPath main second.path)
  have hlog₁ : (OracleComp.replayPathResult main path).2 = commonLog ++ (⟨Sum.inr (), located.completion.answer⟩ ::
      (OracleComp.replayPathResult (located.occurrence.resume located.completion.answer)
          located.completion.suffix).2) := by
    have htr := congrArg (fun p : PFunctor.FreeM.Path main =>
        (show QueryLog ChalZModSpec from PFunctor.FreeM.Path.trace main p)) located.path_eq
    exact htr.symm.trans (PFunctor.FreeM.Cursor.Occurrence.trace_plug located.occurrence located.completion.answer
        located.completion.suffix)
  have hlog₂ : (OracleComp.replayPathResult main second.path).2 = commonLog ++ (⟨Sum.inr (), second.answer⟩ ::
      (OracleComp.replayPathResult (located.occurrence.resume second.answer) second.suffix).2) :=
    PFunctor.FreeM.Cursor.Occurrence.trace_plug located.occurrence second.answer second.suffix
  unfold OracleComp.replayFirstRun OracleComp.withQueryLog main wrappedTrace at htrlog₁ htrlog₂
  simp only [simulateQ_map, WriterT.run_map', support_map, Set.mem_image] at htrlog₁ htrlog₂
  obtain ⟨⟨⟨out₁, st₁⟩, _⟩, hmem₁, heq₁⟩ := htrlog₁
  obtain ⟨⟨⟨out₂, st₂⟩, _⟩, hmem₂, heq₂⟩ := htrlog₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
  have htakeEq : (buildTrace P pk (out₁, st₁)).queryLog.take ((s : ℕ) + 1) =
      (buildTrace P pk (out₂, st₂)).queryLog.take ((s : ℕ) + 1) := by
    have hcnt : commonLog.countQ (· = Sum.inr ()) = s.val :=
      (QueryLog.countQ_eq_occurrences commonLog (Sum.inr ())).trans (by simp [commonLog])
    rw [show (buildTrace P pk (out₁, st₁)).queryLog = st₁.2.2 by rcases out₁ with ⟨_, _, _ | _⟩ <;> rfl,
      show (buildTrace P pk (out₂, st₂)).queryLog = st₂.2.2 by rcases out₂ with ⟨_, _, _ | _⟩ <;> rfl, ← hcnt]
    simpa using inner_prefix_det_one_more_inr P pk bSim (innerFull P isValidDhTriple pk A) ([], ∅,
        []) hmem₁ hmem₂ commonLog hlog₁ hlog₂
  have htgt_eq : (buildTrace P pk (out₁, st₁)).targetKey = (buildTrace P pk (out₂, st₂)).targetKey := by
    have h1 := (List.getElem?_take_of_lt (l := (buildTrace P pk (out₁, st₁)).queryLog) (Nat.lt_succ_self
        (s : ℕ))).symm
    have h2 := (List.getElem?_take_of_lt (l := (buildTrace P pk (out₂, st₂)).queryLog) (Nat.lt_succ_self
        (s : ℕ))).symm
    exact Option.some.inj (by rw [← forkPoint_getElem?_eq_some_target hcf₁,
                              ← forkPoint_getElem?_eq_some_target hcf₂, h1, h2, htakeEq])
  exact ⟨hver₁, hver₂, by rw [hchal₁, hchal₂, htgt_eq], hh_ne⟩

end Coupling

/-! ## Replay-forking `GapDH` adversary and main EUF-CMA bounds -/

section MainReduction

abbrev PrimQueryKey := Nat × List Bytes × Option Bytes × Option SignalPqxdh.MessageKeys

def primQueryToKey : PrimQuery → PrimQueryKey
  | .x25519 sk pk          => (0, [sk, pk], none, none)
  | .x25519Base sk         => (1, [sk], none, none)
  | .isCanonical pk        => (2, [pk], none, none)
  | .pow8 pk               => (3, [pk], none, none)
  | .sigPkGen sk           => (4, [sk], none, none)
  | .sigSign sk m r        => (5, [sk, m, r], none, none)
  | .sigVerify pk m sg     => (6, [pk, m, sg], none, none)
  | .kemKeyGen seed        => (7, [seed], none, none)
  | .kemEncaps pk r        => (8, [pk, r], none, none)
  | .kemDecaps sk ct       => (9, [sk, ct], none, none)
  | .hkdfDerive96 ikm      => (10, [ikm], none, none)
  | .rootCreateChain rk dh => (11, [rk, dh], none, none)
  | .chainKdfSeed ck       => (12, [ck], none, none)
  | .chainKdfNext ck       => (13, [ck], none, none)
  | .spqrInitSend q r      => (14, [q, r], none, none)
  | .spqrInitRecv q m      => (15, [q, m], none, none)
  | .deriveMsgKeys m s     => (16, [m], s, none)
  | .aeadEnc mk ad pt      => (17, [ad, pt], none, some mk)
  | .aeadDec mk ad ct      => (18, [ad, ct], none, some mk)

def primQueryOfKey : PrimQueryKey → PrimQuery
  | (0, [sk, pk], _, _)        => .x25519 sk pk
  | (1, [sk], _, _)            => .x25519Base sk
  | (2, [pk], _, _)            => .isCanonical pk
  | (3, [pk], _, _)            => .pow8 pk
  | (4, [sk], _, _)            => .sigPkGen sk
  | (5, [sk, m, r], _, _)      => .sigSign sk m r
  | (6, [pk, m, sg], _, _)     => .sigVerify pk m sg
  | (7, [seed], _, _)          => .kemKeyGen seed
  | (8, [pk, r], _, _)         => .kemEncaps pk r
  | (9, [sk, ct], _, _)        => .kemDecaps sk ct
  | (10, [ikm], _, _)          => .hkdfDerive96 ikm
  | (11, [rk, dh], _, _)       => .rootCreateChain rk dh
  | (12, [ck], _, _)           => .chainKdfSeed ck
  | (13, [ck], _, _)           => .chainKdfNext ck
  | (14, [q, r], _, _)         => .spqrInitSend q r
  | (15, [q, m], _, _)         => .spqrInitRecv q m
  | (16, [m], s, _)            => .deriveMsgKeys m s
  | (17, [ad, pt], _, some mk) => .aeadEnc mk ad pt
  | (18, [ad, ct], _, some mk) => .aeadDec mk ad ct
  | _                          => .isCanonical []

theorem primQueryOfKey_toKey (q : PrimQuery) : primQueryOfKey (primQueryToKey q) = q := by cases q <;> rfl

local instance : DecidableEq PrimQuery := fun a b =>
  decidable_of_iff (primQueryToKey a = primQueryToKey b)
    ⟨fun h => by rw [← primQueryOfKey_toKey a, ← primQueryOfKey_toKey b, h], congrArg primQueryToKey⟩

local instance : DecidableEq ForkSpec.Domain := inferInstance

def decEqPrimRange : (q : PrimQuery) → DecidableEq (primSpec.Range q)
  | .x25519 _ _ | .x25519Base _ | .pow8 _ | .sigPkGen _ | .sigSign _ _ _
  | .chainKdfSeed _ | .chainKdfNext _ | .aeadEnc _ _ _ => inferInstanceAs (DecidableEq Bytes)
  | .isCanonical _ | .sigVerify _ _ _ => inferInstanceAs (DecidableEq Bool)
  | .kemKeyGen _ | .rootCreateChain _ _ => inferInstanceAs (DecidableEq (Bytes × Bytes))
  | .kemEncaps _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Bytes)))
  | .kemDecaps _ _ | .aeadDec _ _ _ => inferInstanceAs (DecidableEq (Option Bytes))
  | .hkdfDerive96 _ => inferInstanceAs (DecidableEq SignalPqxdh.DRKey)
  | .spqrInitSend _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Option Bytes × Bytes)))
  | .spqrInitRecv _ _ => inferInstanceAs (DecidableEq (Option (Bytes × Option Bytes)))
  | .deriveMsgKeys _ _ => inferInstanceAs (DecidableEq SignalPqxdh.MessageKeys)

local instance : (t : ForkSpec.Domain) → DecidableEq (ForkSpec.Range t)
  | .inl (.inl (.inl n)) => inferInstanceAs (DecidableEq (Fin (n + 1)))
  | .inl (.inl (.inr q)) => decEqPrimRange q
  | .inl (.inr _)        => inferInstanceAs (DecidableEq Bool)
  | .inr ()              => inferInstanceAs (DecidableEq (ZMod l25519))

@[expose] def liftUnifBase {α : Type} (oa : ProbComp α) : OracleComp (PrimBaseSpec + gapDhOracleSpec) α :=
  simulateQ (QueryImpl.ofLift unifSpec (OracleComp (PrimBaseSpec + gapDhOracleSpec))) oa

@[expose] def forkRunAt (P : Primitives) (A : GapSigEufCmaRoAdv) (bSim : UInt8) (U V : Bytes) :
    OracleComp (PrimBaseSpec + gapDhOracleSpec) Bytes := do
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  let res? ← simulateQ answerChalOnBase
    (OracleComp.contextFork (rawTrace P U bSim A) (forkQbFork q_H) (Sum.inr ()) (forkPoint q_H))
  match res? with
  | none => pure (List.replicate 32 0)
  | some (tr₁, tr₂) =>
      let skExt := extractClampedKey tr₁.sigStar tr₂.sigStar tr₁.hUsed tr₂.hUsed
      liftM ((PrimBaseSpec + gapDhOracleSpec).query (Sum.inl (Sum.inr (.x25519 skExt V))))

/-- Replay-forking `GapDH` adversary guessing the Edwards public-key sign bit before
    `OracleComp.contextFork` and issuing a single `.x25519` query on the recovered clamped scalar. -/
@[expose] def forkGapDhAdv (P : Primitives) (A : GapSigEufCmaRoAdv) : GapDhAdv where
  run U V := do
    let bBool ← liftUnifBase ($ᵗ Bool)
    let bSim : UInt8 := if bBool then 1 else 0
    forkRunAt P A bSim U V
  q_ddh := 2 * A.q_ddh
  q_prim := 2 * A.q_prim + 1

private theorem isQueryBoundP_answerChalOnBase_gen {α : Type} {oa : OracleComp ForkSpec α} {N : ℕ}
    {pF : ForkSpec.Domain → Prop} [DecidablePred pF]
    {pB : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop} [DecidablePred pB]
    (hInl : ∀ q, pF (.inl q) ↔ pB q) (hInr : ¬ pF (.inr ())) (hUnif : ∀ n, ¬ pB (.inl (.inl n)))
    (h : OracleComp.IsQueryBoundP oa pF N) :
    OracleComp.IsQueryBoundP (simulateQ answerChalOnBase oa) pB N := by
  induction oa using OracleComp.inductionOn generalizing N with
  | pure _ => simp [simulateQ_pure]
  | query_bind t _ ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at h
    rcases t with (q | ⟨⟩)
    · simp only [simulateQ_bind, simulateQ_spec_query, answerChalOnBase]
      change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query q) >>= fun u =>
          simulateQ answerChalOnBase _) pB N
      rw [OracleComp.isQueryBoundP_query_bind_iff]
      exact ⟨h.1.imp_left (not_congr (hInl q)).1, fun u => ih u (by simpa [hInl q] using h.2 u)⟩
    · simp only [simulateQ_bind, simulateQ_spec_query, answerChalOnBase]
      exact (OracleComp.isQueryBoundP_bind (n := 0) (m := N)
        (isQueryBoundP_ofLift_unif ($ᵗ (ZMod l25519)) pB fun k => by
          change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl k)))) pB 0
          simp [OracleComp.isQueryBoundP_query_iff, hUnif k])
        fun u _ => ih u (by simpa [hInr] using h.2 u)).mono (by omega)

theorem forkGapDhAdv_bounded (P : Primitives) {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    (forkGapDhAdv P A).Bounded := by
  have hgo (pF : ForkSpec.Domain → Prop) [DecidablePred pF]
      (pB : (PrimBaseSpec + gapDhOracleSpec).Domain → Prop) [DecidablePred pB]
      (n k : ℕ) (hInl : ∀ q, pF (.inl q) ↔ pB q) (hInr : ¬ pF (.inr ())) (hUnif : ∀ m, ¬ pB (.inl (.inl m)))
      (hTr : ∀ U b, OracleComp.IsQueryBoundP (rawTrace P U b A) pF n)
      (hX : ∀ sk V, pB (.inl (.inr (.x25519 sk V))) → 0 < k) (U V : Bytes) :
      OracleComp.IsQueryBoundP ((forkGapDhAdv P A).run U V) pB (2 * n + k) := by
    dsimp only [forkGapDhAdv, forkRunAt]
    refine (OracleComp.isQueryBoundP_bind (n := 0) (m := 2 * n + k)
      (isQueryBoundP_ofLift_unif ($ᵗ Bool) pB fun m => by
        change OracleComp.IsQueryBoundP (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl m)))) pB 0
        simp [OracleComp.isQueryBoundP_query_iff, hUnif m]) fun bBool _ =>
      (OracleComp.isQueryBoundP_bind (n := n + n) (m := k) (isQueryBoundP_answerChalOnBase_gen hInl hInr hUnif
          (OracleComp.isQueryBoundP_contextFork _ _ _ _ _ n (hTr U (if bBool then 1 else 0))))
        fun res? _ => by
          rcases res? with _ | ⟨tr₁, tr₂⟩
          · simp
          · dsimp only
            exact (OracleComp.isQueryBoundP_query_iff ..).2 (hX _ V)).mono (by omega)).mono (by omega)
  exact ⟨hgo _ _ A.q_ddh 0 (fun q =>
      by rcases q with (_ | _) <;> simp [isForkDdhQuery]) (by simp [isForkDdhQuery]) (by simp)
      (fun U b => rawTrace_isQueryBoundP_ddh P U b hA) (fun _ _ h => by simp at h),
    hgo _ _ A.q_prim 1 (fun q => by rcases q with ((_ | _) | _) <;> simp [isForkPrimQuery, isPrimQuery])
      (by simp [isForkPrimQuery]) (by simp [isPrimQuery])
      (fun U b => rawTrace_isQueryBoundP_prim P U b hA) (fun _ _ _ => Nat.zero_lt_one)⟩

private noncomputable def forkFinish (P : Primitives) (V : Bytes) : Option (Trace × Trace) → Bytes
  | none => List.replicate 32 0
  | some (tr₁, tr₂) => P.x25519 (extractClampedKey tr₁.sigStar tr₂.sigStar tr₁.hUsed tr₂.hUsed) V

private theorem forkGapDhAdv_pointwise_ennreal {P : Primitives}
    (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P) {A : GapSigEufCmaRoAdv} (hA : A.Bounded)
    {u : Bytes} (hu_len : u.length = 32) (v : Bytes) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    let liftComp :=
        simulateQ implLifted (simWithChalDigest P P.isValidDhTriple (P.x25519Base u) (C.edSign
            (clampedScalarZMod u)) A)
    let accU := Pr{let ok ← liftComp}[ok = true]
    let runComp := simulateQ (primBaseImpl P + ddhImpl) ((forkGapDhAdv P A).run (P.x25519Base u) (P.x25519Base v))
    (2 : ℝ≥0∞)⁻¹ * (accU * (accU / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹)) ≤
      Pr{let Z ← runComp}[(P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v))) = true] := by
  intro q_H ddhImpl liftComp accU runComp
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Option (Trace × Trace)) := ⊤
  let U := P.x25519Base u
  let V := P.x25519Base v
  let bTrue := C.edSign (clampedScalarZMod u)
  have hbTrue_bool : bTrue = 0 ∨ bTrue = 1 := C.edSign_bool (clampedScalarZMod u)
  let cfComp := OracleComp.contextFork (wrappedTrace P P.isValidDhTriple U bTrue A) (forkQbChal q_H) (Sum.inr ())
      (forkPoint q_H)
  have haccE_eq : (∑ s : Fin (q_H + 1), Pr{let tr ← wrappedTrace P P.isValidDhTriple U bTrue A}[forkPoint q_H tr =
      some s]) = accU := by
    rw [← _root_.prEvent_isSome_eq_sum,
      prEvent_congr_of_support _ _ _ fun tr htr =>
          by rw [wrappedTrace_forkPoint_isSome_eq_accepted C P.isValidDhTriple u hbTrue_bool hA htr],
      ← prEvent_map _ Trace.accepted (· = true), map_accepted_wrappedTrace_eq, prEvent_eq_evalDist_singleton,
      ← (evalChalZMod_evalDistEq _).evalDist_eq, ← QueryImpl.simulateQ_compose, evalChalZMod_comp_liftChalImpl,
      ← prEvent_eq_evalDist_singleton]
  have hcf_le : accU * (accU / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤ Pr{let r ← cfComp}[r.isSome = true] :=
      by
    have hraw := OracleComp.le_prEvent_isSome_contextFork (wrappedTrace P P.isValidDhTriple U bTrue A) (forkQbChal
        q_H) (Sum.inr ()) (forkPoint q_H)
      (OracleComp.CfReachable.toPathCfReachable (wrappedTrace_forkPoint_cfReachable P P.isValidDhTriple U bTrue A
          q_H))
    have hcard : Fintype.card (ChalZModSpec.Range (Sum.inr ())) = l25519 := ZMod.card l25519
    simpa only [haccE_eq, forkQbChal, hcard] using hraw
  have hforkAt : simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A bTrue U V) =
      forkFinish P V <$> simulateQ evalChalZMod cfComp := by
    unfold forkRunAt
    rw [simulateQ_bind, ← QueryImpl.simulateQ_compose, evalSide_comp_answerChalOnBase,
      QueryImpl.simulateQ_compose, elimSide_contextFork_eq, elimSide_rawTrace_eq, map_eq_bind_pure_comp]
    refine bind_congr fun res? => ?_
    rcases res? with _ | ⟨_, _⟩
    · simp [forkFinish, simulateQ_pure]
    · simp only [Function.comp_apply, forkFinish]
      rw [simulateQ_spec_query]
      rfl
  have hwin_bTrue : Pr{let r ← cfComp}[r.isSome = true] ≤
      Pr{let Z ← simulateQ (primBaseImpl P +
          ddhImpl) (forkRunAt P A bTrue U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] := by
    rw [prEvent_eq_evalDist_of_discrete, ← (evalChalZMod_evalDistEq cfComp).evalDist_eq,
        ← prEvent_eq_evalDist_of_discrete,
      hforkAt, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun r hr hisSome => ?_
    rcases r with _ | ⟨tr₁, tr₂⟩
    · simp at hisSome
    have hr_cf : some (tr₁, tr₂) ∈ support cfComp := by
      rwa [OracleComp.mem_support_iff_evalDist_singleton_pos, (evalChalZMod_evalDistEq cfComp).evalDist_eq,
        ← OracleComp.mem_support_iff_evalDist_singleton_pos] at hr
    obtain ⟨hver₁, hver₂, hchal_eq, hh_ne⟩ :=
        wrappedTrace_contextFork_sound C P.isValidDhTriple u hbTrue_bool A q_H hr_cf
    have hdh := x25519_extractClampedKey_eq hWF C (v := v) hu_len hver₁ hver₂ hchal_eq rfl rfl hh_ne
    dsimp only [forkFinish, Trace.hUsed, V]
    rw [hdh]
    exact beq_self_eq_true _
  have hcoin : (2 : ℝ≥0∞)⁻¹ *
      Pr{let Z ← simulateQ (primBaseImpl P +
          ddhImpl) (forkRunAt P A bTrue U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] ≤
      Pr{let Z ← runComp}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true] := by
    have hrun : runComp = (($ᵗ Bool) >>= fun bBool =>
        simulateQ (primBaseImpl P + ddhImpl) (forkRunAt P A (if bBool then 1 else 0) U V)) := by
      dsimp only [runComp, forkGapDhAdv, liftUnifBase]
      rw [simulateQ_bind, simulateQ_comp_ofLift_unif (primBaseImpl P + ddhImpl)
        (fun n => by change simulateQ (primBaseImpl P + ddhImpl) (liftM ((PrimBaseSpec + gapDhOracleSpec).query (.inl (.inl n)))) = _; rw [simulateQ_spec_query]; rfl)]
    rw [hrun, prEvent_bind_eq_sum_fintype]
    let bGoal : Bool := (bTrue == 1)
    have hs := Finset.single_le_sum (f := fun bBool : Bool => Pr{let z ← $ᵗ Bool}[z = bBool] *
      Pr{let Z ← simulateQ (primBaseImpl P +
          ddhImpl) (forkRunAt P A (if bBool then 1 else 0) U V)}[(P.pow8 Z == P.pow8 (P.x25519 u V)) = true])
      (fun _ _ => zero_le) (Finset.mem_univ bGoal)
    rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool,
      show (if bGoal then (1 : UInt8) else 0) = bTrue by rcases hbTrue_bool with h | h <;> simp [bGoal, h]] at hs
    exact hs
  exact (mul_le_mul_of_nonneg_left (hcf_le.trans hwin_bTrue) zero_le).trans hcoin

/-- Raw quadratic forking-lemma bound reducing `gapSigEufCmaSimExp` to `GapDH` via `forkGapDhAdv`
    after subtracting `xeddsaModLoss q_H`. -/
theorem gapSigEufCmaSim_forking_quad (P : Primitives) (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness P)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded) :
    let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
    let epsSim := max 0 ((𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal - xeddsaModLoss q_H)
    (forkGapDhAdv P A).Bounded ∧ (forkGapDhAdv P A).q_ddh ≤ 2 * A.q_ddh ∧ (forkGapDhAdv P A).q_prim ≤ 2 * A.q_prim +
        1 ∧
    epsSim * (epsSim / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ)) ≤ 2 *
        GapDH P P.isValidDhTriple P.pow8 (forkGapDhAdv P A) := by
  refine ⟨forkGapDhAdv_bounded P hA, le_rfl, le_rfl, ?_⟩
  let _ : MeasurableSpace Bytes := ⊤
  let _ : MeasurableSpace Bool := ⊤
  let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  let liftAt (u : Bytes) : ProbComp Bool :=
    simulateQ implLifted (simWithChalDigest P P.isValidDhTriple (P.x25519Base u) (C.edSign (clampedScalarZMod u))
        A)
  let acc (u : Bytes) : ℝ≥0∞ := Pr{let ok ← liftAt u}[ok = true]
  let gapUV (u v : Bytes) : ProbComp Bool := do
    let Z ← simulateQ (primBaseImpl P + ddhImpl) ((forkGapDhAdv P A).run (P.x25519Base u) (P.x25519Base v))
    pure (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v)))
  let gapU (u : Bytes) : ProbComp Bool := sampleScalar32 >>= gapUV u
  let ELiftE : ℝ≥0∞ := ∫⁻ u, acc u ∂𝒟[sampleScalar32]
  have hELiftE_ne_top : ELiftE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((prEvent_bind_eq_lintegral_of_discrete sampleScalar32 liftAt (· = true)).symm.trans_le (prEvent_le_one _))
  have hSimE_le : 𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true} ≤ ELiftE + ((q_H + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal deltaWide := by
    rw [← prEvent_eq_evalDist_singleton]
    unfold gapSigEufCmaSimExp
    rw [prEvent_bind_eq_lintegral_of_discrete]
    calc ∫⁻ u, Pr{let ok ← gapSigEufCmaSimExpAt P P.isValidDhTriple u (C.edSign (clampedScalarZMod u)) A}[ok =
          true] ∂𝒟[sampleScalar32]
        ≤ ∫⁻ u, acc u + ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide ∂𝒟[sampleScalar32] :=
          lintegral_mono fun u =>
              prEvent_gapSigEufCmaSimExpOnPk_le_lifted_add P P.isValidDhTriple (P.x25519Base u) _ hA
      _ = ELiftE + ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, ← prEvent_true_eq_evalDist_apply_univ,
            OracleComp.prEvent_true_eq_one, mul_one]
  have hSim_le : (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal ≤ ELiftE.toReal + xeddsaModLoss q_H :=
      by
    have hdelta_nn : 0 ≤ deltaWide := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_pos (Nat.cast_pos.mpr l25519_pos) (pow_pos zero_lt_two 512)).le
    have hfin2 : ((q_H + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal deltaWide ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q_H + 1)) ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hELiftE_ne_top, hfin2⟩) hSimE_le
    rw [ENNReal.toReal_add hELiftE_ne_top hfin2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hdelta_nn] at htr
    simpa [xeddsaModLoss, Nat.cast_add, Nat.cast_one] using htr
  have hper_u : ∀ᵐ u ∂𝒟[sampleScalar32],
      acc u * (acc u / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤ 2 * Pr{let ok ← gapU u}[ok = true] :=
    (OracleComp.evalDist_ae_mem_support sampleScalar32).mono fun u hu => by
      have hu_len : u.length = 32 := by
        unfold sampleScalar32 sampleBytes32 at hu
        rw [support_map] at hu
        obtain ⟨_, _, rfl⟩ := hu
        simp [word256ToBytes]
      have hv := le_prEvent_bind_of_forall_le sampleScalar32 (OracleComp.prEvent_true_eq_one _) (gapUV u) (· =
          true) fun v => by
        dsimp only [gapUV]
        rw [bind_pure_comp, prEvent_map]
        exact forkGapDhAdv_pointwise_ennreal hWF C hA hu_len v
      have hm := mul_le_mul_of_nonneg_left hv (zero_le : (0 : ℝ≥0∞) ≤ 2)
      rwa [← mul_assoc, ENNReal.mul_inv_cancel (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, one_mul] at hm
  have hENN_quad : ELiftE * (ELiftE / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) ≤
      2 * 𝒟[gapDhExp P P.isValidDhTriple P.pow8 (forkGapDhAdv P A)] {true} :=
    (ENNReal.lintegral_mul_div_sub_le (μ := 𝒟[sampleScalar32]) Measurable.of_discrete.aemeasurable
      ((q_H + 1 : ℕ) : ℝ≥0∞) (l25519 : ℝ≥0∞)⁻¹ (Filter.Eventually.of_forall fun _ =>
          prEvent_le_one _) hper_u).trans_eq (by
      rw [lintegral_const_mul (2 : ℝ≥0∞) Measurable.of_discrete,
          ← prEvent_bind_eq_lintegral_of_discrete sampleScalar32 gapU (· = true),
        prEvent_eq_evalDist_singleton]; rfl)
  set ELift : ℝ := ELiftE.toReal
  have hQ_pos : 0 < (q_H : ℝ) + 1 := by positivity
  have hELift_quad : ELift * (ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ)) ≤ 2 *
      GapDH P P.isValidDhTriple P.pow8 (forkGapDhAdv P A) := by
    by_cases hneg : ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hneg).trans (mul_nonneg
        (by positivity) ENNReal.toReal_nonneg)
    · push Not at hneg
      have hL_pos : 0 < (l25519 : ℝ) := Nat.cast_pos.mpr l25519_pos
      have hofR : ENNReal.ofReal (ELift * (ELift / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ))) =
          ELiftE * (ELiftE / ((q_H + 1 : ℕ) : ℝ≥0∞) - (l25519 : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hELiftE_ne_top,
          ENNReal.ofReal_sub _ (div_nonneg zero_le_one hL_pos.le), ENNReal.ofReal_div_of_pos hQ_pos,
          ENNReal.ofReal_toReal hELiftE_ne_top, show ENNReal.ofReal ((q_H : ℝ) + 1) = ((q_H + 1 : ℕ) : ℝ≥0∞) by
            rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast],
          one_div, ENNReal.ofReal_inv_of_pos hL_pos, ENNReal.ofReal_natCast]
      rw [← hofR] at hENN_quad
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hENN_quad
      rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hneg.le), ENNReal.toReal_mul,
          ENNReal.toReal_ofNat] at htr
  exact quad_le_of_le_of_nonneg_rhs (le_max_left _ _) (max_le ENNReal.toReal_nonneg (by linarith)) hQ_pos
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hELift_quad

theorem gapSigEufCmaRo_forking_quad_of_sim (P : Primitives) (hWF : WellFormedPrimitivesδ P) (C : XeddsaCurveWitness
    P)
    {A : GapSigEufCmaRoAdv} (hA : A.Bounded)
    (hSim : GapSigEufCmaRo P P.isValidDhTriple A ≤
      (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal +
        xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign)) :
    ∃ B₂ : GapDhAdv,
      let q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
      let eps' := max 0 (GapSigEufCmaRo P P.isValidDhTriple A - xeddsaSimLoss A.q_sig q_H - xeddsaModLoss q_H)
      B₂.Bounded ∧ B₂.q_ddh ≤ 2 * A.q_ddh ∧ B₂.q_prim ≤ 2 * A.q_prim + 1 ∧
      eps' * (eps' / ((q_H : ℝ) + 1) - 1 / (l25519 : ℝ)) ≤ 2 * GapDH P P.isValidDhTriple P.pow8 B₂ := by
  obtain ⟨hB_bound, hB_ddh, hB_prim, hSimQuad⟩ := gapSigEufCmaSim_forking_quad P hWF C hA
  refine ⟨forkGapDhAdv P A, hB_bound, hB_ddh, hB_prim, ?_⟩
  set q_H := xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign
  exact quad_le_of_le_of_nonneg_rhs (le_max_left _ _)
    (max_le (le_max_left _ _)
        ((by linarith : _ ≤ (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal - xeddsaModLoss q_H).trans (le_max_right _ _)))
    (by positivity) (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hSimQuad

theorem gapSigEufCmaRoBoundQuad_of_sim
    (hSim : ∀ (P : Primitives), WellFormedPrimitivesδ P →
        ∀ (C : XeddsaCurveWitness P) (A : GapSigEufCmaRoAdv), A.Bounded →
      GapSigEufCmaRo P P.isValidDhTriple A ≤
        (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal +
          xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign)) :
    GapSigEufCmaRoBoundQuad :=
        fun P hWF ⟨C⟩ A hA => gapSigEufCmaRo_forking_quad_of_sim P hWF C hA (hSim P hWF C A hA)

theorem gapSigEufCmaRoBound_of_sim
    (hSim : ∀ (P : Primitives), WellFormedPrimitivesδ P →
        ∀ (C : XeddsaCurveWitness P) (A : GapSigEufCmaRoAdv), A.Bounded →
      GapSigEufCmaRo P P.isValidDhTriple A ≤
        (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal +
          xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign)) :
    GapSigEufCmaRoBound := gapSigEufCmaRoBound_of_quad (gapSigEufCmaRoBoundQuad_of_sim hSim)

/-- Quadratic forking-lemma bound reducing `GapSigEufCmaRo` to standalone `GapDH`. -/
theorem gapSigEufCmaRoBoundQuad_holds : GapSigEufCmaRoBoundQuad :=
    gapSigEufCmaRoBoundQuad_of_sim gapSigEufCmaRo_le_sim

/-- Closed-form square-root forking-lemma bound reducing `GapSigEufCmaRo` to standalone `GapDH`. -/
theorem gapSigEufCmaRoBound_holds : GapSigEufCmaRoBound := gapSigEufCmaRoBound_of_sim gapSigEufCmaRo_le_sim

end MainReduction

end Computational.Proofs.SignalPqxdh.XeddsaRom.ForkingReduction
