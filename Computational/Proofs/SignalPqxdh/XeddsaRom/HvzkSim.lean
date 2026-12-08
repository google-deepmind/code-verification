/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.MeasureTVDist.Basic
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent

/-!
# HVZK simulation and SHA-512 random-oracle programming for XEdDSA

**Checked by Lean.** Proves the three-hop HVZK signing simulation bound (`xeddsaSimLoss`) in the
SHA-512 random-oracle model for `GapDhWithSignRo` and `GapSigEufCmaRo`: hedged-nonce `H_1`
decoupling, wide modular reduction (`deltaWide`), and Schnorr HVZK random-oracle programming.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim

open scoped MeasureTheory ENNReal
open MeasureTheory (
  Measure IsProbabilityMeasure measure_univ
  lintegral_add_right lintegral_congr lintegral_const lintegral_indicator_one lintegral_mono
)
open OracleComp OracleSpec
open scoped OracleSpec.PrimitiveQuery
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec PrimBaseSpec
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec sigAndDdhSpec
  WellFormedPrimitivesδ
  clampScalar25519 fitBytesRef fitBytesRef_length
  word256ToBytes sampleBytes32 sampleScalar32 sampleRandom64
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (
  l25519 l25519_pos natOfBytesLE bytesOfNatLE
  bytesOfNatLE_length natOfBytesLE_append natOfBytesLE_bytesOfNatLE bytesOfNatLE_natOfBytesLE
  encodeScalarBytes decodeScalarBytes encodeScalarBytes_length decodeScalarBytes_encodeScalarBytes
  encodeScalarBytes_byte31_lt_32
  xeddsaHashPrefix xeddsaHashPrefix_length clearSignBit32
  scalarIsInRange_clearSignBit32_xeddsaHashPrefix append_ne_xeddsaHashPrefix_append
  clampScalar25519_length clampedScalarZMod
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  edDummy edBaseMul
  sha512RoSpec sha512RoBaseImpl Sha512RoComp sha512RoImpl
  xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl primBaseRoImpl
  XeddsaRomOracleSpec
  isRomPrimQuery isRomPrimVerifyQuery isRomPrimSigSignQuery
  isRomDirectRoQuery isRomSigChalQuery isRomDdhChalQuery
  GapDhWithSignRoAdv GapDhWithSignRo gapDhWithSignRoExp
  GapSigEufCmaRoAdv GapSigEufCmaRo gapSigEufCmaRoExp
  XeddsaCurveWitness
  wideRem deltaWide xeddsaChalBudget xeddsaSimLoss
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Roundtrip (
  compress_edBaseMul xeddsaSignFromDigests
)

/-! ## Simulated-signing oracle and ROM game variants -/

/-- Simulated XEdDSA signing in `Sha512RoComp` given public key `pk` and candidate Edwards sign bit
    `bSim` without the secret scalar, programming uncached challenge entries into the random-oracle
    cache. -/
@[expose] def xeddsaSimSign (P : Primitives) (pk : Bytes) (bSim : UInt8) (m : Bytes) :
    Sha512RoComp Bytes := do
  let edPk := (P.montToEd pk bSim).getD (edDummy P)
  let capA := P.compress edPk
  let minusCapA := P.edNeg edPk
  let sVal ← liftM (m := ProbComp) ($ᵗ (ZMod l25519))
  let hDigest ← liftM (m := ProbComp) sampleRandom64
  let h := P.scalarFromWide hDigest
  let s := encodeScalarBytes sVal
  let capR := P.compress (P.doubleScalarMulBasepoint h minusCapA s)
  let signBitByte : UInt8 := (bSim &&& 1) <<< 7
  modify fun cache =>
    match cache (capR ++ capA ++ m) with
    | some _ => cache
    | none   => cache.cacheQuery (capR ++ capA ++ m) hDigest
  return (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte])

@[expose] def gapDhWithSignRoExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (u v : Bytes) (A : GapDhWithSignRoAdv) : ProbComp Bool := do
  let U := P.x25519Base u
  let V := P.x25519Base v
  let sigImpl : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => do
    let r ← liftM (m := ProbComp) sampleRandom64
    simulateQ sha512RoImpl (xeddsaSignRo P u m r)
  let ddhImpl : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) =>
    pure (isValidDhTriple X Y Z)
  let Z ← (simulateQ (primBaseRoImpl P + (sigImpl + ddhImpl)) (A.run U V)).run' ∅
  return (pow8 Z == pow8 (P.x25519 u V))

/-- Simulated candidate-output computation of `A` on public keys `(U, V)` and candidate sign bit
    `bSim` without `u` or `v`. -/
@[expose] def gapDhWithSignSimRun (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (U V : Bytes) (bSim : UInt8) (A : GapDhWithSignRoAdv) : ProbComp Bytes :=
  let sigImpl : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) =>
    xeddsaSimSign P U bSim m
  let ddhImpl : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) =>
    pure (isValidDhTriple X Y Z)
  (simulateQ (primBaseRoImpl P + (sigImpl + ddhImpl)) (A.run U V)).run' ∅

@[expose] def gapDhWithSignSimExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (u v : Bytes) (bSim : UInt8) (A : GapDhWithSignRoAdv) : ProbComp Bool := do
  let Z ← gapDhWithSignSimRun P isValidDhTriple (P.x25519Base u) (P.x25519Base v) bSim A
  return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))

/-- Simulated `GapDhWithSignRo` experiment using the Edwards sign bit `C.edSign (clampedScalarZMod u)`. -/
@[expose] def gapDhWithSignSimExp (P : Primitives) (C : XeddsaCurveWitness P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A : GapDhWithSignRoAdv) : ProbComp Bool := do
  let u ← sampleScalar32
  let v ← sampleScalar32
  gapDhWithSignSimExpAt P isValidDhTriple pow8 u v (C.edSign (clampedScalarZMod u)) A

@[expose] def gapSigEufCmaRoExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (A : GapSigEufCmaRoAdv) : ProbComp Bool := do
  let pk := P.sigPkGen sk
  let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (.sign m) => do
      let r ← liftM (m := ProbComp) sampleRandom64
      let sig ← liftM (m := Sha512RoComp) (simulateQ sha512RoImpl (xeddsaSignRo P sk m r))
      modify (m :: ·)
      return sig
  let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImpl :=
    (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
  let checkInRo : Sha512RoComp Bool := do
    let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
    let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk mStar sigStar)
    return (ok && decide (mStar ∉ signedMsgs))
  checkInRo.run' ∅

/-- Simulated EUF-CMA ROM experiment parameterized by public key `pk` and candidate sign bit `bSim`
    without `sk`. -/
@[expose] def gapSigEufCmaSimExpOnPk (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : ProbComp Bool := do
  let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (.sign m) => do
      let sig ← liftM (m := Sha512RoComp) (xeddsaSimSign P pk bSim m)
      modify (m :: ·)
      return sig
  let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
    fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let fullImpl :=
    (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
  let checkInRo : Sha512RoComp Bool := do
    let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
    let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk mStar sigStar)
    return (ok && decide (mStar ∉ signedMsgs))
  checkInRo.run' ∅

abbrev gapSigEufCmaSimExpAt (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (bSim : UInt8) (A : GapSigEufCmaRoAdv) : ProbComp Bool :=
  gapSigEufCmaSimExpOnPk P isValidDhTriple (P.x25519Base sk) bSim A

/-- Simulated EUF-CMA ROM experiment using the Edwards sign bit `C.edSign (clampedScalarZMod sk)`. -/
@[expose] def gapSigEufCmaSimExp (P : Primitives) (C : XeddsaCurveWitness P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (A : GapSigEufCmaRoAdv) : ProbComp Bool := do
  let sk ← sampleScalar32
  gapSigEufCmaSimExpAt P isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A

/-! ## Uniform characterization of `sampleRandom64` and `deltaWide` TV bound -/

private theorem word256ToBytes_length (w : BitVec 256) : (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

private theorem word256ToBytes_eq_bytesOfNatLE (w : BitVec 256) :
    word256ToBytes w = bytesOfNatLE 32 w.toNat := by
  apply List.ext_getElem (by rw [word256ToBytes_length, bytesOfNatLE_length])
  intro i _ hi2
  apply UInt8.toNat_inj.mp
  have hL : (word256ToBytes w)[i].toNat = (w.toNat / 256 ^ i) % 256 := by
    simp only [word256ToBytes, List.getElem_ofFn, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul], UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
  have hgetD : (bytesOfNatLE 32 w.toNat)[i] = (bytesOfNatLE 32 w.toNat).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl
  exact hL.trans (show (bytesOfNatLE 32 w.toNat)[i].toNat = (w.toNat / 256 ^ i) % 256 by
    rw [hgetD, Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519.getD_toNat_eq_div_mod,
      natOfBytesLE_bytesOfNatLE,
      Nat.mod_eq_of_lt (a := w.toNat) (b := 256 ^ 32)
        (by have := w.isLt; have h256 : (2 : ℕ) ^ 256 = 256 ^ 32 := (by show 2 ^ (8 * 32) = (2 ^ 8) ^ 32; rw [pow_mul]); omega)]).symm

private theorem append_word256ToBytes_eq_bytesOfNatLE (w1 w2 : BitVec 256) :
    word256ToBytes w1 ++ word256ToBytes w2 = bytesOfNatLE 64 (w1.toNat + 2 ^ 256 * w2.toNat) := by
  have hlen : (word256ToBytes w1 ++ word256ToBytes w2).length = 64 := by simp [word256ToBytes_length]
  conv_lhs => rw [← bytesOfNatLE_natOfBytesLE (word256ToBytes w1 ++ word256ToBytes w2), hlen]
  rw [natOfBytesLE_append, word256ToBytes_length, word256ToBytes_eq_bytesOfNatLE w1,
    word256ToBytes_eq_bytesOfNatLE w2, natOfBytesLE_bytesOfNatLE, natOfBytesLE_bytesOfNatLE,
    show (256 : ℕ) ^ 32 = 2 ^ 256 by show (2 ^ 8) ^ 32 = 2 ^ (8 * 32); rw [← pow_mul],
    Nat.mod_eq_of_lt w1.isLt, Nat.mod_eq_of_lt w2.isLt]

private def bitVecPairEquivFinMul (n : ℕ) : (BitVec n × BitVec n) ≃ Fin (2 ^ n * 2 ^ n) where
  toFun p := ⟨p.1.toNat + 2 ^ n * p.2.toNat, by
    have h1 := p.1.isLt
    have h2 : p.2.toNat + 1 ≤ 2 ^ n := p.2.isLt
    calc p.1.toNat + 2 ^ n * p.2.toNat < 2 ^ n + 2 ^ n * p.2.toNat := by omega
      _ = 2 ^ n * (p.2.toNat + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left (2 ^ n) h2⟩
  invFun k := (BitVec.ofNat n (k.val % 2 ^ n), BitVec.ofNat n (k.val / 2 ^ n))
  left_inv := fun ⟨w1, w2⟩ => by
    have h1 := w1.isLt; have hpos : 0 < (2 : ℕ) ^ n := by positivity
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
    · simp only [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · simp only [BitVec.toNat_ofNat, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add,
        Nat.mod_eq_of_lt w2.isLt]
  right_inv k := by
    ext
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity : 0 < (2 : ℕ) ^ n)),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul k.isLt), Nat.mod_add_div]

private theorem sampleRandom64_length {bs : Bytes} (h : bs ∈ support sampleRandom64) : bs.length = 64 := by
  unfold sampleRandom64 sampleBytes32 at h
  simp only [support_bind, support_map, support_pure, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff] at h
  rcases h with ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩
  simp [word256ToBytes_length]

private theorem sampleRandom64_evalDistEq_fin :
    sampleRandom64 =ᵈ ((fun k : Fin (2 ^ 256 * 2 ^ 256) => bytesOfNatLE 64 k.val) <$> ($ᵗ Fin (2 ^ 256 * 2 ^ 256))) :=
        by
  have hBind : sampleRandom64 =
      (($ᵗ BitVec 256) >>= fun w1 => ($ᵗ BitVec 256) >>= fun w2 =>
        pure (bytesOfNatLE 64 ((bitVecPairEquivFinMul 256 (w1, w2)).val))) := by
    unfold sampleRandom64 sampleBytes32
    rw [bind_map_left]
    congr 1
    funext w1
    rw [bind_map_left]
    congr 1
    funext w2
    rw [append_word256ToBytes_eq_bytesOfNatLE]
    rfl
  refine evalDistEq_iff_evalDist_eq.mpr (letI : MeasurableSpace Bytes := ⊤; Measure.ext fun A _ => ?_)
  change 𝒟[sampleRandom64] {x | x ∈ A} = 𝒟[_] {x | x ∈ A}
  have hbij : Function.Bijective (Function.uncurry fun w1 w2 => bitVecPairEquivFinMul 256 (w1, w2)) :=
    (bitVecPairEquivFinMul 256).bijective
  rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete, prEvent_map,
    ← SampleableType.prEvent_uniformSample_pair_of_bijective hbij
      (fun k : Fin (2 ^ 256 * 2 ^ 256) => bytesOfNatLE 64 k.val ∈ A), hBind]
  simp only [prEvent_norm]

private theorem two56_pow_64_eq : (256 : ℕ) ^ 64 = 2 ^ 256 * 2 ^ 256 := by
  calc (256 : ℕ) ^ 64 = (2 ^ 8) ^ (32 + 32) := rfl
    _ = (2 ^ 8) ^ 32 * (2 ^ 8) ^ 32 := pow_add _ 32 32
    _ = 2 ^ 256 * 2 ^ 256 := by rw [← pow_mul]

private theorem prEvent_sampleRandom64_inj_eq_le {α : Type} {f : Bytes → α}
    (hf : ∀ r1 r2 : Bytes, r1.length = 64 → r2.length = 64 → f r1 = f r2 → r1 = r2) (y : α) :
    Pr{let r ← sampleRandom64}[f r = y] ≤ ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleRandom64_evalDistEq_fin.prEvent_eq, prEvent_map, SampleableType.prEvent_uniformSample,
      Fintype.card_fin]
  have hcard : (Finset.univ.filter (fun k : Fin (2 ^ 256 * 2 ^ 256) => f (bytesOfNatLE 64 k.val) = y)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hnat := congrArg natOfBytesLE (hf _ _ (bytesOfNatLE_length 64 a.val) (bytesOfNatLE_length 64 b.val)
          (ha.trans hb.symm))
      rw [natOfBytesLE_bytesOfNatLE, natOfBytesLE_bytesOfNatLE, two56_pow_64_eq,
        Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hnat
      exact Fin.ext hnat
  calc _ ≤ (1 : ℝ≥0∞) / ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞) := by
        gcongr
        exact_mod_cast hcard
    _ = _ := one_div _

private theorem card_fin_mod_fiber {M L : ℕ} [NeZero L] (z : ZMod L) :
    (Finset.univ.filter (fun k : Fin M => (k.val : ZMod L) = z)).card =
      M / L + if z.val < M % L then 1 else 0 := by
  classical
  have hL : 0 < L := NeZero.pos L
  set Q := M / L
  set N := Q + if z.val < M % L then 1 else 0
  have hdiv : L * Q + M % L = M := Nat.div_add_mod M L
  have hrem : M % L < L := Nat.mod_lt M hL
  have hzlt : z.val < L := z.val_lt
  symm
  rw [← Finset.card_fin N]
  refine Finset.card_bij (fun (q : Fin N) _ => ⟨L * q.val + z.val, by
      have hq := q.isLt
      dsimp only [N] at hq
      split_ifs at hq with hlt
      · have := Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp hq)
        omega
      · have : L * q.val + L ≤ L * Q :=
          by simpa [mul_add] using Nat.mul_le_mul_left L (show q.val + 1 ≤ Q by omega)
        omega⟩)
    (fun q _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val])
    (fun q1 _ q2 _ heq =>
        Fin.ext (Nat.eq_of_mul_eq_mul_left hL (by have := congrArg Fin.val heq; dsimp at this; omega)))
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hmod : k.val % L = z.val := by
        have := congrArg ZMod.val hk
        rwa [ZMod.val_natCast] at this
      have hdec : L * (k.val / L) + z.val = k.val := by
        rw [← hmod]
        exact Nat.div_add_mod k.val L
      refine ⟨⟨k.val / L, ?_⟩, Finset.mem_univ _, Fin.ext hdec⟩
      by_contra hge; have hqge : N ≤ k.val / L := Nat.le_of_not_lt hge
      have hmul := Nat.mul_le_mul_left L hqge
      have hklt := k.isLt
      dsimp only [N] at hmul; split_ifs at hmul <;> nlinarith)

private theorem measureETVDist_fin_mod_zmod (M L : ℕ) [NeZero M] [NeZero L] :
    letI : MeasurableSpace (ZMod L) := ⊤
    measureETVDist (((fun k : Fin M => (k.val : ZMod L)) <$> ($ᵗ Fin M))) ($ᵗ (ZMod L)) ≤
      ENNReal.ofReal (((M % L : ℕ) : ℝ) * ((L - M % L : ℕ) : ℝ) / ((L : ℝ) * (M : ℝ))) := by
  classical
  let : MeasurableSpace (ZMod L) := ⊤
  have hM_pos_nat : 0 < M := NeZero.pos M
  have hL_pos_nat : 0 < L := NeZero.pos L
  refine iSup_le fun Sm => ?_
  set S := Sm.1
  let pM : Fin M → Prop := fun k => (k.val : ZMod L) ∈ S
  let pL : ZMod L → Prop := (· ∈ S)
  have hmap_eq : 𝒟[(fun k : Fin M => (k.val : ZMod L)) <$> ($ᵗ Fin M)] S =
      ENNReal.ofReal ((Finset.univ.filter pM).card / (M : ℝ)) := by
    change 𝒟[_] {z | z ∈ S} = _
    rw [← prEvent_eq_evalDist_of_discrete, prEvent_map]
    simpa only [pM, Fintype.card_fin, Nat.cast_id] using SampleableType.prEvent_uniformSample_eq_ofReal pM
  have hunif_eq : 𝒟[$ᵗ (ZMod L)] S = ENNReal.ofReal ((Finset.univ.filter pL).card / (L : ℝ)) := by
    change 𝒟[_] {z | z ∈ S} = _
    rw [← prEvent_eq_evalDist_of_discrete]
    simpa only [pL, ZMod.card] using SampleableType.prEvent_uniformSample_eq_ofReal pL
  rw [hmap_eq, hunif_eq]
  set F := Finset.univ.filter pL
  set R := M % L
  set Q := M / L
  set F_lo := F.filter (fun z => z.val < R)
  set F_hi := F.filter (fun z => ¬ z.val < R)
  set a := F_lo.card
  set b := F_hi.card
  have hsplit : F = F_lo ∪ F_hi := by
    ext z
    simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint F_lo F_hi :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
          by simp only [F_lo, F_hi, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hF_card : F.card = a + b := by rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hrem_lt : R < L := Nat.mod_lt M hL_pos_nat
  have ha_le : a ≤ R := (Finset.card_le_card_of_injOn ZMod.val
    (fun z hz => by simp only [F_lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hz ⊢; exact hz.2)
    (fun _ _ _ _ h => ZMod.val_injective L h)).trans_eq (Finset.card_range R)
  have hb_le : b ≤ L - R := (Finset.card_le_card_of_injOn (fun z => z.val - R)
    (fun z hz => by simp only [F_hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hz ⊢; have := z.val_lt; omega)
    (fun z1 h1 z2 h2 heq =>
        by simp only [F_hi, Finset.mem_coe, Finset.mem_filter] at h1 h2; exact ZMod.val_injective L (by dsimp at heq; omega))).trans_eq (Finset.card_range _)
  have hM_card : (Finset.univ.filter pM).card = (a + b) * Q + a := by
    have hbi : Finset.univ.filter pM = F.biUnion (fun z =>
        Finset.univ.filter (fun k : Fin M => (k.val : ZMod L) = z)) := by
      ext k
      simp [F, pM, pL]
    rw [hbi, Finset.card_biUnion (fun z1 _ z2 _ hne => Finset.disjoint_left.mpr fun k h1 h2 =>
        by simp at h1 h2; exact hne (h1.symm.trans h2)),
      hsplit, Finset.sum_union hdisj]
    have hlo : ∑ z ∈ F_lo, (Finset.univ.filter (fun k : Fin M => (k.val : ZMod L) = z)).card = a * (Q + 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => Q + 1) fun z hz => by
        simp only [F_lo, Finset.mem_filter] at hz
        have hlt : z.val < M % L := hz.2
        rw [card_fin_mod_fiber z]
        simp [hlt, Q]]
      simp [a]
    have hhi : ∑ z ∈ F_hi, (Finset.univ.filter (fun k : Fin M => (k.val : ZMod L) = z)).card = b * Q := by
      rw [Finset.sum_congr rfl (g := fun _ => Q) fun z hz => by
        simp only [F_hi, Finset.mem_filter] at hz
        have hge : ¬ z.val < M % L := hz.2
        rw [card_fin_mod_fiber z]
        simp [hge, Q]]
      simp [b]
    rw [hlo, hhi]
    ring
  rw [hM_card, hF_card]
  set x : ℝ := (((a + b) * Q + a : ℕ) : ℝ) / (M : ℝ)
  set y : ℝ := ((a + b : ℕ) : ℝ) / (L : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have habs_le : |x - y| ≤ ((R : ℝ) * ((L - R : ℕ) : ℝ)) / ((L : ℝ) * (M : ℝ)) := by
    have hdiv_real : (L : ℝ) * (Q : ℝ) + (R : ℝ) = (M : ℝ) := by exact_mod_cast Nat.div_add_mod M L
    have hsub_real : ((L - R : ℕ) : ℝ) = (L : ℝ) - (R : ℝ) := Nat.cast_sub hrem_lt.le
    have ha_real : (a : ℝ) ≤ R := by exact_mod_cast ha_le
    have hb_real : (b : ℝ) ≤ ((L - R : ℕ) : ℝ) := by exact_mod_cast hb_le
    have hdiff : x - y = ((a : ℝ) * ((L - R : ℕ) : ℝ) - (b : ℝ) * (R : ℝ)) / ((L : ℝ) * (M : ℝ)) := by
      dsimp only [x, y]
      push_cast
      rw [hsub_real]
      field_simp [hL_pos.ne', hM_pos.ne']
      nlinarith [hdiv_real]
    rw [hdiff, abs_div, abs_of_pos (mul_pos hL_pos hM_pos)]
    gcongr
    rw [abs_le]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((L - R : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  rcases le_total x y with hxy | hyx
  · rw [ENNReal.absDiff, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hxy), zero_add, ← ENNReal.ofReal_sub y hx0]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by rwa [abs_sub_comm]))
  · rw [ENNReal.absDiff, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hyx), add_zero, ← ENNReal.ofReal_sub x hy0]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans habs_le)

private theorem measureETVDist_decode_sampleRandom64_zmod :
    letI : MeasurableSpace (ZMod l25519) := ⊤
    measureETVDist (decodeScalarBytes <$> sampleRandom64) ($ᵗ (ZMod l25519)) ≤ ENNReal.ofReal deltaWide := by
  let : MeasurableSpace (ZMod l25519) := ⊤
  have heq : 𝒟[decodeScalarBytes <$> sampleRandom64] =
      𝒟[(fun k : Fin (2 ^ 256 * 2 ^ 256) => (k.val : ZMod l25519)) <$> ($ᵗ Fin (2 ^ 256 * 2 ^ 256))] := by
    let : MeasurableSpace Bytes := ⊤
    let : MeasurableSpace (Fin (2 ^ 256 * 2 ^ 256)) := ⊤
    rw [evalDist_map_of_discrete, sampleRandom64_evalDistEq_fin.evalDist_eq, evalDist_map_of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete, evalDist_map_of_discrete,
          SampleableType.evalDist_uniformSample]
    have hfun : (decodeScalarBytes ∘ fun k : Fin (2 ^ 256 * 2 ^ 256) => bytesOfNatLE 64 k.val) =
        (fun k : Fin (2 ^ 256 * 2 ^ 256) => (k.val : ZMod l25519)) := funext fun k => by
      simp only [Function.comp_apply, decodeScalarBytes, natOfBytesLE_bytesOfNatLE, two56_pow_64_eq,
          Nat.mod_eq_of_lt k.isLt]
    rw [hfun]
  calc measureETVDist (decodeScalarBytes <$> sampleRandom64) ($ᵗ (ZMod l25519))
      = Measure.etvDist 𝒟[decodeScalarBytes <$> sampleRandom64] 𝒟[$ᵗ (ZMod l25519)] := rfl
    _ = Measure.etvDist 𝒟[(fun k : Fin (2 ^ 256 * 2 ^ 256) => (k.val : ZMod l25519)) <$> ($ᵗ Fin
        (2 ^ 256 * 2 ^ 256))] 𝒟[$ᵗ (ZMod l25519)] := by rw [heq]
    _ ≤ ENNReal.ofReal ((((2 ^ 256 * 2 ^ 256) % l25519 : ℕ) : ℝ) *
        ((l25519 - (2 ^ 256 * 2 ^ 256) % l25519 : ℕ) : ℝ) / ((l25519 : ℝ) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ))) :=
        measureETVDist_fin_mod_zmod (2 ^ 256 * 2 ^ 256) l25519
    _ = ENNReal.ofReal deltaWide := by
        congr 1
        unfold deltaWide wideRem
        rw [show 2 ^ 256 * 2 ^ 256 = 2 ^ 512 by rw [← pow_add], Nat.cast_pow, Nat.cast_ofNat]

/-! ## Query-budget combinators and non-`H_1` cache projection -/

private theorem fitBytesRef_of_length_eq {n : ℕ} {bs : Bytes} (h : bs.length = n) : fitBytesRef n bs = bs := by
  simp [fitBytesRef, h]

private theorem isQueryBoundP_or_of_disjoint {ι α : Type} {spec : OracleSpec ι}
    {oa : OracleComp spec α} {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hdisj : ∀ t, ¬ (p₁ t ∧ p₂ t)) {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP (fun t => p₁ t ∨ p₂ t) (n₁ + n₂) :=
  OracleComp.IsQueryBoundP.proj (fun b : ℕ × ℕ => b.1 + b.2)
    (fun t b hcan hp => by
      rcases hp with h | h
      · have := hcan.1.resolve_left (not_not.mpr h)
        omega
      · have := hcan.2.resolve_left (not_not.mpr h)
        omega)
    (fun t b hcan => by
      by_cases hp1 : p₁ t
      · have hp2 : ¬ p₂ t := fun h => hdisj t ⟨hp1, h⟩
        have := hcan.1.resolve_left (not_not.mpr hp1)
        simp only [hp1, hp2, true_or, ↓reduceIte]
        omega
      · by_cases hp2 : p₂ t
        · have := hcan.2.resolve_left (not_not.mpr hp2)
          simp only [hp1, hp2, or_true, ↓reduceIte]
          omega
        · simp [hp1, hp2])
    (h₁.and_isQueryBound_pair h₂)

private def isRomGrowthQuery : (((ℕ ⊕ PrimQuery) ⊕ Bytes) ⊕ (SigQuery ⊕ DdhQuery)) → Bool :=
  fun q => isRomDirectRoQuery q || isRomPrimVerifyQuery q || isRomPrimSigSignQuery q

private theorem isQueryBoundP_growth_of_bounds {α : Type}
    {oa : OracleComp XeddsaRomOracleSpec α} {q_ro q_verify q_prim_sigSign : ℕ}
    (h_ro : oa.IsQueryBoundP (fun q => isRomDirectRoQuery q = true) q_ro)
    (h_ver : oa.IsQueryBoundP (fun q => isRomPrimVerifyQuery q = true) q_verify)
    (h_psig : oa.IsQueryBoundP (fun q => isRomPrimSigSignQuery q = true) q_prim_sigSign) :
    oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) (xeddsaChalBudget q_ro q_verify q_prim_sigSign) := by
  have h12 := isQueryBoundP_or_of_disjoint (fun q ⟨h1, h2⟩ => by rcases q with (((_ | _) | _) | (_ | _)) <;> simp [
                                                                 isRomDirectRoQuery,
                                                                     isRomPrimVerifyQuery] at h1 h2) h_ro h_ver
  have h123 := isQueryBoundP_or_of_disjoint (fun q ⟨h1, h2⟩ => by
    rcases q with (((_ | pq) | _) | (_ | _))
    · simp [isRomPrimSigSignQuery] at h2
    · cases pq <;> simp [isRomDirectRoQuery, isRomPrimVerifyQuery, isRomPrimSigSignQuery] at h1 h2
    · simp [isRomPrimSigSignQuery] at h2
    · simp [isRomPrimSigSignQuery] at h2
    · simp [isRomPrimSigSignQuery] at h2) h12 h_psig
  exact (OracleComp.isQueryBoundP_congr_pred fun q => by simp [isRomGrowthQuery, Bool.or_eq_true]).mpr h123

private def isH1 (t : Bytes) : Bool := t.take 32 == xeddsaHashPrefix

private theorem isH1_eq_false_of_inRange {capR rest : Bytes}
    (hlen : capR.length = 32) (hrange : _root_.SignalPqxdh.scalarIsInRange (clearSignBit32 capR) = true) :
    isH1 (capR ++ rest) = false := by
  unfold isH1
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  cases hbeq : (capR == xeddsaHashPrefix)
  · rfl
  · rw [eq_of_beq hbeq, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at hrange
    exact absurd hrange Bool.false_ne_true

private def projNonH1 (c : sha512RoSpec.QueryCache) : sha512RoSpec.QueryCache :=
  QueryCache.ofFn fun t => if isH1 t then none else c t

@[simp] private theorem projNonH1_apply (c : sha512RoSpec.QueryCache) (t : Bytes) :
    projNonH1 c t = if isH1 t then none else c t := rfl
@[simp] private theorem projNonH1_empty : projNonH1 ∅ = ∅ := by ext t; simp [projNonH1_apply]

private theorem projNonH1_cacheQuery (c : sha512RoSpec.QueryCache) (t u : Bytes) :
    projNonH1 (c.cacheQuery t u) = if isH1 t then projNonH1 c else (projNonH1 c).cacheQuery t u := by
  ext s
  by_cases hst : s = t
  · subst hst; by_cases ht : isH1 s = true <;> simp [projNonH1_apply, ht]
  · by_cases ht : isH1 t = true <;> simp [projNonH1_apply, ht, QueryCache.cacheQuery_of_ne _ _ hst]

private def logSigQuery :
    QueryImpl XeddsaRomOracleSpec (StateT (List Bytes) (OracleComp XeddsaRomOracleSpec))
  | .inr (.inl (.sign m)) => StateT.mk fun s =>
      (fun sig => (sig,
          m :: s)) <$> (liftM (XeddsaRomOracleSpec.query (.inr (.inl (.sign m)))) : OracleComp XeddsaRomOracleSpec
              Bytes)
  | q => StateT.mk fun s =>
      (fun u => (u,
          s)) <$> (liftM (XeddsaRomOracleSpec.query q) : OracleComp XeddsaRomOracleSpec (XeddsaRomOracleSpec.Range
              q))

private theorem isQueryBoundP_logSigQuery {α : Type} {p : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp XeddsaRomOracleSpec α} {n : ℕ} (h : oa.IsQueryBoundP p n) (msgs : List Bytes) :
    ((simulateQ logSigQuery oa).run msgs).IsQueryBoundP p n :=
  h.simulateQ_run_StateT_of_step (fun q s => by
    rcases q with (((_ | _) | _) | (⟨_⟩ | _)) <;>
      (dsimp only [logSigQuery]; rw [StateT.run_mk, isQueryBoundP_map_iff,
          isQueryBoundP_query_iff]; intro hp; simp [hp])) msgs

private theorem simulateQ_stateSig_eq_logSigQuery {α : Type}
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sigHandler : QueryImpl sigOracleSpec Sha512RoComp) (oa : OracleComp XeddsaRomOracleSpec α) (msgs : List Bytes)
        :
    let sigImplState : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
      fun (.sign m) => do let sig ← liftM (m := Sha512RoComp) (sigHandler (.sign m)); modify (m :: ·); return sig
    let ddhImplState : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
        fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    let ddhImplBase : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    (simulateQ ((primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) +
        (sigImplState + ddhImplState)) oa).run msgs =
      simulateQ (primBaseRoImpl P + (sigHandler + ddhImplBase)) ((simulateQ logSigQuery oa).run msgs) := by
  dsimp only
  induction oa using OracleComp.inductionOn generalizing msgs with
  | pure _ => simp [simulateQ_pure]
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind]
    rcases q with (((_ | _) | _) | (sq | ⟨X, Y, Z⟩))
    · simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind, simulateQ_map, bind_map_left, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map]
      congr 1
      funext u
      exact ih u msgs
    · simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind, simulateQ_map, bind_map_left, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map]
      congr 1
      funext u
      exact ih u msgs
    · simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind, simulateQ_map, bind_map_left, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map]
      congr 1
      funext u
      exact ih u msgs
    · cases sq with | sign m =>
      simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_bind,
        StateT.run_monadLift, monadLift_self, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_map, bind_map_left, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      congr 1
      funext sig
      exact ih sig (m :: msgs)
    · simp only [logSigQuery, StateT.run_mk, QueryImpl.add_apply_inr, StateT.run_pure, pure_bind, simulateQ_map,
        bind_map_left, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact ih (isValidDhTriple X Y Z) msgs

/-! ## Hedged-nonce `H_1` decoupling -/

private def h1Input (sk m r : Bytes) : Bytes := xeddsaHashPrefix ++ clampScalar25519 sk ++ m ++ fitBytesRef 64 r

private theorem h1Input_isH1 (sk m r : Bytes) : isH1 (h1Input sk m r) = true := by
  unfold h1Input isH1
  rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  exact beq_self_eq_true _

private theorem h1Input_inj_on_64 (sk m : Bytes) :
    ∀ r1 r2 : Bytes, r1.length = 64 → r2.length = 64 → h1Input sk m r1 = h1Input sk m r2 → r1 = r2 :=
        fun r1 r2 h1 h2 heq => by
  have := List.append_cancel_left (show xeddsaHashPrefix ++ clampScalar25519 sk ++ m ++ fitBytesRef 64 r1 =
      _ from heq)
  rwa [fitBytesRef_of_length_eq h1, fitBytesRef_of_length_eq h2] at this

private def ddhStateImpl (σ : Type) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) :
    QueryImpl gapDhOracleSpec (StateT σ ProbComp) := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)

private def mkRomImpl {σ : Type} (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (ro : QueryImpl sha512RoSpec (StateT σ ProbComp)) (sig : QueryImpl sigOracleSpec (StateT σ ProbComp)) :
    QueryImpl XeddsaRomOracleSpec (StateT σ ProbComp) :=
  ((QueryImpl.ofLift unifSpec (StateT σ ProbComp) + (fun q => simulateQ ro (primRoStep P q))) + ro) +
    (sig + ddhStateImpl σ isValidDhTriple)

@[simp] private theorem mkRomImpl_unif {σ : Type} (P ddh ro sig) (n : ℕ) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inl (.inl n))) = QueryImpl.ofLift unifSpec (StateT σ ProbComp) n := rfl
@[simp] private theorem mkRomImpl_prim {σ : Type} (P ddh ro sig) (pq : PrimQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inl (.inr pq))) = simulateQ ro (primRoStep P pq) := rfl
@[simp] private theorem mkRomImpl_ro {σ : Type} (P ddh ro sig) (bs : Bytes) :
    mkRomImpl (σ := σ) P ddh ro sig (.inl (.inr bs)) = ro bs := rfl
@[simp] private theorem mkRomImpl_sig {σ : Type} (P ddh ro sig) (sq : SigQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inr (.inl sq)) = sig sq := rfl
@[simp] private theorem mkRomImpl_ddh {σ : Type} (P ddh ro sig) (dq : DdhQuery) :
    mkRomImpl (σ := σ) P ddh ro sig (.inr (.inr dq)) = ddhStateImpl σ ddh dq := rfl

private theorem sha512RoImpl_run_some {t : Bytes} {c : sha512RoSpec.QueryCache} {v : Bytes} (h : c t = some v) :
    (sha512RoImpl t).run c = pure (v, c) := QueryImpl.withCaching_run_some sha512RoBaseImpl h

private theorem sha512RoImpl_run_none {t : Bytes} {c : sha512RoSpec.QueryCache} (h : c t = none) :
    (sha512RoImpl t).run c = (fun v => (v, c.cacheQuery t v)) <$> sampleRandom64 :=
  QueryImpl.withCaching_run_none sha512RoBaseImpl h

private def sigRoImpl₀ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => do let r ← liftM (m := ProbComp) sampleRandom64; simulateQ sha512RoImpl (xeddsaSignRo P sk m r)

private def sigRoImpl₁ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => StateT.mk fun advC =>
    sampleRandom64 >>= fun h1Digest =>
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
      (sha512RoImpl (capR ++ capA ++ m)).run advC >>= fun p2 =>
          pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)

private def sigRoImpl₃ (P : Primitives) (pk : Bytes) (bSim : UInt8) : QueryImpl sigOracleSpec Sha512RoComp :=
  fun (.sign m) => xeddsaSimSign P pk bSim m

private abbrev impl₀ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₀ P sk)
private abbrev impl₁ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₁ P sk)
private abbrev impl₃ (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (pk : Bytes) (bSim : UInt8) :=
  mkRomImpl P ddh sha512RoImpl (sigRoImpl₃ P pk bSim)

private abbrev Hop1State : Type := (sha512RoSpec.QueryCache × sha512RoSpec.QueryCache) × Bool

private def unionCache (advC sigC : sha512RoSpec.QueryCache) : sha512RoSpec.QueryCache :=
  QueryCache.ofFn fun k => match sigC k with | some v => some v | none => advC k

private theorem unionCache_cacheQuery_adv {advC sigC : sha512RoSpec.QueryCache} {t : Bytes} (hsig : sigC t =
    none) (v : Bytes) :
    unionCache (advC.cacheQuery t v) sigC = (unionCache advC sigC).cacheQuery t v := by
  ext k
  by_cases hkt : k = t
  · subst hkt
    simp [unionCache, hsig]
  · simp [unionCache, QueryCache.cacheQuery_of_ne _ _ hkt]

private theorem unionCache_cacheQuery_sig (advC sigC : sha512RoSpec.QueryCache) (t v : Bytes) :
    unionCache advC (sigC.cacheQuery t v) = (unionCache advC sigC).cacheQuery t v := by
  ext k
  by_cases hkt : k = t
  · subst hkt
    simp [unionCache]
  · simp [unionCache, QueryCache.cacheQuery_of_ne _ _ hkt]

private theorem projNonH1_unionCache {advC sigC : sha512RoSpec.QueryCache}
    (hinv : ∀ k, (sigC k).isSome = true → isH1 k = true) :
    projNonH1 (unionCache advC sigC) = projNonH1 advC := by
  ext k
  by_cases hk : isH1 k = true
  · simp [projNonH1_apply, hk]
  · simp only [projNonH1_apply, hk, unionCache, QueryCache.ofFn_apply]
    cases hs : sigC k with | none => rfl | some _ => exact absurd (hinv k (by simp [hs])) hk

private def roStep₀ : QueryImpl sha512RoSpec (StateT Hop1State ProbComp) :=
  fun t => StateT.mk fun ((advC, sigC), bad) =>
    match sigC t with
    | some v => pure (v, ((advC, sigC), true))
    | none => match advC t with
      | some v => pure (v, ((advC, sigC), bad))
      | none => (fun v => (v, ((advC.cacheQuery t v, sigC), bad))) <$> sampleRandom64

private def roStep₁ : QueryImpl sha512RoSpec (StateT Hop1State ProbComp) :=
  fun t => StateT.mk fun ((advC, sigC), bad) =>
    (fun p : Bytes × sha512RoSpec.QueryCache =>
        (p.1, ((p.2, sigC), bad || (sigC t).isSome))) <$> (sha512RoImpl t).run advC

private def sigH1Step₀ (t₁ : Bytes) : StateT Hop1State ProbComp Bytes :=
  StateT.mk fun ((advC, sigC), bad) =>
    match unionCache advC sigC t₁ with
    | some v => pure (v, ((advC, sigC), true))
    | none => (fun v => (v, ((advC, sigC.cacheQuery t₁ v), bad))) <$> sampleRandom64

private def sigTrk₀ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT Hop1State ProbComp) :=
  fun (.sign m) => StateT.mk fun s =>
    sampleRandom64 >>= fun r => (sigH1Step₀ (h1Input sk m r)).run s >>= fun p1 =>
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide p1.1))
      (roStep₀ (capR ++ capA ++ m)).run p1.2 >>= fun p2 => pure (xeddsaSignFromDigests P sk p1.1 p2.1, p2.2)

private def sigTrk₁ (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT Hop1State ProbComp) :=
  fun (.sign m) => StateT.mk fun ((advC, sigC), bad) =>
    sampleRandom64 >>= fun r => sampleRandom64 >>= fun h1Digest =>
      let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
        | some _ => ((advC, sigC), true)
        | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
      let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
      let capR := P.compress (edBaseMul P (P.scalarFromWide h1Digest))
      (roStep₁ (capR ++ capA ++ m)).run s₁ >>= fun p2 => pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)

private abbrev impl₀_trk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roStep₀ (sigTrk₀ P sk)
private abbrev impl₁_trk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roStep₁ (sigTrk₁ P sk)

private theorem simulateQ_sha512RoImpl_xeddsaSignRo_run (P : Primitives) (sk m r : Bytes) (c :
    sha512RoSpec.QueryCache) :
    (simulateQ sha512RoImpl (xeddsaSignRo P sk m r)).run c =
      ((sha512RoImpl (h1Input sk m r)).run c >>= fun p1 =>
        let capA := P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk)))
        let capR := P.compress (edBaseMul P (P.scalarFromWide p1.1))
        (sha512RoImpl (capR ++ capA ++ m)).run p1.2 >>= fun p2 =>
            pure (xeddsaSignFromDigests P sk p1.1 p2.1, p2.2)) := by
  unfold xeddsaSignRo h1Input xeddsaSignFromDigests
  simp [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]

private theorem roStep₀_proj_union (t : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => unionCache s'.1.1 s'.1.2) <$> (roStep₀ t).run s =
      (sha512RoImpl t).run (unionCache s.1.1 s.1.2) := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩
  change _ = (sha512RoBaseImpl.withCaching t).run (unionCache advC sigC)
  dsimp only [roStep₀, StateT.run_mk]
  cases hs : sigC t with
  | some v =>
    have hu : unionCache advC sigC t = some v := by simp [unionCache, hs]
    rw [QueryImpl.withCaching_run_some _ hu]
    rfl
  | none => cases ha : advC t with
    | some v =>
      have hu : unionCache advC sigC t = some v := by simp [unionCache, hs, ha]
      rw [QueryImpl.withCaching_run_some _ hu]
      rfl
    | none =>
        rw [QueryImpl.withCaching_run_none _ (by simp [unionCache, hs, ha]), Functor.map_map]
        congr 1
        funext v
        exact Prod.ext rfl (unionCache_cacheQuery_adv hs v)

private theorem sigH1Step₀_proj_union (t₁ : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => unionCache s'.1.1 s'.1.2) <$> (sigH1Step₀ t₁).run s =
      (sha512RoImpl t₁).run (unionCache s.1.1 s.1.2) := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩
  change _ = (sha512RoBaseImpl.withCaching t₁).run (unionCache advC sigC)
  dsimp only [sigH1Step₀, StateT.run_mk]
  cases hu : unionCache advC sigC t₁ with
  | some _ =>
      rw [QueryImpl.withCaching_run_some _ hu]
      rfl
  | none =>
      rw [QueryImpl.withCaching_run_none _ hu, Functor.map_map]
      congr 1
      funext v
      exact Prod.ext rfl (unionCache_cacheQuery_sig advC sigC t₁ v)

private theorem impl₀_trk_proj_union {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => unionCache s'.1.1 s'.1.2) <$> (simulateQ (impl₀_trk P ddh sk) oa).run s =
      (simulateQ (impl₀ P ddh sk) oa).run (unionCache s.1.1 s.1.2) := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (fun s' : Hop1State =>
      unionCache s'.1.1 s'.1.2) ?_ oa s
  intro q s'
  rcases q with (((k | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, map_bind, map_pure, Prod.map, id_eq]
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq roStep₀ sha512RoImpl _ roStep₀_proj_union (primRoStep P
      pq) s'
  · exact roStep₀_proj_union bs s'
  · cases sq with | sign m =>
    simp only [mkRomImpl_sig, sigTrk₀, sigRoImpl₀, StateT.run_mk, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind]
    rw [map_bind]
    congr 1
    funext r
    rw [simulateQ_sha512RoImpl_xeddsaSignRo_run, map_bind, ← sigH1Step₀_proj_union (h1Input sk m r) s',
        bind_map_left]
    congr 1
    funext p1
    dsimp only [Prod.map, id_eq]
    rw [map_bind, ← roStep₀_proj_union _ p1.2, bind_map_left]
    congr 1
  · simp [mkRomImpl_ddh, ddhStateImpl]

private theorem impl₀_trk_preserves_sigH1 {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : Hop1State)
    (hs : ∀ k, (s.1.2 k).isSome = true → isH1 k = true) :
    ∀ z ∈ support ((simulateQ (impl₀_trk P ddh sk) oa).run s), ∀ k, (z.2.1.2 k).isSome = true → isH1 k = true := by
  have hro1 : ∀ t (st : Hop1State), (∀ k, (st.1.2 k).isSome = true → isH1 k = true) →
      ∀ z ∈ support ((roStep₀ t).run st), ∀ k, (z.2.1.2 k).isSome = true → isH1 k = true := by
    intro t ⟨⟨advC, sigC⟩, bad⟩ hst z hz
    dsimp only [roStep₀, StateT.run_mk] at hz
    cases h1 : sigC t <;> rw [h1] at hz
    · cases h2 : advC t <;> rw [h2] at hz
      · rw [support_map] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact hst
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hst
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hst
  refine OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad (impl₀_trk P ddh sk)
    (fun st => ∀ k, (st.1.2 k).isSome = true → isH1 k = true) (fun q st hst z hz => ?_) oa hs
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact hst
  · exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad roStep₀ _ hro1 (primRoStep P
      pq) hst z hz
  · exact hro1 bs st hst z hz
  · cases sq with | sign m =>
    simp only [mkRomImpl_sig, sigTrk₀, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
    rcases hz with ⟨r, _, p1, hp1, p2, hp2, rfl⟩
    refine hro1 _ p1.2 (fun k hk => ?_) p2 hp2
    rcases st with ⟨⟨advC, sigC⟩, bad⟩
    dsimp only [sigH1Step₀, StateT.run_mk] at hp1
    cases hu : unionCache advC sigC (h1Input sk m r) <;> rw [hu] at hp1
    · rw [support_map] at hp1
      rcases hp1 with ⟨_, _, rfl⟩
      by_cases hkt : k = h1Input sk m r
      · subst hkt
        exact h1Input_isH1 sk m r
      · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk
        exact hst k hk
    · simp only [support_pure, Set.mem_singleton_iff] at hp1
      subst hp1
      exact hst k hk
  · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hst

private theorem evalDistEq_proj_impl₀_trk {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) :
    (fun z : α × Hop1State =>
        (z.1, projNonH1 z.2.1.1)) <$> (simulateQ (impl₀_trk P ddh sk) oa).run ((∅, ∅), false) =ᵈ
      Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅ := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  have hproj := impl₀_trk_proj_union P ddh sk oa ((∅, ∅), false)
  rw [show unionCache ∅ ∅ = ∅ by ext; rfl] at hproj
  rw [← hproj, Functor.map_map, prEvent_map, prEvent_map]
  exact prEvent_congr_of_support _ _ _ fun z hz => iff_of_eq (congrArg p (Prod.ext rfl
    (projNonH1_unionCache (impl₀_trk_preserves_sigH1 P ddh sk oa ((∅, ∅), false)
        (fun _ h => by simp at h) z hz)).symm))

private theorem roStep₁_proj_adv (t : Bytes) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => s'.1.1) <$> (roStep₁ t).run s = (sha512RoImpl t).run s.1.1 := by
  rcases s with ⟨⟨advC, sigC⟩, bad⟩
  dsimp only [roStep₁, StateT.run_mk]
  rw [Functor.map_map]
  exact id_map _

private theorem evalDistEq_proj_impl₁_trk {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : Hop1State) :
    Prod.map id (fun s' : Hop1State => s'.1.1) <$> (simulateQ (impl₁_trk P ddh sk) oa).run s =ᵈ
      (simulateQ (impl₁ P ddh sk) oa).run s.1.1 := by
  have hstep (q : XeddsaRomOracleSpec.Domain) (st : Hop1State) :
      Prod.map id (fun s' : Hop1State => s'.1.1) <$> (impl₁_trk P ddh sk q).run st =ᵈ (impl₁ P ddh sk q).run st.1.1 :=
          by
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, map_bind, map_pure, Prod.map, id_eq]
      rfl
    · simp only [mkRomImpl_prim,
        OracleComp.map_run_simulateQ_eq_of_query_map_eq roStep₁ sha512RoImpl _ roStep₁_proj_adv (primRoStep P pq)
            st]
      rfl
    · simp only [mkRomImpl_ro]
      rw [roStep₁_proj_adv]
    · cases sq with | sign m =>
      rcases st with ⟨⟨advC, sigC⟩, bad⟩
      simp only [mkRomImpl_sig, sigTrk₁, sigRoImpl₁, StateT.run_mk]
      rw [map_bind]
      have hconst (r : Bytes) :
          Prod.map id (fun s' : Hop1State => s'.1.1) <$> (sampleRandom64 >>= fun h1Digest =>
            let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
              | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
            (roStep₁ (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
              P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m)).run s₁ >>= fun p2
                  =>
              pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)) =
          (sampleRandom64 >>= fun h1Digest =>
            (sha512RoImpl (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
              P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m)).run advC >>= fun p2
                  =>
              pure (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2)) := by
        rw [map_bind]
        congr 1
        funext h1Digest
        dsimp only
        set s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
          | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
        have hs1 : s₁.1.1 = advC := by dsimp only [s₁]; cases unionCache advC sigC (h1Input sk m r) <;> rfl
        conv_rhs => rw [← hs1, ← roStep₁_proj_adv _ s₁]
        rw [bind_map_left, map_bind]
        congr 1
      simp_rw [hconst]
      let : MeasurableSpace (XeddsaRomOracleSpec.Range (.inr (.inl (.sign m))) × sha512RoSpec.QueryCache) := ⊤
      exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const sampleRandom64 _)
    · rfl
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
    refine (EvalDistEq.bind EvalDistEq.rfl fun us : XeddsaRomOracleSpec.Range q × Hop1State =>
        ih us.1 us.2).trans ?_
    rw [show ((impl₁_trk P ddh sk q).run s >>= fun us => (simulateQ (impl₁ P ddh sk) (cont us.1)).run us.2.1.1) =
      ((Prod.map id (fun s' : Hop1State => s'.1.1) <$> (impl₁_trk P ddh sk q).run s) >>= fun uc =>
        (simulateQ (impl₁ P ddh sk) (cont uc.1)).run uc.2) by rw [bind_map_left]; rfl]
    exact EvalDistEq.bind (hstep q s) fun _ => EvalDistEq.rfl

private theorem roStep₀_mono : ∀ t (s : Hop1State), s.2 = true → ∀ z ∈ support ((roStep₀ t).run s), z.2.2 = true :=
    by
  intro t ⟨⟨advC, sigC⟩, bad⟩ hb z hz
  dsimp only at hb
  subst hb
  dsimp only [roStep₀, StateT.run_mk] at hz
  cases h1 : sigC t <;> rw [h1] at hz
  · cases h2 : advC t <;> rw [h2] at hz
    · rw [support_map] at hz
      rcases hz with ⟨_, _, rfl⟩
      rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

private theorem roStep₁_mono : ∀ t (s : Hop1State), s.2 = true → ∀ z ∈ support ((roStep₁ t).run s), z.2.2 = true :=
    by
  intro t ⟨⟨advC, sigC⟩, bad⟩ hb z hz
  dsimp only at hb
  subst hb
  dsimp only [roStep₁, StateT.run_mk] at hz
  rw [support_map] at hz
  rcases hz with ⟨_, _, rfl⟩
  rfl

private theorem roStep_agree : ∀ t (s : Hop1State), ¬ s.2 = true → ∀ q : Bytes × Hop1State → Prop,
    Pr{let z ← (roStep₀ t).run s}[q z ∧ ¬ z.2.2 = true] = Pr{let z ← (roStep₁ t).run s}[q z ∧ ¬ z.2.2 = true] := by
  intro t ⟨⟨advC, sigC⟩, bad⟩ hb q
  have hb0 := Bool.eq_false_iff.mpr hb
  subst hb0
  dsimp only [roStep₀, roStep₁, StateT.run_mk]
  cases hs : sigC t with
  | some _ =>
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h =>
        by simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h.2 rfl),
      prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h =>
          by rw [support_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact h.2 rfl)]
  | none =>
    simp only [Option.isSome_none, Bool.or_false]
    cases ha : advC t with
    | some _ =>
        rw [sha512RoImpl_run_some ha]
        rfl
    | none =>
        rw [sha512RoImpl_run_none ha, Functor.map_map]
        rfl

private theorem impl₀_trk_mono (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), s.2 = true → ∀ z ∈ support ((impl₀_trk P ddh sk q).run s), z.2.2 = true := by
  intro q s hb z hz
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact hb
  · exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad roStep₀ _ roStep₀_mono
      (primRoStep P pq) hb z hz
  · exact roStep₀_mono bs s hb z hz
  · cases sq with | sign m =>
    simp only [mkRomImpl_sig, sigTrk₀, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
    rcases hz with ⟨r, _, p1, hp1, p2, hp2, rfl⟩
    refine roStep₀_mono _ p1.2 ?_ p2 hp2
    rcases s with ⟨⟨advC, sigC⟩, bad⟩
    dsimp only at hb
    subst hb
    dsimp only [sigH1Step₀, StateT.run_mk] at hp1
    cases hu : unionCache advC sigC (h1Input sk m r) <;> rw [hu] at hp1
    · rw [support_map] at hp1
      rcases hp1 with ⟨_, _, rfl⟩
      rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hp1
      subst hp1
      rfl
  · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hb

private theorem impl₁_trk_mono (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), s.2 = true → ∀ z ∈ support ((impl₁_trk P ddh sk q).run s), z.2.2 = true := by
  intro q s hb z hz
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact hb
  · exact OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad roStep₁ _ roStep₁_mono
      (primRoStep P pq) hb z hz
  · exact roStep₁_mono bs s hb z hz
  · cases sq with | sign m =>
    rcases s with ⟨⟨advC, sigC⟩, bad⟩
    dsimp only at hb
    subst hb
    simp only [mkRomImpl_sig, sigTrk₁, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
    rcases hz with ⟨r, _, _, _, p2, hp2, rfl⟩
    exact roStep₁_mono _ _ (by cases unionCache advC sigC (h1Input sk m r) <;> rfl) p2 hp2
  · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hb

private theorem impl_trk_agree (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    ∀ q (s : Hop1State), ¬ s.2 = true → ∀ ev : XeddsaRomOracleSpec.Range q × Hop1State → Prop,
      Pr{let z ← (impl₀_trk P ddh sk q).run s}[ev z ∧ ¬ z.2.2 = true] =
        Pr{let z ← (impl₁_trk P ddh sk q).run s}[ev z ∧ ¬ z.2.2 = true] := by
  intro q s hbad ev
  rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
  · rfl
  · exact OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq roStep₀ roStep₁ (fun st =>
      st.2 = true) roStep_agree roStep₀_mono roStep₁_mono (primRoStep P pq) s ev
  · exact roStep_agree bs s hbad ev
  · cases sq with | sign m =>
    rcases s with ⟨⟨advC, sigC⟩, bad⟩
    have hb0 := Bool.eq_false_iff.mpr hbad
    subst hb0
    simp only [mkRomImpl_sig, sigTrk₀, sigTrk₁, StateT.run_mk]
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun r _ => ?_
    dsimp only [sigH1Step₀, StateT.run_mk]
    cases hu : unionCache advC sigC (h1Input sk m r) with
    | some _ =>
      dsimp only
      rw [pure_bind,
        prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h =>
            by simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨p2, hp2, rfl⟩; exact h.2 (roStep₀_mono _ _ rfl p2 hp2)),
        prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h =>
            by simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨_, _, p2, hp2, rfl⟩; exact h.2 (roStep₁_mono _ _ rfl p2 hp2))]
    | none =>
      dsimp only
      rw [bind_map_left, map_bind, map_bind]
      refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun h1Digest _ => by
        simpa only [prEvent_norm] using roStep_agree _ ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest),
            false) Bool.false_ne_true (fun p2 => ev (xeddsaSignFromDigests P sk h1Digest p2.1, p2.2))
  · rfl

private abbrev LogState : Type := sha512RoSpec.QueryCache × Finset Bytes × List Bytes

private def roLog : QueryImpl sha512RoSpec (StateT LogState ProbComp) :=
  fun t => StateT.mk fun (advC, dom, msgs) => (fun p : Bytes × sha512RoSpec.QueryCache =>
      (p.1, (p.2, Insert.insert t dom, msgs))) <$> (sha512RoImpl t).run advC

private def sigLog (P : Primitives) (sk : Bytes) : QueryImpl sigOracleSpec (StateT LogState ProbComp) :=
  fun (.sign m) => StateT.mk fun (advC, dom, msgs) =>
    sampleRandom64 >>= fun h1Digest =>
      let t₂ := P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
        P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m
      (sha512RoImpl t₂).run advC >>= fun p2 =>
          pure (xeddsaSignFromDigests P sk h1Digest p2.1, (p2.2, Insert.insert t₂ dom, msgs ++ [m]))

private abbrev impl₁_log (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :=
  mkRomImpl P ddh roLog (sigLog P sk)

private theorem sha512RoImpl_dom_step {t : Bytes} {advC : sha512RoSpec.QueryCache} {dom : Finset Bytes}
    (hdom : ∀ k, (advC k).isSome = true →
        k ∈ dom) {p : Bytes × sha512RoSpec.QueryCache} (hp : p ∈ support ((sha512RoImpl t).run advC)) :
    ∀ k, (p.2 k).isSome = true → k ∈ Insert.insert t dom := by
  intro k hk
  cases hc : advC t with
  | some _ =>
      rw [sha512RoImpl_run_some hc, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact Finset.mem_insert_of_mem (hdom k hk)
  | none =>
    rw [sha512RoImpl_run_none hc, support_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    by_cases hkt : k = t
    · subst hkt
      exact Finset.mem_insert_self _ _
    · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk
      exact Finset.mem_insert_of_mem (hdom k hk)

private theorem roLog_msgs {β : Type} (sub : OracleComp sha512RoSpec β) (advC : sha512RoSpec.QueryCache) (dom :
    Finset Bytes) (msgs₀ : List Bytes) :
    (simulateQ roLog sub).run (advC, dom, msgs₀) =
      (fun p : β × LogState =>
          (p.1, (p.2.1, p.2.2.1, msgs₀ ++ p.2.2.2))) <$> (simulateQ roLog sub).run (advC, dom, []) := by
  induction sub using OracleComp.inductionOn generalizing advC dom with
  | pure _ => simp [simulateQ_pure]
  | query_bind t cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind, roLog, StateT.run_mk, bind_map_left]
    congr 1
    funext p
    exact ih p.1 p.2 (Insert.insert t dom)

private theorem run_impl₁_log_msgs {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (advC : sha512RoSpec.QueryCache) (dom : Finset Bytes) (msgs₀ : List
        Bytes) :
    (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, msgs₀) =
      (fun p : α × LogState =>
          (p.1, (p.2.1, p.2.2.1, msgs₀ ++ p.2.2.2))) <$> (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, []) :=
              by
  induction oa using OracleComp.inductionOn generalizing advC dom msgs₀ with
  | pure _ => simp [simulateQ_pure]
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
      congr 1
      funext u
      exact ih u advC dom msgs₀
    · simp only [mkRomImpl_prim]
      rw [roLog_msgs (primRoStep P pq) advC dom msgs₀, bind_map_left]
      congr 1
      funext ⟨u, advC', dom', msgs'⟩
      dsimp only
      rw [ih u advC' dom' (msgs₀ ++ msgs'), ih u advC' dom' msgs', Functor.map_map]
      congr 1
      funext z
      simp [List.append_assoc]
    · simp only [mkRomImpl_ro, roLog, StateT.run_mk, bind_map_left]
      congr 1
      funext p
      exact ih p.1 p.2 (Insert.insert bs dom) msgs₀
    · cases sq with | sign m =>
      simp only [mkRomImpl_sig, sigLog, StateT.run_mk, bind_assoc, pure_bind, List.nil_append]
      congr 1
      funext h1Digest
      congr 1
      funext p
      rw [ih _ p.2 _ (msgs₀ ++ [m]), ih _ p.2 _ [m], Functor.map_map]
      congr 1
      funext z
      simp [List.append_assoc]
    · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, pure_bind]
      exact ih (ddh X Y Z) advC dom msgs₀

private theorem impl₁_log_dom_subset {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) (s : LogState) (hs : ∀ k, (s.1 k).isSome = true → k ∈ s.2.1) :
    ∀ z ∈ support ((simulateQ (impl₁_log P ddh sk) oa).run s), s.2.1 ⊆ z.2.2.1 ∧
        (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) := by
  have hro1 : ∀ t (st : LogState), (∀ k, (st.1 k).isSome = true → k ∈ st.2.1) →
      ∀ z ∈ support ((roLog t).run st), st.2.1 ⊆ z.2.2.1 ∧ (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) := by
    intro t ⟨advC, dom, msgs⟩ hst z hz
    dsimp only [roLog, StateT.run_mk] at hz
    rw [support_map] at hz
    rcases hz with ⟨p, hp, rfl⟩
    exact ⟨Finset.subset_insert t dom, sha512RoImpl_dom_step hst hp⟩
  have hro : ∀ {β : Type} (sub : OracleComp sha512RoSpec β) (st : LogState), (∀ k, (st.1 k).isSome = true →
      k ∈ st.2.1) →
      ∀ z ∈ support ((simulateQ roLog sub).run st), st.2.1 ⊆ z.2.2.1 ∧ (∀ k, (z.2.1 k).isSome = true → k ∈ z.2.2.1) :=
          by
    intro β sub
    induction sub using OracleComp.inductionOn with
    | pure _ =>
        intro st hst z hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨Finset.Subset.refl _, hst⟩
    | query_bind t cont ih =>
      intro st hst z hz
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨us, hus, hz⟩
      obtain ⟨h1, h2⟩ := hro1 t st hst us hus
      obtain ⟨h3, h4⟩ := ih us.1 us.2 h2 z hz
      exact ⟨h1.trans h3, h4⟩
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ =>
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨Finset.Subset.refl _, hs⟩
  | query_bind q cont ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨us, hus, hz⟩
    have hstep : s.2.1 ⊆ us.2.2.1 ∧ (∀ k, (us.2.1 k).isSome = true → k ∈ us.2.2.1) := by
      rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
      · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hus
        rcases hus with ⟨_, _, rfl⟩
        exact ⟨Finset.Subset.refl _, hs⟩
      · exact hro (primRoStep P pq) s hs us hus
      · exact hro1 bs s hs us hus
      · cases sq with | sign m =>
        rcases s with ⟨advC, dom, msgs⟩
        simp only [mkRomImpl_sig, sigLog, StateT.run_mk, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hus
        rcases hus with ⟨_, _, p, hp, rfl⟩
        exact ⟨Finset.subset_insert _ dom, sha512RoImpl_dom_step hs hp⟩
      · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
        subst hus
        exact ⟨Finset.Subset.refl _, hs⟩
    obtain ⟨h3, h4⟩ := ih us.1 us.2 hstep.2 z hz
    exact ⟨hstep.1.trans h3, h4⟩

private theorem impl₁_log_card_bounds {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) (s : LogState) :
    ∀ z ∈ support ((simulateQ (impl₁_log P ddh sk) oa).run s),
      z.2.2.1.card ≤ s.2.1.card + 2 * qH + qS ∧ z.2.2.2.length ≤ s.2.2.length + qS := by
  have hro1 (t : Bytes) (st : LogState) (z : Bytes × LogState) (hz : z ∈ support ((roLog t).run st)) :
      z.2.2.1.card ≤ st.2.1.card + 1 ∧ z.2.2.2.length = st.2.2.length := by
    rcases st with ⟨_, dom, _⟩
    dsimp only [roLog, StateT.run_mk] at hz
    rw [support_map] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact ⟨Finset.card_insert_le t dom, rfl⟩
  induction oa using OracleComp.inductionOn generalizing qS qH s with
  | pure _ =>
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      dsimp
      omega
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hqS hqH
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨us, hus, hz⟩
    have htail := ih us.1 (hqS.2 us.1) (hqH.2 us.1) us.2 z hz
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hus
      rcases hus with ⟨_, _, rfl⟩
      simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
          isRomPrimSigSignQuery] using htail
    · cases pq with
      | sigSign sk' m' r' =>
        have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomPrimSigSignQuery])
        simp only [isRomSigChalQuery, isRomGrowthQuery, isRomPrimSigSignQuery, Bool.or_true, ↓reduceIte,
            Bool.false_eq_true] at htail
        change us ∈ support ((simulateQ roLog (xeddsaSignRo P sk' m' r')).run s) at hus
        unfold xeddsaSignRo at hus
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            StateT.run_bind,
          simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hus
        rcases hus with ⟨p1, hp1, p2, hp2, rfl⟩
        have := hro1 _ s p1 hp1
        have := hro1 _ p1.2 p2 hp2
        dsimp at htail ⊢
        omega
      | sigVerify pk' m' sg' =>
        have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomPrimVerifyQuery])
        simp only [isRomSigChalQuery, isRomGrowthQuery, isRomPrimVerifyQuery, Bool.true_or, Bool.or_true,
            ↓reduceIte, Bool.false_eq_true] at htail
        change us ∈ support ((simulateQ roLog (xeddsaVerifyRo P pk' m' sg')).run s) at hus
        unfold xeddsaVerifyRo at hus
        split at hus
        · dsimp only at hus; cases hmont : P.montToEd pk' ((sg'.getD 63 0 &&& 128) >>> 7) <;> rw [hmont] at hus
          · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
            subst hus
            dsimp at htail ⊢
            omega
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
              StateT.run_bind,
              simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hus
            rcases hus with ⟨p1, hp1, rfl⟩
            have := hro1 _ s p1 hp1
            dsimp at htail ⊢
            omega
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
          subst hus
          dsimp at htail ⊢
          omega
      | _ =>
        simp only [mkRomImpl_prim, primRoStep, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hus
        subst hus
        simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
            isRomPrimSigSignQuery] using htail
    · have hposH := hqH.1.resolve_left (by simp [isRomGrowthQuery, isRomDirectRoQuery])
      simp only [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, Bool.true_or, ↓reduceIte,
          Bool.false_eq_true] at htail
      have := hro1 bs s us hus
      omega
    · cases sq with | sign m =>
      have hposS := hqS.1.resolve_left (by simp [isRomSigChalQuery])
      simp only [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
          isRomPrimSigSignQuery, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at htail
      rcases s with ⟨advC, dom, msgs⟩
      simp only [mkRomImpl_sig, sigLog, StateT.run_mk, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hus
      rcases hus with ⟨h1Digest, _, _, _, rfl⟩
      have := Finset.card_insert_le (P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++ P.compress (edBaseMul
          P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m) dom
      simp only [List.length_append, List.length_singleton] at htail ⊢
      omega
    · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
      subst hus
      simpa [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
          isRomPrimSigSignQuery] using htail

private def evalNoncesDom (sk : Bytes) (dom : Finset Bytes) : List Bytes → List Bytes → ProbComp Bool
  | _, [] => pure false
  | seen, m :: ms => do
      let r ← sampleRandom64
      let t₁ := h1Input sk m r
      let restBad ← evalNoncesDom sk dom (t₁ :: seen) ms
      return (decide (t₁ ∈ dom) || decide (t₁ ∈ seen) || restBad)

private theorem prEvent_sampleRandom64_mem_finset_le (sk m : Bytes) (F : Finset Bytes) :
    Pr{let r ← sampleRandom64}[h1Input sk m r ∈ F] ≤ (F.card : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert y F' hy ih =>
    have hle : Pr{let r ← sampleRandom64}[h1Input sk m r ∈ Insert.insert y F'] ≤
        Pr{let r ← sampleRandom64}[h1Input sk m r = y] + Pr{let r ← sampleRandom64}[h1Input sk m r ∈ F'] :=
      (prEvent_congr_of_support _ _ _ fun _ _ => by simp [Finset.mem_insert]).trans_le (prEvent_or_le _ _ _)
    calc _ ≤ _ := hle
      _ ≤ ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ + (F'.card : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ :=
          add_le_add (prEvent_sampleRandom64_inj_eq_le (h1Input_inj_on_64 sk m) y) ih
      _ = _ := by
            rw [Finset.card_insert_of_notMem hy]
            push_cast
            ring

private theorem prEvent_evalNoncesDom_le (sk : Bytes) (dom : Finset Bytes) :
    ∀ (seen ms : List Bytes),
      Pr{let e ← evalNoncesDom sk dom seen ms}[e = true] ≤
        (ms.length : ℝ≥0∞) *
            (((dom.card + seen.length + ms.length : ℕ) : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by
  classical
  intro seen ms
  induction ms generalizing seen with
  | nil => simp [evalNoncesDom]
  | cons m ms ih =>
    unfold evalNoncesDom
    set forb := dom ∪ seen.toFinset
    have hforb_card : forb.card ≤ dom.card + seen.length :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le seen) _)
    let : MeasurableSpace Bytes := ⊤
    have : IsProbabilityMeasure 𝒟[sampleRandom64] := ⟨evalDist_apply_univ_eq_one _⟩
    rw [prEvent_bind_eq_lintegral_of_discrete]
    calc _ ≤ ∫⁻ r, ((if h1Input sk m r ∈ forb then (1 : ℝ≥0∞) else 0) +
            (ms.length : ℝ≥0∞) *
                (((dom.card + (seen.length + 1) + ms.length : ℕ) : ℝ≥0∞) *
                    ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)) ∂𝒟[sampleRandom64] :=
          lintegral_mono fun r => by
            simp only [prEvent_norm]
            split_ifs with hmem
            · exact (prEvent_le_one _).trans le_self_add
            · rw [zero_add]
              have h1 : decide (h1Input sk m r ∈ dom) = false :=
                  decide_eq_false (fun h => hmem (Finset.mem_union_left _ h))
              have h2 : decide (h1Input sk m r ∈ seen) = false :=
                  decide_eq_false (fun h => hmem (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))
              simpa only [h1, h2, Bool.or_self, Bool.false_or, List.length_cons] using ih (h1Input sk m r :: seen)
      _ = Pr{let r ← sampleRandom64}[h1Input sk m r ∈ forb] +
            (ms.length : ℝ≥0∞) *
                (((dom.card + (seen.length + 1) + ms.length : ℕ) : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) :=
                    by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
          congr 1; exact lintegral_congr fun r => by by_cases hr : h1Input sk m r ∈ forb <;> simp [hr]
      _ ≤ (forb.card : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ + _ :=
          add_le_add (prEvent_sampleRandom64_mem_finset_le sk m forb) le_rfl
      _ ≤ ((dom.card + seen.length + (ms.length + 1) : ℕ) : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ +
            (ms.length : ℝ≥0∞) *
                (((dom.card + seen.length + (ms.length + 1) : ℕ) : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) :=
                    by
          rw [show dom.card + (seen.length + 1) + ms.length = dom.card + seen.length +
              (ms.length + 1) by omega]; gcongr; omega
      _ = _ := by
            simp only [List.length_cons]
            push_cast
            ring

private theorem roLog_dom {β : Type} (sub : OracleComp sha512RoSpec β) (advC : sha512RoSpec.QueryCache) (dom₀ :
    Finset Bytes) :
    (simulateQ roLog sub).run (advC, dom₀, []) =
      (fun p : β × LogState => (p.1, (p.2.1, dom₀ ∪ p.2.2.1, p.2.2.2))) <$> (simulateQ roLog sub).run (advC, ∅, []) :=
          by
  induction sub using OracleComp.inductionOn generalizing advC dom₀ with
  | pure _ => simp [simulateQ_pure]
  | query_bind t cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind, roLog, StateT.run_mk, bind_map_left]
    congr 1
    funext p
    rw [ih p.1 p.2 (Insert.insert t dom₀), ih p.1 p.2 (Insert.insert t ∅), Functor.map_map]
    congr 1
    funext z
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

private theorem roStep₁_eq_map_roLog {β : Type} (sub : OracleComp sha512RoSpec β) (advC sigC :
    sha512RoSpec.QueryCache) (bad : Bool) :
    (simulateQ roStep₁ sub).run ((advC, sigC), bad) =
      (fun p : β × LogState => (p.1, ((p.2.1, sigC), bad || decide (∃ k ∈ p.2.2.1, (sigC k).isSome = true)))) <$>
        (simulateQ roLog sub).run (advC, ∅, []) := by
  induction sub using OracleComp.inductionOn generalizing advC bad with
  | pure _ => simp [simulateQ_pure]
  | query_bind t cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind, roStep₁, roLog, StateT.run_mk, bind_map_left]
    congr 1
    funext p
    rw [ih p.1 p.2 (bad || (sigC t).isSome), roLog_dom (cont p.1) p.2 (Insert.insert t ∅), Functor.map_map]
    congr 1
    funext z
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    cases hb : bad <;> cases hst : (sigC t).isSome <;> by_cases hex : ∃ k ∈ z.2.2.1, (sigC k).isSome =
        true <;> simp_all [Finset.mem_insert]

private theorem prEvent_bad_le_evalNonces {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) :
    ∀ (advC sigC : sha512RoSpec.QueryCache) (bad : Bool) (dom : Finset Bytes) (seen : List Bytes),
      (∀ k, (advC k).isSome = true → k ∈ dom) → (∀ k, (sigC k).isSome = true → k ∈ seen) →
      Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((advC, sigC), bad)}[z.2.2 = true] ≤
        Pr{let p ← (simulateQ (impl₁_log P ddh sk) oa).run (advC, dom, []);
           let e ← evalNoncesDom sk p.2.2.1 seen p.2.2.2}[bad = true ∨ (∃ k ∈ seen, k ∈ p.2.2.1) ∨ e = true] := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ bad _ _ _ _; simp only [simulateQ_pure, StateT.run_pure, evalNoncesDom,
      prEvent_norm]; cases bad <;> simp
  | query_bind q cont ih =>
    intro advC sigC bad dom seen hdom hseen
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind]
    rcases q with (((n | pq) | bs) | (sq | ⟨X, Y, Z⟩))
    · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, prEvent_norm, bind_assoc]
      exact OracleComp.prEvent_bind_mono_of_support _ _ _ fun u _ => by simpa only [prEvent_norm, bind_assoc,
                                                                        pure_bind] using ih u advC sigC bad dom
                                                                            seen hdom hseen
    · simp only [mkRomImpl_prim, prEvent_norm, bind_assoc]
      rw [roStep₁_eq_map_roLog, roLog_dom (dom₀ := dom), bind_map_left, bind_map_left]
      refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun w hw => ?_
      have hw_dom := impl₁_log_dom_subset P ddh sk (liftM (XeddsaRomOracleSpec.query (.inl (.inl (.inr pq)))))
          (advC, dom, []) hdom
        (w.1, (w.2.1, dom ∪ w.2.2.1, w.2.2.2)) (by
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, mkRomImpl_prim]
          rw [roLog_dom (dom₀ := dom), support_map]
          exact ⟨w, hw, rfl⟩)
      have hmsgs0 : w.2.2.2 = [] := List.eq_nil_of_length_eq_zero (by
        have hb := impl₁_log_card_bounds P ddh sk (liftM (XeddsaRomOracleSpec.query (.inl (.inl (.inr pq))))) (qS
            := 0) (qH := 1)
          (by rw [isQueryBoundP_query_iff]; simp [isRomSigChalQuery]) (by rw [isQueryBoundP_query_iff]; intro _; omega) (advC, ∅, []) w
          (by simpa [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] using hw)
        simpa using hb.2)
      rw [hmsgs0]
      refine (ih w.1 w.2.1 sigC (bad || decide (∃ k ∈ w.2.2.1, (sigC k).isSome = true)) (dom ∪ w.2.2.1) seen
          hw_dom.2 hseen).trans ?_
      refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_
      have hp_sub := (impl₁_log_dom_subset P ddh sk (cont w.1) (w.2.1, dom ∪ w.2.2.1, []) hw_dom.2 p hp).1
      rcases he with hbad' | hhit | he_true
      · rcases Bool.or_eq_true_iff.mp hbad' with hb | hany
        · exact Or.inl hb
        · obtain ⟨k, hkm, hks⟩ := of_decide_eq_true hany
          exact Or.inr (Or.inl ⟨k, hseen k hks, hp_sub (Finset.mem_union_right _ hkm)⟩)
      · exact Or.inr (Or.inl hhit)
      · exact Or.inr (Or.inr he_true)
    · simp only [mkRomImpl_ro, roStep₁, roLog, StateT.run_mk, prEvent_norm, bind_assoc, bind_map_left]
      refine OracleComp.prEvent_bind_mono_of_support ((sha512RoImpl bs).run advC) _ _ fun w hw => ?_
      have hw_dom := sha512RoImpl_dom_step hdom hw
      refine (ih w.1 w.2 sigC (bad || (sigC bs).isSome) (Insert.insert bs dom) seen hw_dom hseen).trans ?_
      refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_
      have hp_sub := (impl₁_log_dom_subset P ddh sk (cont w.1) (w.2, Insert.insert bs dom, []) hw_dom p hp).1
      rcases he with hbad' | hhit | he_true
      · rcases Bool.or_eq_true_iff.mp hbad' with hb | hsig
        · exact Or.inl hb
        · exact Or.inr (Or.inl ⟨bs, hseen bs hsig, hp_sub (Finset.mem_insert_self bs dom)⟩)
      · exact Or.inr (Or.inl hhit)
      · exact Or.inr (Or.inr he_true)
    · cases sq with | sign m =>
      simp only [mkRomImpl_sig, sigTrk₁, sigLog, StateT.run_mk, prEvent_norm, List.nil_append]
      rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 sampleRandom64]
      refine OracleComp.prEvent_bind_mono_of_support sampleRandom64 _ _ fun h1Digest _ => ?_
      set t₂ := P.compress (edBaseMul P (P.scalarFromWide h1Digest)) ++
        P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) ++ m
      have hro1_unfold (r : Bytes) :
          (let s₁ : Hop1State := match unionCache advC sigC (h1Input sk m r) with
             | some _ => ((advC, sigC), true) | none => ((advC, sigC.cacheQuery (h1Input sk m r) h1Digest), bad)
           (roStep₁ t₂).run s₁ >>= fun p2 =>
             (fun z : α × Hop1State =>
                 z.2.2 = true) <$> (simulateQ (impl₁_trk P ddh sk) (cont
                     (xeddsaSignFromDigests P sk h1Digest p2.1))).run p2.2) =
          ((sha512RoImpl t₂).run advC >>= fun p2 =>
            let sigC₁ := match unionCache advC sigC (h1Input sk m r) with | some _ => sigC | none =>
                                                                                             sigC.cacheQuery (h1Input sk m r) h1Digest
            let bad₁ := match unionCache advC sigC (h1Input sk m r) with | some _ => true | none => bad
            (fun z : α × Hop1State =>
                z.2.2 = true) <$> (simulateQ (impl₁_trk P ddh sk) (cont
                    (xeddsaSignFromDigests P sk h1Digest p2.1))).run ((p2.2, sigC₁), bad₁ || (sigC₁ t₂).isSome)) :=
                        by
        dsimp only
        cases unionCache advC sigC (h1Input sk m r) <;>
          (dsimp only [roStep₁, StateT.run_mk]; rw [bind_map_left])
      simp_rw [hro1_unfold]
      rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 ((sha512RoImpl t₂).run advC)]
      refine OracleComp.prEvent_bind_mono_of_support ((sha512RoImpl t₂).run advC) _ _ fun p2 hp2 => ?_
      set u := xeddsaSignFromDigests P sk h1Digest p2.1
      set dom' := Insert.insert t₂ dom
      have hp2_dom := sha512RoImpl_dom_step hdom hp2
      rw [run_impl₁_log_msgs P ddh sk (cont u) p2.2 dom' [m], bind_map_left]
      calc _ ≤ prEvent (sampleRandom64 >>= fun r =>
              (simulateQ (impl₁_log P ddh sk) (cont u)).run (p2.2, dom', []) >>= fun p =>
                (fun e : Bool => bad = true ∨ (∃ k ∈ seen, k ∈ p.2.2.1) ∨
                  (decide (h1Input sk m r ∈ p.2.2.1) || decide (h1Input sk m r ∈ seen) || e) = true) <$>
                  evalNoncesDom sk p.2.2.1 (h1Input sk m r :: seen) p.2.2.2) := by
            refine OracleComp.prEvent_bind_mono_of_support sampleRandom64 _ _ fun r _ => ?_
            set t₁ := h1Input sk m r
            cases hu : unionCache advC sigC t₁ with
            | some _ =>
              dsimp only
              simp only [Bool.true_or]
              have hih := ih u p2.2 sigC true dom' (t₁ :: seen) hp2_dom (fun k hk =>
                  List.mem_cons_of_mem _ (hseen k hk))
              simp only [prEvent_norm] at hih
              refine hih.trans ?_
              refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ _ => ?_
              have hp_sub := (impl₁_log_dom_subset P ddh sk (cont u) (p2.2, dom', []) hp2_dom p hp).1
              simp only [unionCache, QueryCache.ofFn_apply] at hu
              cases hs : sigC t₁ with
              | some _ => exact Or.inr (Or.inr (by simp [hseen t₁ (by simp [hs])]))
              | none =>
                  rw [hs] at hu
                  exact Or.inr (Or.inr (by simp [hp_sub (Finset.mem_insert_of_mem (hdom t₁ (by simp [hu])))]))
            | none =>
              dsimp only
              set sigC₁ := sigC.cacheQuery t₁ h1Digest
              have hseen₁ : ∀ k, (sigC₁ k).isSome = true → k ∈ t₁ :: seen := fun k hk => by
                by_cases hkt : k = t₁
                · subst hkt
                  exact List.mem_cons_self
                · rw [QueryCache.cacheQuery_of_ne _ _ hkt] at hk
                  exact List.mem_cons_of_mem _ (hseen k hk)
              refine (ih u p2.2 sigC₁ (bad || (sigC₁ t₂).isSome) dom' (t₁ :: seen) hp2_dom hseen₁).trans ?_
              refine OracleComp.prEvent_bind_mono_of_support _ _ _ fun p hp => prEvent_mono _ _ _ fun _ he => ?_
              have hp_sub := (impl₁_log_dom_subset P ddh sk (cont u) (p2.2, dom', []) hp2_dom p hp).1
              rcases he with hbad2 | ⟨k, hkc, hkd⟩ | he_true
              · rcases Bool.or_eq_true_iff.mp hbad2 with hb | hs2
                · exact Or.inl hb
                · rcases List.mem_cons.mp (hseen₁ t₂ hs2) with heq | hms
                  · exact Or.inr (Or.inr (by simp [heq ▸ hp_sub (Finset.mem_insert_self t₂ dom)]))
                  · exact Or.inr (Or.inl ⟨t₂, hms, hp_sub (Finset.mem_insert_self t₂ dom)⟩)
              · rcases List.mem_cons.mp hkc with rfl | hks
                · exact Or.inr (Or.inr (by simp [hkd]))
                · exact Or.inr (Or.inl ⟨k, hks, hkd⟩)
              · exact Or.inr (Or.inr (by simp [he_true]))
        _ = _ := by
            rw [OracleComp.prEvent_bind_bind_swap_of_uniform sampleRandom64 _]
            exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun _ _ => by simp only [List.singleton_append,
                                                                               evalNoncesDom, prEvent_norm]
    · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, pure_bind]
      exact ih (ddh X Y Z) advC sigC bad dom seen hdom hseen

private theorem measureETVDist_hop1_le {α : Type} (P : Primitives) (ddh : Bytes → Bytes → Bytes →
    Bool) (sk : Bytes)
    (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist (Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅)
      (Prod.map id projNonH1 <$> (simulateQ (impl₁ P ddh sk) oa).run ∅) ≤
      ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (α × Hop1State) := ⊤
  let fProj : α × Hop1State → α × sha512RoSpec.QueryCache := fun z => (z.1, projNonH1 z.2.1.1)
  have hL := (evalDistEq_proj_impl₀_trk P ddh sk oa).symm.evalDist_eq
  have hR := by
    have h1 := (evalDistEq_proj_impl₁_trk P ddh sk oa ((∅, ∅), false)).symm.map (Prod.map id projNonH1)
    rw [Functor.map_map] at h1
    have hcomp : (fun a => Prod.map id projNonH1 (Prod.map id (fun s' : Hop1State => s'.1.1) a)) = fProj :=
        funext fun ⟨_, _⟩ => rfl
    rw [hcomp] at h1
    exact h1.evalDist_eq
  have htv_trk : measureETVDist ((simulateQ (impl₀_trk P ddh sk) oa).run ((∅, ∅), false))
      ((simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)) ≤
      Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)}[z.2.2 = true] := by
    rw [← OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq (impl₀_trk P ddh sk) (impl₁_trk P ddh sk)
      (fun s : Hop1State =>
          s.2 = true) (impl_trk_agree P ddh sk) (impl₀_trk_mono P ddh sk) (impl₁_trk_mono P ddh sk) oa ((∅, ∅),
              false)]
    exact OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_prEvent_bad (impl₀_trk P ddh sk)
        (impl₁_trk P ddh sk)
      (fun s : Hop1State =>
          s.2 = true) (impl_trk_agree P ddh sk) (impl₀_trk_mono P ddh sk) (impl₁_trk_mono P ddh sk) oa ((∅, ∅),
              false)
  have hbad : Pr{let z ← (simulateQ (impl₁_trk P ddh sk) oa).run ((∅, ∅), false)}[z.2.2 = true] ≤
      ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
    refine (prEvent_bad_le_evalNonces P ddh sk oa ∅ ∅ false ∅ [] (fun _ h =>
        by simp at h) (fun _ h => by simp at h)).trans ?_
    simpa only [prEvent_norm,
        id_eq] using prEvent_bind_le_of_forall_le_of_support ((simulateQ (impl₁_log P ddh sk) oa).run (∅, ∅, []))
      (fun p => (fun e : Bool => false = true ∨ (∃ k ∈ ([] : List Bytes), k ∈ p.2.2.1) ∨ e =
          true) <$> evalNoncesDom sk p.2.2.1 [] p.2.2.2) id
      (fun p hp => by
        obtain ⟨hd, hl⟩ := impl₁_log_card_bounds P ddh sk oa hqS hqH (∅, ∅, []) p hp
        simp only [Finset.card_empty, Nat.zero_add, List.length_nil] at hd hl
        rw [show Pr{let y ← (fun e : Bool => false = true ∨ (∃ k ∈ ([] : List Bytes), k ∈ p.2.2.1) ∨ e = true) <$>
            evalNoncesDom sk p.2.2.1 [] p.2.2.2}[id y] =
            Pr{let e ← evalNoncesDom sk p.2.2.1 [] p.2.2.2}[e =
                true] by simp only [prEvent_norm, id_eq]; exact prEvent_congr_of_support _ _ _ fun _ _ => by simp]
        refine (prEvent_evalNoncesDom_le sk p.2.2.1 [] p.2.2.2).trans ?_
        simp only [List.length_nil, Nat.add_zero]
        have hsum : p.2.2.1.card + p.2.2.2.length ≤ 2 * qH + 3 * qS := by omega
        calc _ ≤ (qS : ℝ≥0∞) * (((2 * qH + 3 * qS : ℕ) : ℝ≥0∞) * ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
          _ = ENNReal.ofReal ((qS : ℝ) * (2 * (qH : ℝ) + 3 * (qS : ℝ)) / (2 : ℝ) ^ 512) := by
            rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                mul_assoc, ENNReal.ofReal_natCast]
            congr 2
            · rw [← show ((2 * qH + 3 * qS : ℕ) : ℝ) = 2 * (qH : ℝ) + 3 * (qS : ℝ) by push_cast; ring,
                ENNReal.ofReal_natCast]
            · congr 1
              rw [
                  ← show ((2 ^ 256 * 2 ^ 256 : ℕ) : ℝ) =
                      (2 : ℝ) ^ 512 by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add],
                  ENNReal.ofReal_natCast])
  exact (show measureETVDist _ _ =
      measureETVDist (fProj <$> _) (fProj <$> _) by dsimp only [measureETVDist]; rw [hL, hR]).trans_le
    ((measureETVDist_map_le _ _ fProj Measurable.of_discrete).trans (htv_trk.trans hbad))

/-! ## Wide modular reduction and Schnorr HVZK random-oracle programming -/

private theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.toBitVec.isLt)

private theorem uint8_shift_signBit_roundtrip (b : UInt8) : (((b &&& 0x80) >>> 7) &&& 1) <<< 7 = (b &&& 0x80) := by
  have h : ∀ i : Fin 256, (((UInt8.ofNat i.val &&& 0x80) >>> 7) &&& 1) <<< 7 = (UInt8.ofNat i.val &&& 0x80) :=
      by decide
  simpa [uint8_ofNat_toNat_eq b] using h ⟨b.toNat, b.toBitVec.isLt⟩

private theorem uint8_shift_signBit_bool (b : UInt8) : ((b &&& 0x80) >>> 7) = 0 ∨ ((b &&& 0x80) >>> 7) = 1 := by
  have h : ∀ i : Fin 256, ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 0 ∨ ((UInt8.ofNat i.val &&& 0x80) >>> 7) = 1 :=
      by decide
  simpa [uint8_ofNat_toNat_eq b] using h ⟨b.toNat, b.toBitVec.isLt⟩

private theorem prEvent_uniform_zmod_hit_cache_le (c : sha512RoSpec.QueryCache) {g : ZMod l25519 →
    Bytes} (hg : Function.Injective g) :
    letI : MeasurableSpace (ZMod l25519) := ⊤
    𝒟[$ᵗ (ZMod l25519)] {rVal : ZMod l25519 | (c (g rVal)).isSome = true} ≤ c.enncard * (l25519 : ℝ≥0∞)⁻¹ := by
  classical
  let : MeasurableSpace (ZMod l25519) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample, ZMod.card, div_eq_mul_inv]
  set F := Finset.univ.filter (fun rVal : ZMod l25519 => (c (g rVal)).isSome = true)
  have hencard : (F.card : ℕ∞) ≤ c.toSet.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard F]
    refine Set.encard_le_encard_of_injOn (f := fun rVal => ⟨g rVal, (c (g rVal)).getD []⟩)
      (fun rVal hr =>
          by simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hr; simp [QueryCache.mem_toSet, hv])
      (fun _ _ _ _ h => hg (congrArg Sigma.fst h))
  exact mul_le_mul_of_nonneg_right (by unfold QueryCache.enncard; exact_mod_cast hencard) zero_le

private theorem measureETVDist_sig_hop23_step (P : Primitives) (C : XeddsaCurveWitness P) (sk m : Bytes) (c :
    sha512RoSpec.QueryCache) :
    letI : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
    measureETVDist ((sigRoImpl₁ P sk (.sign m)).run c) ((xeddsaSimSign P (P.x25519Base sk)
        (C.edSign (clampedScalarZMod sk)) m).run c) ≤
      ENNReal.ofReal deltaWide + (projNonH1 c).enncard * (l25519 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (ZMod l25519) := ⊤
  set aScalar := clampedScalarZMod sk
  set bSim := C.edSign aScalar
  set capA := C.compressEd aScalar
  set signBitByte : UInt8 := (bSim &&& 1) <<< 7
  have ha_eq : P.scalarFromBytesModOrder (clampScalar25519 sk) = encodeScalarBytes aScalar := by
    rw [C.scalarMod_eq, fitBytesRef_of_length_eq (clampScalar25519_length sk)]
    rfl
  have hcapA_honest : P.compress (edBaseMul P (P.scalarFromBytesModOrder (clampScalar25519 sk))) = capA :=
      by rw [ha_eq, compress_edBaseMul C]
  have hsignBitByte_honest : (capA.getD 31 0 &&& 0x80) = signBitByte := by
    dsimp only [signBitByte, bSim, capA]
    rw [← C.compressEd_signBit aScalar, uint8_shift_signBit_roundtrip]
  let rStep : ZMod l25519 → ProbComp (Bytes × sha512RoSpec.QueryCache) := fun rVal =>
    (sha512RoImpl (C.compressEd rVal ++ capA ++ m)).run c >>= fun p2 =>
      let s := P.scalarAdd (P.scalarMul (P.scalarFromWide p2.1) (encodeScalarBytes aScalar)) (encodeScalarBytes
          rVal)
      pure (C.compressEd rVal ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte], p2.2)
  let rStepSim : ZMod l25519 → ProbComp (Bytes × sha512RoSpec.QueryCache) := fun rVal =>
    sampleRandom64 >>= fun hDigest =>
      let c' := match c (C.compressEd rVal ++ capA ++ m) with | some _ => c | none => c.cacheQuery (C.compressEd
                                                                              rVal ++ capA ++ m) hDigest
      let s := P.scalarAdd (P.scalarMul (P.scalarFromWide hDigest) (encodeScalarBytes aScalar)) (encodeScalarBytes
          rVal)
      pure (C.compressEd rVal ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte], c')
  have hL_eq : (sigRoImpl₁ P sk (.sign m)).run c =ᵈ ((decodeScalarBytes <$> sampleRandom64) >>= rStep) := by
    dsimp only [sigRoImpl₁, StateT.run_mk]
    rw [bind_map_left]
    refine EvalDistEq.of_forall_prEvent_eq fun _ => ?_
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun h1Digest hh1 => ?_
    have hr_eq : P.scalarFromWide h1Digest = encodeScalarBytes (decodeScalarBytes h1Digest) :=
        by rw [C.scalarWide_eq, fitBytesRef_of_length_eq (sampleRandom64_length hh1)]
    rw [hcapA_honest, hr_eq, compress_edBaseMul C]
    congr 1
    congr 1
    apply congrArg (Bind.bind _)
    funext p2
    dsimp only [rStep, xeddsaSignFromDigests]
    rw [ha_eq, hr_eq, compress_edBaseMul C, compress_edBaseMul C, hsignBitByte_honest]
  obtain ⟨edPk, hmont, hrep_raw⟩ := C.montToEd_base sk bSim (C.edSign_bool aScalar)
  have hrep_edPk : C.RepresentsEd aScalar edPk :=
      by simpa only [bSim, aScalar, beq_self_eq_true, ↓reduceIte] using hrep_raw
  have hrep_neg := C.edNeg_represents hrep_edPk
  have hR_eq : (xeddsaSimSign P (P.x25519Base sk) bSim m).run c =ᵈ (($ᵗ (ZMod l25519)) >>= rStepSim) := by
    have hrun : (xeddsaSimSign P (P.x25519Base sk) bSim m).run c =
        (($ᵗ (ZMod l25519)) >>= fun sVal => sampleRandom64 >>= fun hDigest =>
          let capR := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
              (encodeScalarBytes sVal))
          let s := encodeScalarBytes sVal
          pure (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte],
            match c (capR ++ capA ++ m) with | some _ => c | none => c.cacheQuery (capR ++ capA ++ m) hDigest)) :=
                                                             by
      unfold xeddsaSimSign
      dsimp only
      rw [hmont]
      dsimp only [Option.getD_some]
      rw [C.compress_of_represents hrep_edPk]
      simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_modify, bind_pure_comp, map_pure,
          signBitByte, capA]
    rw [hrun]
    refine (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap_of_uniform ($ᵗ (ZMod l25519))
        sampleRandom64 _)).trans ?_
    refine (EvalDistEq.of_forall_prEvent_eq fun ev =>
        ?_).trans (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap_of_uniform sampleRandom64
            ($ᵗ (ZMod l25519)) _))
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support sampleRandom64 _ _ fun hDigest hh => ?_
    set hS := decodeScalarBytes hDigest
    have hh_eq : P.scalarFromWide hDigest = encodeScalarBytes hS := by rw [C.scalarWide_eq,
                                                                       fitBytesRef_of_length_eq
                                                                           (sampleRandom64_length hh)]
    have hsub : Pr{let z ← (($ᵗ (ZMod l25519)) >>= fun sVal =>
          let capR := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
              (encodeScalarBytes sVal))
          let s := encodeScalarBytes sVal
          pure (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte],
            match c (capR ++ capA ++ m) with | some _ => c | none => c.cacheQuery (capR ++ capA ++ m) hDigest))}[ev
                                                             z] =
        Pr{let z ← (((Equiv.addLeft (hS * aScalar)) <$> ($ᵗ (ZMod l25519))) >>= fun sVal =>
          let capR := P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
              (encodeScalarBytes sVal))
          let s := encodeScalarBytes sVal
          pure (capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte],
            match c (capR ++ capA ++ m) with | some _ => c | none => c.cacheQuery (capR ++ capA ++ m) hDigest))}[ev
                                                             z] :=
      ((SampleableType.map_uniformSample_evalDistEq_of_bijective
          (Equiv.addLeft (hS * aScalar)).bijective).symm.bind
        (fun _ => EvalDistEq.refl _)).prEvent_eq ev
    rw [bind_map_left] at hsub
    refine hsub.trans ?_
    rw [map_bind, map_bind]
    refine OracleComp.prEvent_bind_congr_of_support ($ᵗ (ZMod l25519)) _ _ fun rVal _ => ?_
    have hdsmb : P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) (P.edNeg edPk)
        (encodeScalarBytes (hS * aScalar + rVal))) = C.compressEd rVal := by
      rw [hh_eq, C.compress_of_represents (C.dsmb_represents hS _ hrep_neg)]
      congr 1
      ring
    have hs_eq : encodeScalarBytes (hS * aScalar + rVal) =
        P.scalarAdd (P.scalarMul (P.scalarFromWide hDigest) (encodeScalarBytes aScalar)) (encodeScalarBytes rVal) :=
            by
      rw [hh_eq, C.scalarMul_eq, C.scalarAdd_eq]
    have hadd : (Equiv.addLeft (hS * aScalar)) rVal = hS * aScalar + rVal := rfl
    rw [hadd, hdsmb, hs_eq]; dsimp only; cases c.toFn (C.compressEd rVal ++ capA ++ m) <;> rfl
  have hhop2 := (measureETVDist_bind_le (decodeScalarBytes <$> sampleRandom64) ($ᵗ (ZMod l25519)) rStep
      Measurable.of_discrete).trans measureETVDist_decode_sampleRandom64_zmod
  have hhop3 : measureETVDist (($ᵗ (ZMod l25519)) >>= rStep) (($ᵗ (ZMod l25519)) >>= rStepSim) ≤
      (projNonH1 c).enncard * (l25519 : ℝ≥0∞)⁻¹ := by
    have hbad_le :=
        measureETVDist_bind_bind_le_of_bad ($ᵗ (ZMod l25519)) rStep rStepSim Measurable.of_discrete
            Measurable.of_discrete
      (bad := {rVal | (projNonH1 c (C.compressEd rVal ++ capA ++ m)).isSome = true}) MeasurableSet.of_discrete 0
      (Filter.Eventually.of_forall fun rVal hnb => by
        have hisH1 : isH1 (C.compressEd rVal ++ capA ++ m) = false := by
          rw [List.append_assoc]
          exact isH1_eq_false_of_inRange (C.compressEd_len rVal) (C.compressEd_inRange rVal)
        have hc_none : c (C.compressEd rVal ++ capA ++ m) = none := by
          change ¬ (projNonH1 c _).isSome = true at hnb
          rw [projNonH1_apply] at hnb
          simp only [hisH1, Bool.false_eq_true, ↓reduceIte] at hnb
          cases hct : c _ with | none => rfl | some _ => exact absurd (by simp [hct]) hnb
        dsimp only [rStep, rStepSim]
        rw [sha512RoImpl_run_none hc_none, bind_map_left, hc_none, measureETVDist_self])
    rw [zero_mul, add_zero] at hbad_le
    exact hbad_le.trans (prEvent_uniform_zmod_hit_cache_le (projNonH1 c) fun _ _ h =>
        C.compressEd_inj (List.append_cancel_right (List.append_cancel_right h)))
  exact (show measureETVDist _ _ =
      measureETVDist ((decodeScalarBytes <$> sampleRandom64) >>= rStep) (($ᵗ (ZMod l25519)) >>= rStepSim) by
    dsimp only [measureETVDist]
    rw [hL_eq.evalDist_eq,
        hR_eq.evalDist_eq]).trans_le ((measureETVDist_triangle _ _ _).trans (add_le_add hhop2 hhop3))

private def liftNoBad (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) :
    QueryImpl XeddsaRomOracleSpec (StateT (sha512RoSpec.QueryCache × Bool) ProbComp) :=
  fun q => StateT.mk fun (c, b) => (fun z : XeddsaRomOracleSpec.Range q × sha512RoSpec.QueryCache =>
      (z.1, (z.2, b))) <$> (impl q).run c

private theorem sha512RoImpl_projNonH1_enncard_le (t : Bytes) (c : sha512RoSpec.QueryCache)
    {w : Bytes × sha512RoSpec.QueryCache} (hw : w ∈ support ((sha512RoImpl t).run c)) :
    (projNonH1 w.2).enncard ≤ (projNonH1 c).enncard + 1 := by
  cases hct : c t with
  | some _ =>
      rw [sha512RoImpl_run_some hct, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact le_self_add
  | none =>
    rw [sha512RoImpl_run_none hct, support_map] at hw
    rcases hw with ⟨_, _, rfl⟩
    rw [projNonH1_cacheQuery]
    split_ifs
    · exact le_self_add
    · exact QueryCache.enncard_cacheQuery_le _ _ _

private theorem sha512RoImpl_projNonH1_enncard_eq_of_isH1 {t : Bytes} (ht : isH1 t =
    true) (c : sha512RoSpec.QueryCache)
    {w : Bytes × sha512RoSpec.QueryCache} (hw : w ∈ support ((sha512RoImpl t).run c)) :
    (projNonH1 w.2).enncard = (projNonH1 c).enncard := by
  cases hct : c t with
  | some _ =>
      rw [sha512RoImpl_run_some hct, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      rfl
  | none =>
      rw [sha512RoImpl_run_none hct, support_map] at hw
      rcases hw with ⟨_, _, rfl⟩
      rw [projNonH1_cacheQuery, ht]
      rfl

private theorem impl₁_projNonH1_growth (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (t : XeddsaRomOracleSpec.Domain) (p : sha512RoSpec.QueryCache × Bool) (hb : p.2 = false)
    (hpred : isRomSigChalQuery t = true ∨ isRomGrowthQuery t = true)
    (z : XeddsaRomOracleSpec.Range t × (sha512RoSpec.QueryCache × Bool))
    (hz : z ∈ support ((liftNoBad (impl₁ P ddh sk) t).run p)) :
    (projNonH1 z.2.1).enncard ≤ (projNonH1 p.1).enncard + 1 := by
  rcases p with ⟨c, b⟩
  dsimp at hb
  subst hb
  dsimp only [liftNoBad, StateT.run_mk] at hz
  rw [support_map] at hz
  rcases hz with ⟨w, hw, rfl⟩
  dsimp only
  rcases t with (((_ | pq) | bs) | (sq | ⟨_, _, _⟩))
  · simp [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
      isRomPrimSigSignQuery] at hpred
  · cases pq with
    | sigSign sk' m' r' =>
      change w ∈ support ((simulateQ sha512RoImpl (xeddsaSignRo P sk' m' r')).run c) at hw
      rw [simulateQ_sha512RoImpl_xeddsaSignRo_run] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      rcases hw with ⟨p1, hp1, p2, hp2, rfl⟩
      dsimp only
      exact sha512RoImpl_projNonH1_enncard_eq_of_isH1 (h1Input_isH1 sk' m' r') c hp1 ▸
          sha512RoImpl_projNonH1_enncard_le _ p1.2 hp2
    | sigVerify pk' m' sg' =>
      simp only [mkRomImpl_prim, primRoStep] at hw
      unfold xeddsaVerifyRo at hw
      split_ifs at hw
      · dsimp only at hw; cases hmont : P.montToEd pk' ((sg'.getD 63 0 &&& 0x80) >>> 7) <;> rw [hmont] at hw
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact le_self_add
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            StateT.run_bind,
            simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          rcases hw with ⟨p1, hp1, rfl⟩
          exact sha512RoImpl_projNonH1_enncard_le _ c hp1
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact le_self_add
    | _ => simp [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
        isRomPrimSigSignQuery] at hpred
  · exact sha512RoImpl_projNonH1_enncard_le bs c hw
  · cases sq with | sign m =>
    simp only [mkRomImpl_sig, sigRoImpl₁, StateT.run_mk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hw
    rcases hw with ⟨_, _, p2, hp2, rfl⟩
    dsimp only
    exact sha512RoImpl_projNonH1_enncard_le _ c hp2
  · simp [isRomSigChalQuery, isRomGrowthQuery, isRomDirectRoQuery, isRomPrimVerifyQuery,
      isRomPrimSigSignQuery] at hpred

private theorem impl₁_projNonH1_free (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (t : XeddsaRomOracleSpec.Domain) (p : sha512RoSpec.QueryCache × Bool) (hb : p.2 = false)
    (hnotS : ¬ isRomSigChalQuery t = true) (hnotG : ¬ isRomGrowthQuery t = true)
    (z : XeddsaRomOracleSpec.Range t × (sha512RoSpec.QueryCache × Bool))
    (hz : z ∈ support ((liftNoBad (impl₁ P ddh sk) t).run p)) :
    (projNonH1 z.2.1).enncard ≤ (projNonH1 p.1).enncard := by
  rcases p with ⟨c, b⟩
  dsimp at hb
  subst hb
  dsimp only [liftNoBad, StateT.run_mk] at hz
  rw [support_map] at hz
  rcases hz with ⟨w, hw, rfl⟩
  dsimp only
  rcases t with (((_ | pq) | _) | (_ | ⟨_, _, _⟩))
  · simp only [mkRomImpl_unif, QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hw
    rcases hw with ⟨_, _, rfl⟩
    exact le_rfl
  · cases pq with
    | sigSign _ _ _ => exact absurd (by simp [isRomGrowthQuery, isRomPrimSigSignQuery]) hnotG
    | sigVerify _ _ _ => exact absurd (by simp [isRomGrowthQuery, isRomPrimVerifyQuery]) hnotG
    | _ =>
        simp only [mkRomImpl_prim, primRoStep, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hw
        subst hw
        exact le_rfl
  · exact absurd (by simp [isRomGrowthQuery, isRomDirectRoQuery]) hnotG
  · exact absurd (by simp [isRomSigChalQuery]) hnotS
  · simp only [mkRomImpl_ddh, ddhStateImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact le_rfl

private theorem measureETVDist_hop23_le {α : Type} (P : Primitives) (C : XeddsaCurveWitness P)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist ((simulateQ (impl₁ P ddh sk) oa).run ∅)
      ((simulateQ (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk))) oa).run ∅) ≤
      ENNReal.ofReal ((qS : ℝ) * deltaWide + (qS : ℝ) * ((qS : ℝ) + (qH : ℝ)) / (l25519 : ℝ)) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  let : MeasurableSpace (α × sha512RoSpec.QueryCache × Bool) := ⊤
  have hproj (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) :
      Prod.map id Prod.fst <$> (simulateQ (liftNoBad impl) oa).run (∅, false) = (simulateQ impl oa).run ∅ :=
    OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun _ ⟨_, _⟩ =>
        by dsimp only [liftNoBad, StateT.run_mk]; rw [Functor.map_map]; exact id_map _) oa (∅, false)
  have hmono (impl : QueryImpl XeddsaRomOracleSpec Sha512RoComp) :
      ∀ t (p : sha512RoSpec.QueryCache × Bool), p.2 = true → ∀ z ∈ support ((liftNoBad impl t).run p), z.2.2 = true :=
          by
    intro t ⟨_, _⟩ hb z hz
    dsimp at hb
    subst hb
    dsimp only [liftNoBad, StateT.run_mk] at hz
    rw [support_map] at hz
    rcases hz with ⟨_, _, rfl⟩
    rfl
  have hbad0 : Pr{let z ← (simulateQ (liftNoBad (impl₁ P ddh sk)) oa).run (∅, false)}[z.2.2 = true] = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ht => Bool.false_ne_true
      ((OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad (liftNoBad (impl₁ P ddh sk))
          (fun p => p.2 = false)
        (fun _ ⟨_, _⟩ hb _ hw =>
            by dsimp at hb; subst hb; dsimp only [liftNoBad, StateT.run_mk] at hw; rw [support_map] at hw; rcases hw with ⟨_, _, rfl⟩; rfl) oa rfl z hz).symm.trans ht)
  have hsd := OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    (liftNoBad (impl₁ P ddh sk)) (liftNoBad (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk))))
    (fun q => isRomSigChalQuery q = true) (fun s =>
        ENNReal.ofReal deltaWide + (projNonH1 s).enncard * (l25519 : ℝ≥0∞)⁻¹)
    (fun t ht s => by
      rcases t with (((_ | _) | _) | (sq | _)) <;> try (simp [isRomSigChalQuery] at ht)
      cases sq with | sign m =>
      let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
      let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache × Bool) := ⊤
      change measureETVDist ((fun z : Bytes × sha512RoSpec.QueryCache => (z.1, (z.2, false))) <$> (sigRoImpl₁ P sk
          (.sign m)).run s)
        ((fun z : Bytes × sha512RoSpec.QueryCache => (z.1, (z.2, false))) <$> (xeddsaSimSign P (P.x25519Base sk)
            (C.edSign (clampedScalarZMod sk)) m).run s) ≤ _
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (measureETVDist_sig_hop23_step P C sk m s))
    (fun t ht s => by rcases t with (((_ | _) | _) | (_ | ⟨_, _, _⟩)) <;> first | rfl | exact absurd (by simp [isRomSigChalQuery]) ht)
    (hmono _) oa hqS (∅, false)
  rw [hbad0, add_zero] at hsd
  have hslack := OracleComp.ProgramLogic.Relational.expectedQuerySlack_resource_le (liftNoBad (impl₁ P ddh sk))
    (fun q => isRomSigChalQuery q = true) (fun q => isRomGrowthQuery q = true) (fun s => (projNonH1 s).enncard)
    (ENNReal.ofReal deltaWide) (l25519 : ℝ≥0∞)⁻¹
    (impl₁_projNonH1_growth P ddh sk) (impl₁_projNonH1_free P ddh sk) oa hqS hqH ∅
  simp only [projNonH1_empty, QueryCache.enncard_empty, zero_add] at hslack
  have hl_pos : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  have hdelta_nonneg : 0 ≤ deltaWide := by
    unfold deltaWide
    positivity
  rw [← hproj (impl₁ P ddh sk), ← hproj (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk)))]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ((hsd.trans hslack).trans_eq ?_)
  rw [ENNReal.ofReal_add
      (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos hl_pos, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_natCast l25519]

/-! ## Combined HVZK simulation bounds -/

private theorem measureETVDist_projNonH1_impl₀_impl₃_le {α : Type} (P : Primitives) (C : XeddsaCurveWitness P)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp XeddsaRomOracleSpec α) {qS qH : ℕ}
    (hqS : oa.IsQueryBoundP (fun q => isRomSigChalQuery q = true) qS)
    (hqH : oa.IsQueryBoundP (fun q => isRomGrowthQuery q = true) qH) :
    letI : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
    measureETVDist (Prod.map id projNonH1 <$> (simulateQ (impl₀ P ddh sk) oa).run ∅)
      (Prod.map id projNonH1 <$> (simulateQ (impl₃ P ddh (P.x25519Base sk) (C.edSign (clampedScalarZMod sk)))
          oa).run ∅) ≤
      ENNReal.ofReal (xeddsaSimLoss qS qH) := by
  let : MeasurableSpace (α × sha512RoSpec.QueryCache) := ⊤
  have hl_pos : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  have hdelta_nonneg : 0 ≤ deltaWide := by
    unfold deltaWide
    positivity
  refine (measureETVDist_triangle _ (Prod.map id projNonH1 <$> (simulateQ (impl₁ P ddh sk) oa).run ∅) _).trans ?_
  refine (add_le_add (measureETVDist_hop1_le P ddh sk oa hqS hqH)
    ((measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (measureETVDist_hop23_le P C ddh sk oa hqS
        hqH))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; unfold xeddsaSimLoss; rw [← add_assoc]

private theorem evalDistEq_xeddsaVerifyRo_projNonH1 (P : Primitives) (C : XeddsaCurveWitness P)
    (sk m sig : Bytes) (c : sha512RoSpec.QueryCache) :
    (simulateQ sha512RoImpl (xeddsaVerifyRo P (P.x25519Base sk) m sig)).run' c =ᵈ
      (simulateQ sha512RoImpl (xeddsaVerifyRo P (P.x25519Base sk) m sig)).run' (projNonH1 c) := by
  unfold xeddsaVerifyRo
  split_ifs with hguard
  · dsimp only
    set signBit : UInt8 := (sig.getD 63 0 &&& 0x80) >>> 7
    obtain ⟨edPk, hmont, hrep_raw⟩ := C.montToEd_base sk signBit (uint8_shift_signBit_bool (sig.getD 63 0))
    rw [hmont]
    dsimp only
    set capA := P.compress edPk
    set minusCapA := P.edNeg edPk
    set capR := sig.take 32
    set sClamped := (sig.drop 32).take 31 ++ [(sig.drop 32).getD 31 0 &&& 0x7F]
    let checkFn : Bytes → Bool := fun hDigest =>
      P.compress (P.doubleScalarMulBasepoint (P.scalarFromWide hDigest) minusCapA (P.scalarFromBytesModOrder
          sClamped)) == capR
    have hrun' (c' : sha512RoSpec.QueryCache) :
        (simulateQ sha512RoImpl (liftM (OracleSpec.query (spec := sha512RoSpec) (capR ++ capA ++ m)) >>= fun h =>
            pure (checkFn h))).run' c' =
          checkFn <$> (sha512RoImpl (capR ++ capA ++ m)).run' c' := by
      simp [StateT.run'_eq, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          Functor.map_map, bind_pure_comp]
    change (simulateQ sha512RoImpl _).run' c =ᵈ (simulateQ sha512RoImpl _).run' (projNonH1 c)
    rw [hrun' c, hrun' (projNonH1 c)]
    cases ht : isH1 (capR ++ capA ++ m) with
    | false =>
      have happ : c (capR ++ capA ++ m) = projNonH1 c (capR ++ capA ++ m) := by
        rw [projNonH1_apply, ht]
        rfl
      rw [show (sha512RoImpl (capR ++ capA ++ m)).run' c = (sha512RoImpl (capR ++ capA ++ m)).run' (projNonH1 c) by
        rw [StateT.run'_eq, StateT.run'_eq]
        cases hc1 : c _ with
        | some v => rw [sha512RoImpl_run_some hc1, sha512RoImpl_run_some (happ.symm.trans hc1), map_pure, map_pure]
        | none => rw [sha512RoImpl_run_none hc1, sha512RoImpl_run_none (happ.symm.trans hc1), Functor.map_map,
            Functor.map_map]]
    | true =>
      have hsig_len : sig.length = 64 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hguard).1).2
      have hcapR_len : capR.length = 32 := by simp [capR, hsig_len]
      have hcapR_eq : capR = xeddsaHashPrefix := by
        unfold isH1 at ht; rw [List.append_assoc,
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht; exact eq_of_beq ht
      have hcf : checkFn = fun _ => false := funext fun hDigest => by
        dsimp only [checkFn]
        rw [C.scalarWide_eq hDigest, C.scalarMod_eq sClamped,
            C.compress_of_represents (C.dsmb_represents _ _ (C.edNeg_represents hrep_raw)), hcapR_eq]
        set z : ZMod l25519 := _
        cases hbeq : (C.compressEd z == xeddsaHashPrefix)
        · rfl
        · have hrange := C.compressEd_inRange z
          rw [eq_of_beq hbeq, scalarIsInRange_clearSignBit32_xeddsaHashPrefix] at hrange
          exact absurd hrange Bool.false_ne_true
      rw [hcf]
      have hconst (mx : ProbComp Bytes) : (fun _ => false) <$> mx =ᵈ (pure false : ProbComp Bool) :=
        EvalDistEq.of_forall_prEvent_eq fun p => by
          let : MeasurableSpace Bytes := ⊤
          rw [prEvent_map]
          by_cases hpf : p false
          · rw [prEvent_const_of_lossless mx
              (by rw [prEvent_true_eq_evalDist_apply_univ, evalDist_apply_univ_eq_one]) hpf]; simp [hpf]
          · simp [hpf]
      exact (hconst _).trans (hconst _).symm
  · rfl

private theorem toReal_le_add_of_measureETVDist_le (mx my : ProbComp Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : letI : MeasurableSpace Bool := ⊤; measureETVDist mx my ≤ ENNReal.ofReal δ) :
    (𝒟[mx] {true}).toReal ≤ (𝒟[my] {true}).toReal + δ := by
  let : MeasurableSpace Bool := ⊤
  have habs := (measure_absDiff_apply_le_measureETVDist mx my (s := {true}) MeasurableSet.of_discrete).trans htv
  set p := 𝒟[mx] {true}
  set q := 𝒟[my] {true}
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one mx _)
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one my _)
  rcases le_total p q with hpq | hqp
  · linarith [ENNReal.toReal_mono hq_top hpq]
  · simp only [ENNReal.absDiff, tsub_eq_zero_of_le hqp, add_zero] at habs
    have hdiff : p.toReal - q.toReal ≤ δ := by
      rw [← ENNReal.toReal_sub_of_le hqp hp_top, ← ENNReal.toReal_ofReal hδ]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top habs
    linarith

private theorem measureETVDist_bind_probComp_le {α β : Type} [MeasurableSpace β]
    (mx : ProbComp α) (f g : α → ProbComp β) {ε : ℝ≥0∞} (hfg : ∀ a, measureETVDist (f a) (g a) ≤ ε) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ ε := by
  let : MeasurableSpace α := ⊤
  have : IsProbabilityMeasure 𝒟[mx] := ⟨evalDist_apply_univ_eq_one mx⟩
  refine (measureETVDist_bind_bind_le_lintegral mx f g Measurable.of_discrete Measurable.of_discrete (fun _ => ε)
      (Filter.Eventually.of_forall hfg)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

private theorem xeddsaSimLoss_nonneg (qS qH : ℕ) : 0 ≤ xeddsaSimLoss qS qH := by
  unfold xeddsaSimLoss deltaWide
  have hl_pos : (0 : ℝ) < (l25519 : ℝ) := by exact_mod_cast l25519_pos
  positivity

/-- HVZK signing-simulation bound for `GapDhWithSignRo`. -/
theorem gapDhWithSignRo_le_sim (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) (A : GapDhWithSignRoAdv) (hA : A.Bounded) :
    GapDhWithSignRo P P.isValidDhTriple P.pow8 A ≤
      (𝒟[gapDhWithSignSimExp P C P.isValidDhTriple P.pow8 A] {true}).toReal +
        xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  let _ := hWF
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bytes × sha512RoSpec.QueryCache) := ⊤
  obtain ⟨_, hq_sig, _, hq_ro, hq_ver, hq_psig⟩ := hA
  have hloss_nn := xeddsaSimLoss_nonneg A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign)
  refine toReal_le_add_of_measureETVDist_le _ _ hloss_nn (measureETVDist_bind_probComp_le sampleScalar32 _ _ fun u
      =>
    measureETVDist_bind_probComp_le sampleScalar32 _ _ fun v => ?_)
  set U := P.x25519Base u
  set V := P.x25519Base v
  let winFn : Bytes × sha512RoSpec.QueryCache → Bool := fun z => P.pow8 z.1 == P.pow8 (P.x25519 u V)
  change measureETVDist (gapDhWithSignRoExpAt P P.isValidDhTriple P.pow8 u v A)
    (gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A) ≤ _
  have hL : gapDhWithSignRoExpAt P P.isValidDhTriple P.pow8 u v A =
      winFn <$> (Prod.map id projNonH1 <$> (simulateQ (impl₀ P P.isValidDhTriple u) (A.run U V)).run ∅) := by
    unfold gapDhWithSignRoExpAt
    simp [mkRomImpl, primBaseRoImpl, StateT.run'_eq, Functor.map_map, bind_pure_comp, winFn, U, V]
    rfl
  have hR : gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A =
      winFn <$> (Prod.map id projNonH1 <$> (simulateQ
          (impl₃ P P.isValidDhTriple U (C.edSign (clampedScalarZMod u))) (A.run U V)).run ∅) := by
    unfold gapDhWithSignSimExpAt gapDhWithSignSimRun
    simp [mkRomImpl, primBaseRoImpl, StateT.run'_eq, Functor.map_map, bind_pure_comp, winFn, U, V]
    rfl
  rw [hL, hR]
  exact (measureETVDist_map_le _ _ winFn Measurable.of_discrete).trans
    (measureETVDist_projNonH1_impl₀_impl₃_le P C P.isValidDhTriple u (A.run U V) (hq_sig U V)
      (isQueryBoundP_growth_of_bounds (hq_ro U V) (hq_ver U V) (hq_psig U V)))

/-- HVZK signing-simulation bound for `GapSigEufCmaRo`. -/
theorem gapSigEufCmaRo_le_sim (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) (A : GapSigEufCmaRoAdv) (hA : A.Bounded) :
    GapSigEufCmaRo P P.isValidDhTriple A ≤
      (𝒟[gapSigEufCmaSimExp P C P.isValidDhTriple A] {true}).toReal +
        xeddsaSimLoss A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (((Bytes × Bytes) × List Bytes) × sha512RoSpec.QueryCache) := ⊤
  obtain ⟨hq_sig, _, _, hq_ro, hq_ver, hq_psig⟩ := hA
  have hloss_nn := xeddsaSimLoss_nonneg A.q_sig (xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign)
  refine toReal_le_add_of_measureETVDist_le _ _ hloss_nn (measureETVDist_bind_probComp_le sampleScalar32 _ _ fun sk =>
      ?_)
  set pk := P.x25519Base sk
  set oa := (simulateQ logSigQuery (A.run pk)).run ([] : List Bytes)
  let post : ((Bytes × Bytes) × List Bytes) × sha512RoSpec.QueryCache → ProbComp Bool := fun z =>
    (fun ok : Bool =>
        ok && decide (z.1.1.1 ∉ z.1.2)) <$> (simulateQ sha512RoImpl (xeddsaVerifyRo P pk z.1.1.1 z.1.1.2)).run' z.2
  have hRewrite (sigH : QueryImpl sigOracleSpec Sha512RoComp) :
      (let sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp) :=
         fun (.sign m) => do let sig ← liftM (m := Sha512RoComp) (sigH (.sign m)); modify (m :: ·); return sig
       let ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) Sha512RoComp) :=
           fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
       let fullImpl := (primBaseRoImpl P).liftTarget (StateT (List Bytes) Sha512RoComp) + (sigImpl + ddhImpl)
       (do let ((mStar, sigStar), signedMsgs) ← (simulateQ fullImpl (A.run pk)).run []
           let ok ← simulateQ sha512RoImpl (xeddsaVerifyRo P pk mStar sigStar)
           return (ok && decide (mStar ∉ signedMsgs))).run' ∅) =ᵈ
      ((Prod.map id projNonH1 <$> (simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa).run ∅) >>= post) :=
          by
    dsimp only
    rw [simulateQ_stateSig_eq_logSigQuery P P.isValidDhTriple sigH (A.run pk) []]
    have hunf : (((simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa) >>= fun out =>
        (simulateQ sha512RoImpl (xeddsaVerifyRo P pk out.1.1 out.1.2)) >>= fun ok =>
            pure (ok && decide (out.1.1 ∉ out.2))).run' ∅) =
        ((simulateQ (mkRomImpl P P.isValidDhTriple sha512RoImpl sigH) oa).run ∅ >>= post) := by
      simp [StateT.run'_eq, StateT.run_bind, map_bind, Functor.map_map, bind_pure_comp, post]
    let ddhB : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    have hEqImpl : primBaseRoImpl P + (sigH + ddhB) = mkRomImpl P P.isValidDhTriple sha512RoImpl sigH := rfl
    rw [
        show (fun x : DdhQuery =>
            match x with | (X, Y, Z) => (pure (P.isValidDhTriple X Y Z) : Sha512RoComp Bool)) = ddhB from rfl,
        hEqImpl]
    change _ =ᵈ _
    rw [hunf, bind_map_left]
    exact EvalDistEq.bind EvalDistEq.rfl fun z =>
        (evalDistEq_xeddsaVerifyRo_projNonH1 P C sk z.1.1.1 z.1.1.2 z.2).map _
  have hL : gapSigEufCmaRoExpAt P P.isValidDhTriple sk A =ᵈ ((Prod.map id projNonH1 <$>
      (simulateQ (impl₀ P P.isValidDhTriple sk) oa).run ∅) >>= post) := by
    unfold gapSigEufCmaRoExpAt
    rw [hWF.sigPkGen_eq_x25519Base]
    have hsig : (fun (.sign m) =>
        do let r ← liftM (m := ProbComp) sampleRandom64; let sig ← liftM (m := Sha512RoComp) (simulateQ
            sha512RoImpl (xeddsaSignRo P sk m r)); modify (m :: ·); return sig) =
        (fun (.sign m) =>
            do let sig ← liftM (m := Sha512RoComp) (sigRoImpl₀ P sk (.sign m)); modify (m :: ·); return sig :
                QueryImpl sigOracleSpec (StateT (List Bytes) Sha512RoComp)) := by
      funext ⟨m⟩
      simp only [sigRoImpl₀, monadLift_bind, bind_assoc]
      rfl
    dsimp only
    rw [hsig]
    exact hRewrite (sigRoImpl₀ P sk)
  have hR : gapSigEufCmaSimExpAt P P.isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A =ᵈ
      ((Prod.map id projNonH1 <$>
          (simulateQ (impl₃ P P.isValidDhTriple pk (C.edSign (clampedScalarZMod sk))) oa).run ∅) >>= post) :=
    hRewrite (sigRoImpl₃ P pk (C.edSign (clampedScalarZMod sk)))
  change measureETVDist (gapSigEufCmaRoExpAt P P.isValidDhTriple sk A)
    (gapSigEufCmaSimExpAt P P.isValidDhTriple sk (C.edSign (clampedScalarZMod sk)) A) ≤ _
  exact (show measureETVDist _ _ =
      measureETVDist _ _ by dsimp only [measureETVDist]; rw [hL.evalDist_eq, hR.evalDist_eq]).trans_le
    ((measureETVDist_bind_le _ _ post Measurable.of_discrete).trans
      (measureETVDist_projNonH1_impl₀_impl₃_le P C P.isValidDhTriple sk oa
        (isQueryBoundP_logSigQuery (hq_sig pk) [])
        (isQueryBoundP_logSigQuery (isQueryBoundP_growth_of_bounds (hq_ro pk) (hq_ver pk) (hq_psig pk)) [])))

end Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim
