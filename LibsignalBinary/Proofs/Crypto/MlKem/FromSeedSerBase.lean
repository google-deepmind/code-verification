/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common

/-!
# Signed `serialize_12`, Alignment, & `byteEncode 12` Bridges (`FromSeedSerBase`)

Pure vector-level and memory-layout combinators for Track D (`9 × serialize_12` + `SHA3-256` +
keypair assembly, `+0x6a6c .. +0x785c`) of `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase

open Arm64 (leBytes16 leBytes32)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp emp Entails Reaches ptsTo ptsTo_append ptsToUninit ptsToUninit_add
  ptsTo_uninit_of_full sepConj_mono_left bupd_frame_r
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (getD_ofFn_256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ fipsZetas Poly Poly16 zeroPoly polyAdd nttStage polyNtt byteEncode
  samplePolyCbd2 sampleVecCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane64 pack8x16 dup8x16 ext_lane16 PolyVec128
  lane16_pack8x16 lane16_dup8x16 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdCmltZero8h simdExt16b simdTrn1_8h simdTrn2_8h
  simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d
  lane16_and lane16_simdAdd8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  toUnsignedRep16 toUnsignedRep16_spec lane16_toUnsignedRep_cmlt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunk byteEncodeChunkVec byteEncode_length byteEncode_chunk_slice_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  unpack16 unpack32 neonSerialize12Mix neonSerialize12Mix_unmasked
  neonSerialize12Half neonSerialize12Bytes neonSerialize12Bytes_eq
)

/-! ## 1. `16`-Byte SP Alignment & `orr x, x, #0xc` Pointer Identity -/

theorem sp_sub_mod16 {sp : BitVec 64} {off : Nat}
    (hsp : sp.toNat % 16 = 0) (hoff : off % 16 = 0) (hle : off ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have hlt : off < 2 ^ 64 := Nat.lt_of_le_of_lt hle sp.isLt
  have hmod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt hlt
  have hbv : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, hmod]
  have hsub : (sp - BitVec.ofNat 64 off).toNat = sp.toNat - off := by
    rw [BitVec.toNat_sub_of_le, hbv]
    rw [BitVec.le_def, hbv]
    exact hle
  omega

theorem add_aligned16_mod16 {base : BitVec 64} {off : Nat}
    (hbase : base.toNat % 16 = 0) (hoff : off % 16 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (base.toNat + off % 2 ^ 64) % 2 ^ 64 % 16 = (base.toNat + off % 2 ^ 64) % 16 :=
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)
  have h2 : off % 2 ^ 64 % 16 = off % 16 :=
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)
  omega

theorem orr_0xc_eq_add {addr : BitVec 64} (halign : addr.toNat % 16 = 0) :
    addr ||| 0xc#64 = addr + 0xc#64 := by
  let q := addr.toNat / 16
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  have hq_eq : 16 * q = addr.toNat := by omega
  have hadd_nat : (addr + 0xc#64).toNat = 16 * q + 12 := by
    rw [BitVec.toNat_add, ← hq_eq]
    change (16 * q + 12) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or]
  have hbit : ∀ (x : BitVec 64) (i : Nat),
      x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) := by
    intro x i
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    by_cases hm : (x.toNat / 2 ^ i) % 2 = 0
    · simp [hm]
    · have hm1 : (x.toNat / 2 ^ i) % 2 = 1 := by omega
      simp [hm1]
  rw [hbit addr k, hbit 0xc#64 k, hbit (addr + 0xc#64) k, ← hq_eq, hadd_nat]
  rcases k with _ | _ | _ | _ | k'
  · simp [show (16 * q) % 2 = 0 by omega, show (16 * q + 12) % 2 = 0 by omega]
  · simp [show ((16 * q) / 2) % 2 = 0 by omega, show ((16 * q + 12) / 2) % 2 = 0 by omega]
  · simp [show ((16 * q) / 4) % 2 = 0 by omega, show ((16 * q + 12) / 4) % 2 = 1 by omega]
  · simp [show ((16 * q) / 8) % 2 = 0 by omega, show ((16 * q + 12) / 8) % 2 = 1 by omega]
  · have hpow : 2 ^ (k' + 4) = 16 * 2 ^ k' := by rw [Nat.pow_add]; omega
    have hc0 : ((0xc#64).toNat / (16 * 2 ^ k')) % 2 = 0 := by
      have hgt : 12 < 16 * 2 ^ k' := by have := Nat.one_le_pow k' 2 (by decide); omega
      rw [show (0xc#64).toNat = 12 from rfl, Nat.div_eq_of_lt hgt]
    have hd1 : (16 * q) / (16 * 2 ^ k') = q / 2 ^ k' := by
      rw [← Nat.div_div_eq_div_mul, show (16 * q) / 16 = q by omega]
    have hd2 : (16 * q + 12) / (16 * 2 ^ k') = q / 2 ^ k' := by
      rw [← Nat.div_div_eq_div_mul, show (16 * q + 12) / 16 = q by omega]
    rw [hpow, hc0, hd1, hd2]
    simp

/-! ## 2. Canonical Coefficient Bounds (`< 3329`) for `polyAdd` and `polyNtt` -/

theorem polyAdd_getD_lt_mlkemQ (fa fb : Poly) {idx : Nat} (hidx : idx < 256) :
    (polyAdd fa fb).getD idx 0 < mlkemQ := by
  rw [polyAdd, getD_ofFn_256 _ _ _ hidx]
  exact Nat.mod_lt _ (by decide)

private theorem nttStage_eq_butterfly_local (len kInit : Nat) (f : Poly) :
    nttStage len kInit f =
      (butterflyStage len
        (fun blk fj fjl =>
          let t := (fipsZetas.getD (kInit + blk) 0 * fjl) % mlkemQ
          ((fj + t) % mlkemQ, (fj + mlkemQ - t) % mlkemQ))
        0 f,
       kInit + 256 / (2 * len)) := by
  unfold nttStage butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let fj := arr.getD j 0
          let fjl := arr.getD (j + len) 0
          let t := (fipsZetas.getD k 0 * fjl) % mlkemQ
          (arr.set! j ((fj + t) % mlkemQ)).set! (j + len) ((fj + mlkemQ - t) % mlkemQ))
        cur)
    (· + 1) (kInit + ·) kInit (Nat.add_zero kInit) (fun b => (Nat.add_assoc kInit b 1).symm) f

private theorem nttStage_size (len kInit : Nat) (f : Poly)
    (hsz : f.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (nttStage len kInit f).1.size = 256 := by
  rw [nttStage_eq_butterfly_local]
  exact butterflyStage_size _ 0 hsz hlen hdiv

theorem polyNtt_size_and_lt {f : Poly} (hsz : f.size = 256) :
    (polyNtt f).size = 256 ∧ ∀ idx < 256, (polyNtt f).getD idx 0 < mlkemQ := by
  unfold polyNtt
  dsimp only
  set s128 := nttStage 128 1 f
  set s64 := nttStage 64 s128.2 s128.1
  set s32 := nttStage 32 s64.2 s64.1
  set s16 := nttStage 16 s32.2 s32.1
  set s8 := nttStage 8 s16.2 s16.1
  set s4 := nttStage 4 s8.2 s8.1
  have hs128 : s128.1.size = 256 := nttStage_size 128 1 f hsz (by decide) (by decide)
  have hs64 : s64.1.size = 256 := nttStage_size 64 s128.2 s128.1 hs128 (by decide) (by decide)
  have hs32 : s32.1.size = 256 := nttStage_size 32 s64.2 s64.1 hs64 (by decide) (by decide)
  have hs16 : s16.1.size = 256 := nttStage_size 16 s32.2 s32.1 hs32 (by decide) (by decide)
  have hs8 : s8.1.size = 256 := nttStage_size 8 s16.2 s16.1 hs16 (by decide) (by decide)
  have hs4 : s4.1.size = 256 := nttStage_size 4 s8.2 s8.1 hs8 (by decide) (by decide)
  have hs2 : (nttStage 2 s4.2 s4.1).1.size = 256 :=
    nttStage_size 2 s4.2 s4.1 hs4 (by decide) (by decide)
  refine ⟨hs2, fun idx hidx => ?_⟩
  rw [nttStage_eq_butterfly_local 2 s4.2 s4.1]
  dsimp only
  rw [butterflyStage_getD _ 0 hs4 (by decide) (by decide) hidx]
  dsimp only
  split <;> exact Nat.mod_lt _ (by decide)

theorem sampleVecCbd2_polyNtt_lt (sigma : List (BitVec 8)) (ds i : Nat) (hi : i < 3) :
    ∀ idx < 256, (((sampleVecCbd2 3 sigma ds).map polyNtt).getD i zeroPoly).getD idx 0 < mlkemQ := by
  intro idx hidx
  have hsz_vec : (sampleVecCbd2 3 sigma ds).size = 3 := by simp [sampleVecCbd2]
  have hget : ((sampleVecCbd2 3 sigma ds).map polyNtt).getD i zeroPoly =
      polyNtt ((sampleVecCbd2 3 sigma ds).getD i zeroPoly) := by
    simp [Array.getD, hsz_vec, hi]
  have hsz_cbd : ((sampleVecCbd2 3 sigma ds).getD i zeroPoly).size = 256 := by
    simp [sampleVecCbd2, samplePolyCbd2, Array.getD, hi]
  rw [hget]
  exact (polyNtt_size_and_lt hsz_cbd).2 idx hidx

/-! ## 3. Signed-Bounded NEON `serialize_12` Pipeline (`ser12VecPipe`, `ser12Signed_eq_slice`) -/

/-- Exact AdvSIMD 1-vector `serialize_12` pipeline (`cmlt #0`, `and`, `add`, `trn1/2`, `sli`). -/
@[expose] def ser12VecPipe (v : BitVec 128) : BitVec 128 :=
  let c := simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v
  let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 12
  simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 24

/-- `24` bytes stored by one `serialize_12` loop iteration on vector pair `(v0, v1)`. -/
@[expose] def ser12PairBytes (v0 v1 : BitVec 128) : List (BitVec 8) :=
  let m0 := ser12VecPipe v0
  let m0Hi := simdExt16b m0 m0 8
  let m1 := ser12VecPipe v1
  let m1Hi := simdExt16b m1 m1 8
  leBytes32 (m0.truncate 32) ++ leBytes16 (lane16 m0 2) ++
    leBytes32 (m0Hi.truncate 32) ++ leBytes16 (lane16 m0Hi 2) ++
    leBytes32 (m1.truncate 32) ++ leBytes16 (lane16 m1 2) ++
    leBytes32 (m1Hi.truncate 32) ++ leBytes16 (lane16 m1Hi 2)

theorem ser12PairBytes_length (v0 v1 : BitVec 128) :
    (ser12PairBytes v0 v1).length = 24 := by
  simp [ser12PairBytes]

theorem ser12VecPipe_of_parts (v q0 s p : BitVec 128)
    (hq0 : dup8x16 0x0d01#16 = q0) (hs : simdAdd8h (simdCmltZero8h v &&& q0) v = s)
    (hp : simdSli4s (simdTrn1_8h s s) (simdTrn2_8h s s) 12 = p) :
    simdSli2d (simdTrn1_4s p p) (simdTrn2_4s p p) 24 = ser12VecPipe v := by
  cases hq0; cases hs; cases hp; rfl

private theorem truncate32_eq_lane64_0_truncate32 (u : BitVec 128) :
    u.truncate 32 = (lane64 u 0).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane64, BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

theorem ser12VecPipe_signed_eq_mix (v : BitVec 128)
    (hbnd : ∀ j : Fin 8, -3329 ≤ (lane16 v j).toInt ∧ (lane16 v j).toInt < 3329) :
    ser12VecPipe v = neonSerialize12Mix (pack8x16 fun j => toUnsignedRep16 (lane16 v j)) := by
  have hc : simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v =
      pack8x16 (fun j => toUnsignedRep16 (lane16 v j)) := by
    apply ext_lane16; intro j
    rw [lane16_simdAdd8h, lane16_and, lane16_dup8x16, lane16_pack8x16, BitVec.add_comm]
    exact lane16_toUnsignedRep_cmlt v j
  unfold ser12VecPipe
  dsimp only
  rw [hc]
  apply neonSerialize12Mix_unmasked
  intro j
  rw [lane16_pack8x16]
  have hlt := (toUnsignedRep16_spec (hbnd j).1 (hbnd j).2).2.1
  omega

/-- One 24-byte (`16`-coefficient) iteration of NEON `serialize_12` on a signed `Poly16` `p16`
    with `PolyBounded16 B p16` (`B < 3329`), `PolyRepresents p16 f`, and canonical `f` (`< 3329`)
    equals the `c`-th 24-byte slice of `byteEncode 12 f`. -/
theorem ser12Signed_eq_slice {p16 : Poly16} {f : Poly} {B : Int}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ) {c : Nat} (hc : c < 16) :
    ser12PairBytes (PolyVec128 p16 ⟨2 * c, by omega⟩) (PolyVec128 p16 ⟨2 * c + 1, by omega⟩) =
      AtomSep.Pure.readSlice (byteEncode 12 f) (24 * c) 24 := by
  unfold ser12PairBytes
  dsimp only
  set v0 := PolyVec128 p16 ⟨2 * c, by omega⟩
  set v1 := PolyVec128 p16 ⟨2 * c + 1, by omega⟩
  have hbnd0 : ∀ j : Fin 8, -3329 ≤ (lane16 v0 j).toInt ∧ (lane16 v0 j).toInt < 3329 := by
    intro j
    dsimp only [v0]
    rw [lane16_polyVec128]
    dsimp only
    have h := hb.2 (8 * (2 * c) + j.val) (by omega)
    omega
  have hbnd1 : ∀ j : Fin 8, -3329 ≤ (lane16 v1 j).toInt ∧ (lane16 v1 j).toInt < 3329 := by
    intro j
    dsimp only [v1]
    rw [lane16_polyVec128]
    dsimp only
    have h := hb.2 (8 * (2 * c + 1) + j.val) (by omega)
    omega
  set u0 := pack8x16 (fun j => toUnsignedRep16 (lane16 v0 j))
  set u1 := pack8x16 (fun j => toUnsignedRep16 (lane16 v1 j))
  rw [ser12VecPipe_signed_eq_mix v0 hbnd0, ser12VecPipe_signed_eq_mix v1 hbnd1,
      truncate32_eq_lane64_0_truncate32, truncate32_eq_lane64_0_truncate32,
      truncate32_eq_lane64_0_truncate32, truncate32_eq_lane64_0_truncate32]
  have h32 : ∀ w : BitVec 32, leBytes32 w = unpack32 w := fun _ => rfl
  have h16 : ∀ w : BitVec 16, leBytes16 w = unpack16 w := fun _ => rfl
  simp only [h32, h16, List.append_assoc]
  have hlhs : (let m := neonSerialize12Mix u0; let mHi := simdExt16b m m 8;
      unpack32 ((lane64 m 0).truncate 32) ++ (unpack16 (lane16 m 2) ++
      (unpack32 ((lane64 mHi 0).truncate 32) ++ (unpack16 (lane16 mHi 2) ++
      (let m1 := neonSerialize12Mix u1; let m1Hi := simdExt16b m1 m1 8;
       unpack32 ((lane64 m1 0).truncate 32) ++ (unpack16 (lane16 m1 2) ++
       (unpack32 ((lane64 m1Hi 0).truncate 32) ++ unpack16 (lane16 m1Hi 2)))))))) =
      neonSerialize12Bytes u0 u1 := by
    simp [neonSerialize12Bytes, neonSerialize12Half, List.append_assoc]
  rw [hlhs, neonSerialize12Bytes_eq u0 u1]
  unfold AtomSep.Pure.readSlice
  rw [show 24 * c = 2 * 12 * c by omega, show (24 : Nat) = 2 * 12 from rfl,
      byteEncode_chunk_slice_eq 12 (by decide) f c hc]
  unfold byteEncodeChunkVec byteEncodeChunk
  congr 2; funext ⟨idx, hidx⟩
  have htoBv : ∀ (m : Nat) (hm : m < 256),
      toUnsignedRep16 (p16.getD m 0#16) = BitVec.ofNat 16 (f.getD m 0) := by
    intro m hm
    have hbm := hb.2 m hm
    have hrm := hr.2 m hm
    have hcm := hcanon m hm
    have hspec := (toUnsignedRep16_spec (by omega : -3329 ≤ (p16.getD m 0#16).toInt)
      (by omega : (p16.getD m 0#16).toInt < 3329)).1
    have hq_nat : mlkemQ = 3329 := rfl
    rw [hq_nat] at hcm
    have hmod : (f.getD m 0 : Int) % 3329 = (f.getD m 0 : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [hspec, hrm, hmod, Int.toNat_natCast, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega : f.getD m 0 < 2 ^ 16)).symm
  by_cases hj8 : idx / 12 < 8
  · simp only [hj8, ↓reduceDIte, u0, lane16_pack8x16, v0, lane16_polyVec128,
      show 8 * (2 * c) + idx / 12 = 16 * c + idx / 12 by omega,
      htoBv (16 * c + idx / 12) (by omega)]
  · have hj2 : idx / 12 - 8 < 8 := by omega
    simp only [hj8, hj2, ↓reduceDIte, u1, lane16_pack8x16, v1, lane16_polyVec128,
      show 8 * (2 * c + 1) + (idx / 12 - 8) = 16 * c + idx / 12 by omega,
      htoBv (16 * c + idx / 12) (by omega)]

/-! ## 4. `24`-Byte Store Splitting & `384`-Byte `byteEncode 12` Assembly -/

theorem reaches_split_ptsTo24 {onExit : ProcessOutcome → Prop} {pc dst : BitVec 64}
    {bs : List (BitVec 8)} {P : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = 24)
    (h : Reaches onExit pc
      ((ptsToUninit dst 4 ∗ ptsToUninit (dst + 4#64) 2 ∗ ptsToUninit (dst + 6#64) 4 ∗
        ptsToUninit (dst + 10#64) 2 ∗ ptsToUninit (dst + 12#64) 4 ∗ ptsToUninit (dst + 16#64) 2 ∗
        ptsToUninit (dst + 18#64) 4 ∗ ptsToUninit (dst + 22#64) 2) ∗ P) post) :
    Reaches onExit pc (ptsTo dst .full bs ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full dst bs
  rw [hlen, show (24 : Nat) = 4 + (2 + (4 + (2 + (4 + (2 + (4 + 2)))))) from rfl] at hu
  repeat rw [ptsToUninit_add (by decide)] at hu
  simp only [BitVec.add_assoc] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

theorem merge_ptsTo24_ser12 (dst : BitVec 64)
    (w0 w6 w12 w18 : BitVec 32) (h4 h10 h16 h22 : BitVec 16) :
    (ptsTo dst .full (leBytes32 w0) ∗ ptsTo (dst + 4#64) .full (leBytes16 h4) ∗
     ptsTo (dst + 6#64) .full (leBytes32 w6) ∗ ptsTo (dst + 10#64) .full (leBytes16 h10) ∗
     ptsTo (dst + 12#64) .full (leBytes32 w12) ∗ ptsTo (dst + 16#64) .full (leBytes16 h16) ∗
     ptsTo (dst + 18#64) .full (leBytes32 w18) ∗ ptsTo (dst + 22#64) .full (leBytes16 h22)) =
    ptsTo dst .full
      (leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
       leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22) := by
  have hl32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have hl16 : ∀ h : BitVec 16, (leBytes16 h).length = 2 := fun _ => rfl
  simp only [List.append_assoc]; repeat rw [ptsTo_append (by simp [hl32, hl16])]
  simp only [hl32, hl16, BitVec.add_assoc]; rfl

/-- Recursive `16`-chunk `24`-byte buffer tail starting at `dst + 24 * c`. -/
@[expose] def ser12OutSlicesFrom (dst : BitVec 64) (bs : List (BitVec 8)) (c : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (dst + BitVec.ofNat 64 (24 * c)) .full (AtomSep.Pure.readSlice bs (24 * c) 24) ∗
      ser12OutSlicesFrom dst bs (c + 1) n

theorem ptsTo_384_to_ser12OutSlicesFrom (dst : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 384) :
    ptsTo dst .full bs = ser12OutSlicesFrom dst bs 0 16 := by
  have hgen : ∀ (c n : Nat), c + n = 16 →
      ptsTo (dst + BitVec.ofNat 64 (24 * c)) .full (bs.drop (24 * c)) =
        ser12OutSlicesFrom dst bs c n := by
    intro c n hcn
    induction n generalizing c with
    | zero =>
      have hc16 : c = 16 := by omega
      subst hc16
      have hdrop : bs.drop 384 = [] := List.drop_eq_nil_of_le (by omega)
      simp [ser12OutSlicesFrom, hdrop]
    | succ m ih =>
      dsimp only [ser12OutSlicesFrom]
      have hsplit : bs.drop (24 * c) =
          AtomSep.Pure.readSlice bs (24 * c) 24 ++ bs.drop (24 * (c + 1)) := by
        unfold AtomSep.Pure.readSlice
        rw [show 24 * (c + 1) = 24 * c + 24 by omega, ← List.drop_drop, List.take_append_drop]
      have hsl_len : (AtomSep.Pure.readSlice bs (24 * c) 24).length = 24 := by
        simp [AtomSep.Pure.readSlice, hlen]; omega
      have hrem_len : (bs.drop (24 * (c + 1))).length = 24 * m := by
        simp [hlen]; omega
      rw [hsplit, ptsTo_append (by rw [hsl_len, hrem_len]; omega), hsl_len]
      have hadd : (dst + BitVec.ofNat 64 (24 * c)) + 24#64 =
          dst + BitVec.ofNat 64 (24 * (c + 1)) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add, show 24 * c + 24 = 24 * (c + 1) by omega]
      rw [hadd, ih (c + 1) (by omega)]
  have h0 := hgen 0 16 rfl
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] at h0
  exact h0

theorem ser12ZeroSlices_init (dst : BitVec 64) :
    ptsTo dst .full (List.replicate 384 0#8) =
      ser12OutSlicesFrom dst (List.replicate 384 0#8) 0 16 :=
  ptsTo_384_to_ser12OutSlicesFrom dst _ (List.length_replicate)

theorem ser12ZeroSlice_eq (c : Nat) (hc : c < 16) :
    AtomSep.Pure.readSlice (List.replicate 384 0#8) (24 * c) 24 = List.replicate 24 0#8 := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_replicate, List.take_replicate]
  congr 1
  omega

theorem ser12OutSlices_merge_byteEncode (dst : BitVec 64) (f : Poly) :
    ser12OutSlicesFrom dst (byteEncode 12 f) 0 16 =
      ptsTo dst .full (byteEncode 12 f) :=
  (ptsTo_384_to_ser12OutSlicesFrom dst (byteEncode 12 f) (byteEncode_length 12 f)).symm

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
