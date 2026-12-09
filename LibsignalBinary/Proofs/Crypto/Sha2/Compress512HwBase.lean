/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv

/-!
# `.rodata` K64 Slices & AdvSIMD Bridges for `aarch64_sha3::compress` (`Compress512HwBase`)

Extracts `K64` round-constant pairs from `sha2_cst16_off100Atom .. sha2_cst16_off170Atom` and
`lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom`, and bridges `ProofLib` AdvSIMD evaluators to
`CryptoSha512.Armv8.Defs`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase

open Arm64
open AtomSep (
  SepProp SepPersistent SimdRegs ptsTo Entails
  sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.Pure (simdAdd64 simdExt lane8 lane64 eq_of_lane64_eq)
open AtomSep.ObjLink (
  LinkPlacement RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice
)
open LibsignalBinary.Generated.Crypto (
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
  sha2_cst16_off100Atom sha2_cst16_off110Atom sha2_cst16_off120Atom sha2_cst16_off130Atom
  sha2_cst16_off140Atom sha2_cst16_off150Atom sha2_cst16_off160Atom sha2_cst16_off170Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv (
  length_u128ToBytesLE getElem_u128ToBytesLE u128ToBytesLE_bytesToU128LE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs (
  simdRev64 simdAdd2D simdExt8 sha512H sha512KPair
)

/-! ## 1. `ProofLib` AdvSIMD ↔ `CryptoSha512.Armv8.Defs` Pure Bridges -/

theorem leBytes128_eq_u128ToBytesLE (v : BitVec 128) :
    Arm64.leBytes128 v = u128ToBytesLE v := by
  apply List.ext_getElem
  · simp [Arm64.leBytes128, length_u128ToBytesLE]
  · intro i h1 h2
    have hi : i < 16 := by simpa [length_u128ToBytesLE] using h2
    have hl : (Arm64.leBytes128 v)[i]'h1 = (Arm64.leBytes128 v).getD i 0#8 := by
      simp [List.getD, List.getElem?_eq_getElem h1]
    rw [hl, AtomSep.Pure.getD_leBytes128 v i, getElem_u128ToBytesLE v i hi]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane8 v i k hk, BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]; congr 1; omega

theorem word128OfBytesLE_eq_bytesToU128LE {bs : List (BitVec 8)} (h : bs.length = 16) :
    Arm64.word128OfBytesLE bs 0 = bytesToU128LE bs := by
  have h1 : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) =
      Arm64.leBytes128 (bytesToU128LE bs) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_zero, List.take_of_length_le (by omega),
        leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE h]
  simpa using congrArg (fun xs => Arm64.word128OfBytesLE xs 0) h1

private theorem extractLsb'_0_64_eq (v : BitVec 128) : v.extractLsb' 0 64 = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]; simp [hk]

private theorem extractLsb'_64_64_eq (v : BitVec 128) :
    v.extractLsb' 64 64 = (v >>> 64).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

@[simp] theorem simdAdd64_eq_simdAdd2D (x y : BitVec 128) :
    simdAdd64 x y = simdAdd2D x y := by
  dsimp only [simdAdd64, AtomSep.Pure.simdMap2_64, AtomSep.Pure.ofFn64, AtomSep.Pure.lane64, simdAdd2D]
  rw [extractLsb'_0_64_eq x, extractLsb'_0_64_eq y,
      extractLsb'_64_64_eq x, extractLsb'_64_64_eq y]
  simp

private theorem mask64_128_lsb : ∀ k ∈ List.range 64,
    (0xffffffffffffffff#128).getLsbD k = true := by decide

@[simp] theorem zipSimdLanes_add64_eq_simdAdd2D (x y : BitVec 128) :
    Arm64.zipSimdLanes true 64 x y (fun a b => a + b) = simdAdd2D x y := by
  rw [AtomSep.zipSimdLanes_true_64]
  apply eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_foldl_range 2 _ hi, ← simdAdd64_eq_simdAdd2D,
      AtomSep.Pure.lane64_simdAdd64 x y hi]
  simp only [hi, ↓reduceIte]
  have hset64 : ∀ a b : BitVec 128, (a + b).setWidth 64 = a.setWidth 64 + b.setWidth 64 := by
    intro a b; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 128)), Nat.add_mod]
  rw [hset64]
  have hm : ∀ v : BitVec 128,
      ((v >>> (i * 64)) &&& 0xffffffffffffffff#128).setWidth 64 = lane64 v i := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h64 := mask64_128_lsb k (List.mem_range.mpr hk)
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, AtomSep.Pure.getLsbD_lane64 v i k hk,
        BitVec.getLsbD_ushiftRight]
    simp [hk, h64]
  rw [hm x, hm y]

theorem simdAdd2D_comm (x y : BitVec 128) : simdAdd2D x y = simdAdd2D y x := by
  simp only [simdAdd2D, BitVec.add_comm]

theorem simdAdd2D_kPair_left (p : Nat) (x : BitVec 128) :
    simdAdd2D (sha512KPair p) x = simdAdd2D x (sha512KPair p) := simdAdd2D_comm _ _

theorem simdAdd2D_sha512H_left (a b c d : BitVec 128) :
    simdAdd2D (sha512H a b c) d = simdAdd2D d (sha512H a b c) := simdAdd2D_comm _ _

theorem simdAdd2D_simdExt8_right (x u v : BitVec 128) :
    simdAdd2D x (simdExt8 u v) = simdAdd2D (simdExt8 u v) x := simdAdd2D_comm _ _

@[simp] theorem simdExt_8_eq_simdExt8 (u v : BitVec 128) :
    simdExt u v 8 = simdExt8 u v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [simdExt, simdExt8, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64, show 64 + i < 128 by omega]
  · simp [h64, show ¬(64 + i < 128) by omega, show 64 + i - 128 = i - 64 by omega,
          show i - 64 < 64 by omega]

@[simp] theorem setWidth128_append_shr64_eq_simdExt8 (vm vn : BitVec 128) :
    BitVec.setWidth 128 ((vm ++ vn) >>> 64) = simdExt8 vn vm := simdExt_8_eq_simdExt8 vn vm

@[simp] theorem truncate128_append_shr64_eq_simdExt8 (vm vn : BitVec 128) :
    BitVec.truncate 128 ((vm ++ vn) >>> 64) = simdExt8 vn vm := simdExt_8_eq_simdExt8 vn vm

private theorem mask8_64_low : ∀ r ∈ List.range 64,
    (255#64).getLsbD r = decide (r < 8) := by decide

private theorem mask8_64_lsb (r : Nat) : (255#64).getLsbD r = decide (r < 8) := by
  by_cases hr : r < 64
  · exact mask8_64_low r (List.mem_range.mpr hr)
  · rw [BitVec.getLsbD_of_ge _ r (by omega)]; simp [show ¬(r < 8) by omega]

private theorem revDword8_simp_eq_rev64 (d : BitVec 64) :
    ((((((((d &&& 255#64) <<< 56) ||| ((d >>> 8 &&& 255#64) <<< 48)) |||
      ((d >>> 16 &&& 255#64) <<< 40)) ||| ((d >>> 24 &&& 255#64) <<< 32)) |||
      ((d >>> 32 &&& 255#64) <<< 24)) ||| ((d >>> 40 &&& 255#64) <<< 16)) |||
      ((d >>> 48 &&& 255#64) <<< 8)) ||| (d >>> 56 &&& 255#64) = Arm64.rev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Arm64.rev64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    mask8_64_lsb, hk, decide_true, Bool.true_and]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h8 : k < 8
  · simp [h8, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega,
      show k < 40 by omega, show k < 48 by omega, show k < 56 by omega]
  · by_cases h16 : k < 16
    · simp [h8, h16, show k - 8 < 8 by omega, show k < 24 by omega, show k < 32 by omega,
        show k < 40 by omega, show k < 48 by omega, show k < 56 by omega]
    · by_cases h24 : k < 24
      · simp [h8, h16, h24, show ¬(k - 8 < 8) by omega, show k - 16 < 8 by omega,
          show k < 32 by omega, show k < 40 by omega, show k < 48 by omega, show k < 56 by omega]
      · by_cases h32 : k < 32
        · simp [h8, h16, h24, h32, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show k - 24 < 8 by omega, show k < 40 by omega, show k < 48 by omega, show k < 56 by omega]
        · by_cases h40 : k < 40
          · simp [h8, h16, h24, h32, h40, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
              show ¬(k - 24 < 8) by omega, show k - 32 < 8 by omega, show k < 48 by omega,
              show k < 56 by omega]
          · by_cases h48 : k < 48
            · simp [h8, h16, h24, h32, h40, h48, show ¬(k - 8 < 8) by omega,
                show ¬(k - 16 < 8) by omega, show ¬(k - 24 < 8) by omega,
                show ¬(k - 32 < 8) by omega, show k - 40 < 8 by omega, show k < 56 by omega]
            · by_cases h56 : k < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬(k - 8 < 8) by omega,
                  show ¬(k - 16 < 8) by omega, show ¬(k - 24 < 8) by omega,
                  show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega, show k - 48 < 8 by omega]
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬(k - 8 < 8) by omega,
                  show ¬(k - 16 < 8) by omega, show ¬(k - 24 < 8) by omega,
                  show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
                  show ¬(k - 48 < 8) by omega, show k - 56 < 8 by omega]

theorem legacyRange8_size :
    Std.Legacy.Range.size { start := 0, stop := 8, step := 1, step_pos := Nat.zero_lt_one } = 8 := rfl

theorem forIn_range8_rev64_eq_rev64 (d : BitVec 64) :
    (forIn (List.range' 0 8 1) 0#64 fun (i : Nat) (__s : BitVec 64) =>
      (Pure.pure (ForInStep.yield (__s ||| (d >>> (i * 8) &&& 255#64) <<< ((7 - i) * 8))) : Id _)).run =
    Arm64.rev64 d := by
  rw [← revDword8_simp_eq_rev64 d]
  simp [show List.range' 0 8 1 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]

theorem rev64_pair_truncate_eq_simdRev64 (v : BitVec 128) :
    Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.truncate 64) = simdRev64 v := by
  dsimp only [simdRev64, BitVec.truncate]; rw [← extractLsb'_0_64_eq v]

theorem rev64_pair_setWidth_eq_simdRev64 (v : BitVec 128) :
    Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.setWidth 64) = simdRev64 v := by
  dsimp only [simdRev64]; rw [← extractLsb'_0_64_eq v]

/-! ## 2. `.rodata` K64 Constants (`sha2_cst16_off100..170` & `lanon` Slices) -/

/-- Persistent `.rodata` context for the 8 initial K-pair constants (`K64[0..15]`). -/
@[expose] def Sha512Cst16Ctx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded sha2_cst16_off100Atom pl ∗ RODataAtomLoaded sha2_cst16_off110Atom pl ∗
  RODataAtomLoaded sha2_cst16_off120Atom pl ∗ RODataAtomLoaded sha2_cst16_off130Atom pl ∗
  RODataAtomLoaded sha2_cst16_off140Atom pl ∗ RODataAtomLoaded sha2_cst16_off150Atom pl ∗
  RODataAtomLoaded sha2_cst16_off160Atom pl ∗ RODataAtomLoaded sha2_cst16_off170Atom pl

/-- Spatial `.discarded` 16-byte `ptsTo` facts for the 8 initial K-pair constants (`K64[0..15]`). -/
@[expose] def Sha512Cst16PtsTo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr sha2_cst16_off100Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 0)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off110Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 1)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off120Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 2)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off130Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 3)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off140Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 4)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off150Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 5)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off160Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 6)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off170Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 7))

private theorem cst16_0_eq : sha2_cst16_off100Atom.bytes = Arm64.leBytes128 (sha512KPair 0) := by decide
private theorem cst16_1_eq : sha2_cst16_off110Atom.bytes = Arm64.leBytes128 (sha512KPair 1) := by decide
private theorem cst16_2_eq : sha2_cst16_off120Atom.bytes = Arm64.leBytes128 (sha512KPair 2) := by decide
private theorem cst16_3_eq : sha2_cst16_off130Atom.bytes = Arm64.leBytes128 (sha512KPair 3) := by decide
private theorem cst16_4_eq : sha2_cst16_off140Atom.bytes = Arm64.leBytes128 (sha512KPair 4) := by decide
private theorem cst16_5_eq : sha2_cst16_off150Atom.bytes = Arm64.leBytes128 (sha512KPair 5) := by decide
private theorem cst16_6_eq : sha2_cst16_off160Atom.bytes = Arm64.leBytes128 (sha512KPair 6) := by decide
private theorem cst16_7_eq : sha2_cst16_off170Atom.bytes = Arm64.leBytes128 (sha512KPair 7) := by decide

theorem sha512Cst16Ctx_ptsTo (pl : LinkPlacement) :
    Sha512Cst16Ctx pl ⊢ Sha512Cst16PtsTo pl := by
  unfold Sha512Cst16Ctx Sha512Cst16PtsTo
  have h0 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off100Atom) (pl := pl)
  have h1 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off110Atom) (pl := pl)
  have h2 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off120Atom) (pl := pl)
  have h3 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off130Atom) (pl := pl)
  have h4 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off140Atom) (pl := pl)
  have h5 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off150Atom) (pl := pl)
  have h6 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off160Atom) (pl := pl)
  have h7 := roDataAtomLoaded_noRelocs (atom := sha2_cst16_off170Atom) (pl := pl)
  rw [cst16_0_eq] at h0; rw [cst16_1_eq] at h1; rw [cst16_2_eq] at h2; rw [cst16_3_eq] at h3
  rw [cst16_4_eq] at h4; rw [cst16_5_eq] at h5; rw [cst16_6_eq] at h6; rw [cst16_7_eq] at h7
  exact sepConj_mono_left _ h0 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h1 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h2 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h3 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h4 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h5 |>.trans (sepConj_mono_right _ (
    sepConj_mono_left _ h6 |>.trans (sepConj_mono_right _ h7)))))))))))))

/-- Four 32-byte `.discarded` `K64` pair-of-pair slices for inner-loop iteration `iter` at `kPtr`. -/
@[expose] def Sha512IterKAt (kPtr : BitVec 64) (iter : Nat) : SepProp :=
  let base := 8 * (iter + 1)
  ptsTo kPtr .discarded
    (Arm64.leBytes128 (sha512KPair (base + 0)) ++ Arm64.leBytes128 (sha512KPair (base + 1))) ∗
  ptsTo (kPtr + 32#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 2)) ++ Arm64.leBytes128 (sha512KPair (base + 3))) ∗
  ptsTo (kPtr + 64#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 4)) ++ Arm64.leBytes128 (sha512KPair (base + 5))) ∗
  ptsTo (kPtr + 96#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 6)) ++ Arm64.leBytes128 (sha512KPair (base + 7)))

/-- All four inner-loop `K64[16..79]` slices rooted at `lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom`. -/
@[expose] def Sha512AllIterK (pl : LinkPlacement) : SepProp :=
  let base := pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id
  Sha512IterKAt (base + 128#64) 0 ∗ Sha512IterKAt (base + 256#64) 1 ∗
  Sha512IterKAt (base + 384#64) 2 ∗ Sha512IterKAt (base + 512#64) 3

private abbrev kPair32Bytes (p : Nat) : List (BitVec 8) :=
  Arm64.leBytes128 (sha512KPair p) ++ Arm64.leBytes128 (sha512KPair (p + 1))

set_option maxRecDepth 4096 in
private theorem lanon_bytes_len :
    lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.bytes.length =
      lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.size := by decide

set_option maxRecDepth 4096 in
private theorem lanon_all_slices_ok : ∀ m ∈ List.range 16,
    (lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.bytes.drop (128 + 32 * m)).take 32 =
      kPair32Bytes (8 + 2 * m) := by decide

private theorem roData_lanon_slice32 (pl : LinkPlacement) (m : Nat) (hm : m < 16) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢
      ptsTo (pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id +
        BitVec.ofNat 64 (128 + 32 * m)) .discarded (kPair32Bytes (8 + 2 * m)) := by
  have hs := roDataAtomLoaded_extract_slice
    (atom := lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom) (pl := pl)
    (off := 128 + 32 * m) (len := 32)
    (by change 128 + 32 * m + 32 ≤ 640; omega) rfl lanon_bytes_len
  rwa [lanon_all_slices_ok m (List.mem_range.mpr hm)] at hs

private theorem pers_pair {P Q1 Q2 : SepProp} [SepPersistent P] (f1 : P ⊢ Q1) (f2 : P ⊢ Q2) :
    P ⊢ Q1 ∗ Q2 :=
  Entails.trans (Entails.of_eq (pers_dup P))
    (Entails.trans (sepConj_mono_left _ f1) (sepConj_mono_right _ f2))

private theorem roData_lanon_iterK (pl : LinkPlacement) (iter : Nat) (hiter : iter < 4) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢
      Sha512IterKAt
        (pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id +
          BitVec.ofNat 64 (128 + 128 * iter)) iter := by
  unfold Sha512IterKAt
  have h0 := roData_lanon_slice32 pl (4 * iter + 0) (by omega)
  have h1 := roData_lanon_slice32 pl (4 * iter + 1) (by omega)
  have h2 := roData_lanon_slice32 pl (4 * iter + 2) (by omega)
  have h3 := roData_lanon_slice32 pl (4 * iter + 3) (by omega)
  dsimp only [kPair32Bytes] at h0 h1 h2 h3
  rw [show 128 + 32 * (4 * iter + 0) = 128 + 128 * iter by omega,
      show 8 + 2 * (4 * iter + 0) = 8 * (iter + 1) + 0 by omega,
      show 8 * (iter + 1) + 0 + 1 = 8 * (iter + 1) + 1 by omega] at h0
  rw [show 128 + 32 * (4 * iter + 1) = (128 + 128 * iter) + 32 by omega, ← AtomSep.atomAddr_add_off_add,
      show 8 + 2 * (4 * iter + 1) = 8 * (iter + 1) + 2 by omega,
      show 8 * (iter + 1) + 2 + 1 = 8 * (iter + 1) + 3 by omega] at h1
  rw [show 128 + 32 * (4 * iter + 2) = (128 + 128 * iter) + 64 by omega, ← AtomSep.atomAddr_add_off_add,
      show 8 + 2 * (4 * iter + 2) = 8 * (iter + 1) + 4 by omega,
      show 8 * (iter + 1) + 4 + 1 = 8 * (iter + 1) + 5 by omega] at h2
  rw [show 128 + 32 * (4 * iter + 3) = (128 + 128 * iter) + 96 by omega, ← AtomSep.atomAddr_add_off_add,
      show 8 + 2 * (4 * iter + 3) = 8 * (iter + 1) + 6 by omega,
      show 8 * (iter + 1) + 6 + 1 = 8 * (iter + 1) + 7 by omega] at h3
  exact pers_pair h0 (pers_pair h1 (pers_pair h2 h3))

theorem roData_lanon_allIterK (pl : LinkPlacement) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢ Sha512AllIterK pl :=
  pers_pair (roData_lanon_iterK pl 0 (by decide))
    (pers_pair (roData_lanon_iterK pl 1 (by decide))
      (pers_pair (roData_lanon_iterK pl 2 (by decide)) (roData_lanon_iterK pl 3 (by decide))))

/-- Set working state `(ab, cd, ef, gh)` in `v28, v29, v31, v30` and schedule `s` in `v20..v27`. -/
@[expose] def setSha512WorkSimd (sm : SimdRegs) (ab cd ef gh : BitVec 128)
    (s : Vector (BitVec 128) 8) : SimdRegs :=
  { sm with
    v20 := s[0], v21 := s[1], v22 := s[2], v23 := s[3],
    v24 := s[4], v25 := s[5], v26 := s[6], v27 := s[7],
    v28 := ab, v29 := cd, v30 := gh, v31 := ef }

/-- Load `K64[0..15]` into `v4..v7, v16..v19`. -/
@[expose] def setKPairConsts (sm : SimdRegs) : SimdRegs :=
  { sm with
    v4 := sha512KPair 0, v5 := sha512KPair 1, v6 := sha512KPair 2, v7 := sha512KPair 3,
    v16 := sha512KPair 4, v17 := sha512KPair 5, v18 := sha512KPair 6, v19 := sha512KPair 7 }

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
