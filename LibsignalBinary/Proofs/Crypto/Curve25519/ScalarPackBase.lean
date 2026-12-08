/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Shared `.rodata`, AdvSIMD NEON Packing, & Byte-Unpacking Helpers (`ScalarPackBase`)

Shared foundation for `ScalarReduce` (`Scalar::reduce`, `Scalar::from_bytes_mod_order`,
`Scalar::from_bytes_mod_order_wide`) and `Scalar` (`Add`, `Mul`) in `LibsignalBinary`:
1. Persistent `RODataAtomLoaded` extractors (`with_roData_u128`, `with_roData_scalar52`).
2. `lane64` / `uzp1` tree lemmas (`uzp1_tree_leBytes128`) collapsing all four 13-vector
   `ushl` + `uzp1` NEON packing networks directly to `natToLeBytes 32 (scalar52Val s)`.
3. 32-byte (`limbsFromBytes32`) hardware byte-unpacking bridges, `lsl`-sub Montgomery
   identities, and limbwise modular addition carry lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase

open Arm64 (mapSimdLanes zipSimdLanes getSimdLane)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Reaches Entails emp
  ptsTo ptsToU128 pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 mask52 scalar52Val scalar52Bytes
  Scalar52Bounded scalar52Val_lt_two_pow_256
  scalar52Val_testBit_of_limbs52
  bv64_and_mask52_toNat bv64_ushr52_toNat
)

/-! ## 1. Persistent `RODataAtomLoaded` Extractors -/

/-- Extract persistent `ptsTo`, alignment, and 48-bit address bounds from a relocation-free
    `RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (ctx ∗ RODataAtomLoaded atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [AtomSep.sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro)
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre hdup ?_
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left R hb)) ?_
  refine Reaches.mono_pre
    (show _ ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R)) by sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hal, hbnd⟩; exact hk hal hbnd

/-- Materialize a 16-byte `.rodata.cst16` atom directly as `ptsToU128 _ .discarded val`. -/
theorem with_roData_u128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) (val : BitVec 128) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (haln : Nat.max atom.align 1 = 16 := by rfl)
    (hsz : atom.size = 16 := by rfl)
    (hb : atom.bytes = Arm64.leBytes128 val := by decide)
    (hk : (pl.atomAddr atom.id).toNat % 16 = 0 →
      (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsToU128 (pl.atomAddr atom.id) .discarded val ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine with_roData_ptsTo atom hro hnorel hlen fun hal hbnd => ?_
  rw [haln] at hal; rw [hsz] at hbnd; rw [hb]
  exact hk hal hbnd

/-- Materialize a 40-byte `.rodata` `Scalar52` constant (`scalar52RR` or `scalar52RModL`). -/
theorem with_roData_scalar52 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) (c : Scalar52) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (haln : Nat.max atom.align 1 = 8 := by rfl)
    (hsz : atom.size = 40 := by rfl)
    (hb : atom.bytes = scalar52Bytes c := by decide)
    (hk : (pl.atomAddr atom.id).toNat % 8 = 0 →
      (pl.atomAddr atom.id).toNat + 40 ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded (scalar52Bytes c) ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine with_roData_ptsTo atom hro hnorel hlen fun hal hbnd => ?_
  rw [haln] at hal; rw [hsz] at hbnd; rw [hb]
  exact hk hal hbnd

/-! ## 2. 2×64-Bit AdvSIMD (`dup`, `fmov`, `ins`, `ushl`, `uzp1`) & 32-Byte Packing -/

@[simp] private theorem getLsbD_mask64_128 (k : Nat) :
    (0xffffffffffffffff#128).getLsbD k = decide (k < 64) := by
  by_cases hk : k < 64
  · have ht : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    simpa [hk] using ht ⟨k, hk⟩
  · by_cases hk128 : k < 128
    · have hf : ∀ j : Fin 64, (0xffffffffffffffff#128).getLsbD (64 + j.val) = false := by decide
      have hm0 : (0xffffffffffffffff#128).getLsbD k = false := by
        simpa [show 64 + (k - 64) = k by omega] using hf ⟨k - 64, by omega⟩
      simp [hk, hm0]
    · rw [BitVec.getLsbD_of_ge _ k (by omega)]; simp [hk]

@[simp] private theorem getElem_mask64_128 (k : Nat) (hk : k < 128) :
    (0xffffffffffffffff#128)[k] = decide (k < 64) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_mask64_128]

@[simp] private theorem getLsbD_append64 (hi lo : BitVec 64) (k : Nat) :
    (hi ++ lo : BitVec 128).getLsbD k = if k < 64 then lo.getLsbD k else hi.getLsbD (k - 64) := by
  change (hi ++ lo).getLsbD k = _
  rw [BitVec.getLsbD_append]

@[simp] private theorem getElem_append64 (hi lo : BitVec 64) (k : Nat) (hk : k < 128) :
    (hi ++ lo : BitVec 128)[k] =
      if h : k < 64 then lo[k] else hi[k - 64]'(by omega) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_append64]
  by_cases h : k < 64
  · simp [h]
  · have hsub : k - 64 < 64 := by omega
    simp [h, hsub]

@[simp] private theorem getLsbD_append128 (hi lo : BitVec 128) (k : Nat) :
    (hi ++ lo : BitVec 256).getLsbD k = if k < 128 then lo.getLsbD k else hi.getLsbD (k - 128) := by
  change (hi ++ lo).getLsbD k = _
  rw [BitVec.getLsbD_append]

private theorem mask_lo128 (x y : BitVec 64) :
    (x ++ y : BitVec 128) &&& 0xffffffffffffffff#128 = y.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [hk128, hk64]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge y k (by omega)]

private theorem mask_hi128 (x y : BitVec 64) :
    ((x ++ y : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · have hnot : ¬(64 + k < 64) := by omega
    have h64k : 64 + k < 128 := by omega
    simp [hk128, hk64, hnot, h64k]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge x k (by omega)]

theorem lane8_even_eq_lane16 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane8 v (2 * j) = (AtomSep.Pure.lane16 v j).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane8 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane16 v j k (by omega)]
  congr 1; omega

theorem lane16_even_eq_lane32 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane16 v (2 * j) = (AtomSep.Pure.lane32 v j).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane16 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane32 v j k (by omega)]
  congr 1; omega

theorem lane32_even_eq_lane64 (v : BitVec 128) (j : Nat) :
    AtomSep.Pure.lane32 v (2 * j) = (AtomSep.Pure.lane64 v j).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane32 v (2 * j) k hk]
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  rw [AtomSep.Pure.getLsbD_lane64 v j k (by omega)]
  congr 1; omega

private theorem trunc8_trunc16_trunc32 (x : BitVec 64) :
    ((x.truncate 32).truncate 16).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

/-- A 3-level `uzp1.4s -> uzp1.8h -> uzp1.16b` tree extracts the low byte of each of the 16
    64-bit lanes across `U0 .. U7` in order. -/
theorem uzp1_tree_leBytes128 (U0 U1 U2 U3 U4 U5 U6 U7 : BitVec 128) :
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 U0 U1)
          (AtomSep.Pure.simdUzp1_32 U2 U3))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 U4 U5)
          (AtomSep.Pure.simdUzp1_32 U6 U7))) =
      [(AtomSep.Pure.lane64 U0 0).truncate 8, (AtomSep.Pure.lane64 U0 1).truncate 8,
       (AtomSep.Pure.lane64 U1 0).truncate 8, (AtomSep.Pure.lane64 U1 1).truncate 8,
       (AtomSep.Pure.lane64 U2 0).truncate 8, (AtomSep.Pure.lane64 U2 1).truncate 8,
       (AtomSep.Pure.lane64 U3 0).truncate 8, (AtomSep.Pure.lane64 U3 1).truncate 8,
       (AtomSep.Pure.lane64 U4 0).truncate 8, (AtomSep.Pure.lane64 U4 1).truncate 8,
       (AtomSep.Pure.lane64 U5 0).truncate 8, (AtomSep.Pure.lane64 U5 1).truncate 8,
       (AtomSep.Pure.lane64 U6 0).truncate 8, (AtomSep.Pure.lane64 U6 1).truncate 8,
       (AtomSep.Pure.lane64 U7 0).truncate 8, (AtomSep.Pure.lane64 U7 1).truncate 8] := by
  have hr16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [AtomSep.Pure.leBytes128_eq_lanes8, AtomSep.Pure.lanes8, hr16]
  dsimp only [List.map]
  simp (config := { decide := true }) only [AtomSep.Pure.lane8_uzp1, lane8_even_eq_lane16,
    AtomSep.Pure.lane16_uzp1, lane16_even_eq_lane32, AtomSep.Pure.lane32_uzp1,
    lane32_even_eq_lane64, ↓reduceIte, trunc8_trunc16_trunc32]

@[simp] theorem dup2d_eq_append (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 64) - 1#128)) =
      (x ++ x) := by
  dsimp only [mapSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| ((((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< (i * 64)))) 0#128 =
    x ++ x
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · have hsub : k - 64 < 64 := by omega
    simp [hk, hk64, hsub]

@[simp] theorem dup2d_eq_append_simp (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) =
      (x ++ x) :=
  dup2d_eq_append x

@[simp] theorem zext128_eq_append (x : BitVec 64) :
    x.zeroExtend 128 = (0#64 ++ x) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [hk128, hk64]
  · simp [hk128, hk64, BitVec.getLsbD_of_ge x k (by omega)]

@[simp] theorem dup2d_lane0_append (a1 a0 : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => getSimdLane (a1 ++ a0) 64 0) = (a0 ++ a0) := by
  have hg : getSimdLane (a1 ++ a0) 64 0 = (0#64 ++ a0) &&& 0xffffffffffffffff#128 := by
    unfold getSimdLane
    have hmask : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    rw [Nat.zero_mul, BitVec.ushiftRight_zero, hmask, mask_lo128 a1 a0, ← mask_lo128 0#64 a0]
  have hz : a0.zeroExtend 128 &&& 0xffffffffffffffff#128 = (0#64 ++ a0) &&& 0xffffffffffffffff#128 := by
    rw [zext128_eq_append]
  have hd := dup2d_eq_append_simp a0
  rw [hz, ← hg] at hd; exact hd

@[simp] theorem dup2d_lane1_append (a1 a0 : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => getSimdLane (a1 ++ a0) 64 1) = (a1 ++ a1) := by
  have hg : getSimdLane (a1 ++ a0) 64 1 = (0#64 ++ a1) &&& 0xffffffffffffffff#128 := by
    unfold getSimdLane
    have hmask : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    rw [Nat.one_mul, hmask, mask_hi128 a1 a0, ← mask_lo128 0#64 a1]
  have hz : a1.zeroExtend 128 &&& 0xffffffffffffffff#128 = (0#64 ++ a1) &&& 0xffffffffffffffff#128 := by
    rw [zext128_eq_append]
  have hd := dup2d_eq_append_simp a1
  rw [hz, ← hg] at hd; exact hd

@[simp] theorem ins2d_1_append (a1 a0 x : BitVec 64) :
    (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) |||
      (((0#64 ++ x : BitVec 128) &&& 0xffffffffffffffff#128) <<< 64)) = (x ++ a0) := by
  rw [mask_lo128 a1 a0, mask_lo128 0#64 x, zext128_eq_append a0, zext128_eq_append x]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [hk128, hk64]
  · have hsub : k - 64 < 64 := by omega
    simp [hk128, hk64, hsub]

@[simp] theorem ins2d_1_append_zext (a1 a0 x : BitVec 64) :
    (((a1 ++ a0 : BitVec 128) &&& 0xffffffffffffffff#128) |||
      (((x.zeroExtend 128) &&& 0xffffffffffffffff#128) <<< 64)) = (x ++ a0) := by
  rw [zext128_eq_append x]; exact ins2d_1_append a1 a0 x

@[simp] theorem zip1_2d_append (a1 a0 b1 b0 : BitVec 64) :
    AtomSep.Pure.simdZip1_64 (a1 ++ a0) (b1 ++ b0) = (b0 ++ a0) := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

@[simp] theorem ext128_8_append (b1 b0 a1 a0 : BitVec 64) :
    (((b1 ++ b0 : BitVec 128) ++ (a1 ++ a0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 =
      (b0 ++ a1) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      getLsbD_append128]
  simp only [hk, decide_true, Bool.true_and]
  by_cases hk64 : k < 64
  · have h64 : 64 + k < 128 := by omega
    have hnot : ¬(64 + k < 64) := by omega
    simp only [h64, ↓reduceIte, getLsbD_append64, hnot, hk64]
    rw [show 64 + k - 64 = k by omega]
  · have hnot128 : ¬(64 + k < 128) := by omega
    have hsub : 64 + k - 128 < 64 := by omega
    simp only [hnot128, ↓reduceIte, getLsbD_append64, hsub, hk64]
    rw [show 64 + k - 128 = k - 64 by omega]

private theorem mask64_or_shift64 (u v : BitVec 128) :
    ((u &&& 0xffffffffffffffff#128) ||| ((v &&& 0xffffffffffffffff#128) <<< 64)) =
      (v.truncate 64 ++ u.truncate 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk128 : k < 128 := hk
  by_cases hk64 : k < 64
  · simp [BitVec.truncate_eq_setWidth, hk128, hk64]
  · have hsub : k - 64 < 64 := by omega
    simp [BitVec.truncate_eq_setWidth, hk128, hk64, hsub]
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm

@[simp] theorem lane64_zipSimdLanes_64 (a1 a0 b1 b0 : BitVec 64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 2) :
    AtomSep.Pure.lane64 (zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f) i =
      if i = 0 then (f (0#64 ++ a0) (0#64 ++ b0)).truncate 64
      else (f (0#64 ++ a1) (0#64 ++ b1)).truncate 64 := by
  have hzip : zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f =
      ((f (0#64 ++ a1) (0#64 ++ b1)).truncate 64 ++ (f (0#64 ++ a0) (0#64 ++ b0)).truncate 64) := by
    unfold zipSimdLanes
    have hm128 : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := rfl
    have hr2 : List.range 2 = [0, 1] := rfl
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hm128]
    change (List.range 2).foldl (fun acc j =>
        acc ||| (((f (((a1 ++ a0) >>> (j * 64)) &&& 0xffffffffffffffff#128)
                     (((b1 ++ b0) >>> (j * 64)) &&& 0xffffffffffffffff#128)) &&&
                  0xffffffffffffffff#128) <<< (j * 64))) 0#128 = _
    rw [hr2]
    dsimp only [List.foldl]
    simp only [Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero,
      BitVec.zero_or, mask_lo128, mask_hi128, zext128_eq_append]
    exact mask64_or_shift64 _ _
  rw [hzip]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

@[simp] theorem append_zero64_ushr_trunc64 (x : BitVec 64) (sh : Nat) :
    ((0#64 ++ x : BitVec 128) >>> sh).truncate 64 = x >>> sh := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, getLsbD_append64]
  simp only [hk, decide_true, Bool.true_and]
  by_cases hlt : sh + k < 64
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, BitVec.getLsbD_of_ge x (sh + k) (by omega)]
    by_cases h128 : sh + k - 64 < 64
    · simp
    · exact BitVec.getLsbD_of_ge 0#64 _ (by omega)

/-- Canonical 32-byte list emitted by all Scalar NEON `ushl` + `uzp1` packing blocks. -/
@[expose] def scalar52PackedList (s : Scalar52) : List (BitVec 8) :=
  [s.l0.truncate 8, (s.l0 >>> 8).truncate 8, (s.l0 >>> 16).truncate 8,
   (s.l0 >>> 24).truncate 8, (s.l0 >>> 32).truncate 8, (s.l0 >>> 40).truncate 8,
   (((s.l0 >>> 48 &&& 15#64) ||| (s.l1 <<< 4))).truncate 8,
   (s.l1 >>> 4).truncate 8, (s.l1 >>> 12).truncate 8, (s.l1 >>> 20).truncate 8,
   (s.l1 >>> 28).truncate 8, (s.l1 >>> 36).truncate 8, (s.l1 >>> 44).truncate 8,
   s.l2.truncate 8, (s.l2 >>> 8).truncate 8, (s.l2 >>> 16).truncate 8,
   (s.l2 >>> 24).truncate 8, (s.l2 >>> 32).truncate 8, (s.l2 >>> 40).truncate 8,
   (((s.l2 >>> 48 &&& 15#64) ||| (s.l3 <<< 4))).truncate 8,
   (s.l3 >>> 4).truncate 8, (s.l3 >>> 12).truncate 8, (s.l3 >>> 20).truncate 8,
   (s.l3 >>> 28).truncate 8, (s.l3 >>> 36).truncate 8, (s.l3 >>> 44).truncate 8,
   s.l4.truncate 8, (s.l4 >>> 8).truncate 8, (s.l4 >>> 16).truncate 8,
   (s.l4 >>> 24).truncate 8, (s.l4 >>> 32).truncate 8, (s.l4 >>> 40).truncate 8]

private theorem getLsbD_15_64 (k : Nat) : (15#64).getLsbD k = decide (k < 4) := by
  by_cases hk4 : k < 4
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide
  · by_cases hk64 : k < 64
    · have hf : ∀ j : Fin 60, (15#64).getLsbD (4 + j.val) = false := by decide
      have hm0 : (15#64).getLsbD k = false := by
        simpa [show 4 + (k - 4) = k by omega] using hf ⟨k - 4, by omega⟩
      simp [hk4, hm0]
    · rw [BitVec.getLsbD_of_ge _ k (by omega)]; simp [hk4]

theorem seam_unmasked_eq {x y : BitVec 64} (hx : x.toNat < 2 ^ 52) :
    (((x >>> 48) ||| (y <<< 4))).truncate 8 =
      (((x >>> 48 &&& 15#64) ||| (y <<< 4))).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hb, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_15_64]
  by_cases hb4 : b < 4
  · simp [hb4]
  · have htop : (x >>> 48).getLsbD b = false := by
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb4, htop]

theorem ubfx_48_4_norm (x : BitVec 64) :
    (x >>> 48 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) = (x >>> 48 &&& 15#64) := rfl

private theorem pack_limb_byte_eq (x : BitVec 64) (sh idx n : Nat)
    (hbits : ∀ b < 8, n.testBit (8 * idx + b) = x.getLsbD (sh + b)) :
    (x >>> sh).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ idx) % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, show (256 : Nat) = 2 ^ 8 by decide,
    Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [Nat.add_comm b (8 * idx)]
  exact (hbits b hb).symm

private theorem pack_limb_byte0_eq (x : BitVec 64) (idx n : Nat)
    (hbits : ∀ b < 8, n.testBit (8 * idx + b) = x.getLsbD (0 + b)) :
    x.truncate 8 = BitVec.ofNat 8 ((n / 256 ^ idx) % 256) := by
  rw [← BitVec.ushiftRight_zero x]
  exact pack_limb_byte_eq x 0 idx n hbits

private theorem pack_seam_byte_eq (x y : BitVec 64) (idx n : Nat)
    (hlo : ∀ b < 4, n.testBit (8 * idx + b) = x.getLsbD (48 + b))
    (hhi : ∀ b : Nat, 4 ≤ b → b < 8 → n.testBit (8 * idx + b) = y.getLsbD (b - 4)) :
    (((x >>> 48 &&& 15#64) ||| (y <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((n / 256 ^ idx) % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, getLsbD_15_64, BitVec.getLsbD_ofNat]
  simp only [hb, show b < 64 by omega, decide_true, Bool.true_and,
    show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow]
  rw [Nat.add_comm b (8 * idx)]
  by_cases hb4 : b < 4
  · simp [hb4]
    exact (hlo b hb4).symm
  · simp [hb4]
    exact (hhi b (Nat.le_of_not_lt hb4) hb).symm

set_option maxHeartbeats 400000 in
/-- When `Scalar52Bounded s`, `scalar52PackedList s` equals `natToLeBytes 32 (scalar52Val s)`. -/
theorem scalar52PackedList_eq_natToLeBytes32 {s : Scalar52} (hs : Scalar52Bounded s) :
    scalar52PackedList s = natToLeBytes 32 (scalar52Val s) := by
  have hlimbs := hs.toLimbs52
  have hb0 : ∀ idx < 6, ∀ b < 8,
      (scalar52Val s).testBit (8 * idx + b) = s.l0.getLsbD (8 * idx + b) := fun idx hidx b hb => by
    rw [scalar52Val_testBit_of_limbs52 hlimbs]; simp [show 8 * idx + b < 52 by omega]
  have hb1 : ∀ k < 6, ∀ b < 8,
      (scalar52Val s).testBit (8 * (7 + k) + b) = s.l1.getLsbD ((4 + 8 * k) + b) := fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hlimbs]
    simp only [show ¬(8 * (7 + k) + b < 52) by omega, show 8 * (7 + k) + b < 104 by omega, ↓reduceIte]
    rw [show 8 * (7 + k) + b - 52 = 4 + 8 * k + b by omega]
  have hb2 : ∀ k < 6, ∀ b < 8,
      (scalar52Val s).testBit (8 * (13 + k) + b) = s.l2.getLsbD (8 * k + b) := fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hlimbs]
    simp only [show ¬(8 * (13 + k) + b < 52) by omega, show ¬(8 * (13 + k) + b < 104) by omega,
      show 8 * (13 + k) + b < 156 by omega, ↓reduceIte]
    rw [show 8 * (13 + k) + b - 104 = 8 * k + b by omega]
  have hb3 : ∀ k < 6, ∀ b < 8,
      (scalar52Val s).testBit (8 * (20 + k) + b) = s.l3.getLsbD ((4 + 8 * k) + b) := fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hlimbs]
    simp only [show ¬(8 * (20 + k) + b < 52) by omega, show ¬(8 * (20 + k) + b < 104) by omega,
      show ¬(8 * (20 + k) + b < 156) by omega, show 8 * (20 + k) + b < 208 by omega, ↓reduceIte]
    rw [show 8 * (20 + k) + b - 156 = 4 + 8 * k + b by omega]
  have hb4 : ∀ k < 6, ∀ b < 8,
      (scalar52Val s).testBit (8 * (26 + k) + b) = s.l4.getLsbD (8 * k + b) := fun k hk b hb => by
    rw [scalar52Val_testBit_of_limbs52 hlimbs]
    simp only [show ¬(8 * (26 + k) + b < 52) by omega, show ¬(8 * (26 + k) + b < 104) by omega,
      show ¬(8 * (26 + k) + b < 156) by omega, show ¬(8 * (26 + k) + b < 208) by omega, ↓reduceIte]
    rw [show 8 * (26 + k) + b - 208 = 8 * k + b by omega]
  have hs01 : (((s.l0 >>> 48 &&& 15#64) ||| (s.l1 <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((scalar52Val s / 256 ^ 6) % 256) := by
    refine pack_seam_byte_eq s.l0 s.l1 6 (scalar52Val s) (fun b hb => ?_) (fun b hb1 hb2 => ?_)
    · rw [scalar52Val_testBit_of_limbs52 hlimbs]; simp [show 8 * 6 + b < 52 by omega]
    · rw [scalar52Val_testBit_of_limbs52 hlimbs]
      simp only [show ¬(8 * 6 + b < 52) by omega, show 8 * 6 + b < 104 by omega, ↓reduceIte]
      rw [show 8 * 6 + b - 52 = b - 4 by omega]
  have hs23 : (((s.l2 >>> 48 &&& 15#64) ||| (s.l3 <<< 4))).truncate 8 =
      BitVec.ofNat 8 ((scalar52Val s / 256 ^ 19) % 256) := by
    refine pack_seam_byte_eq s.l2 s.l3 19 (scalar52Val s) (fun b hb => ?_) (fun b hb1 hb2 => ?_)
    · rw [scalar52Val_testBit_of_limbs52 hlimbs]
      simp only [show ¬(8 * 19 + b < 52) by omega, show ¬(8 * 19 + b < 104) by omega,
        show 8 * 19 + b < 156 by omega, ↓reduceIte]
      rw [show 8 * 19 + b - 104 = 48 + b by omega]
    · rw [scalar52Val_testBit_of_limbs52 hlimbs]
      simp only [show ¬(8 * 19 + b < 52) by omega, show ¬(8 * 19 + b < 104) by omega,
        show ¬(8 * 19 + b < 156) by omega, show 8 * 19 + b < 208 by omega, ↓reduceIte]
      rw [show 8 * 19 + b - 156 = b - 4 by omega]
  have hr32 : List.range 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := rfl
  unfold scalar52PackedList natToLeBytes
  rw [hr32]; dsimp only [List.map]
  rw [pack_limb_byte0_eq s.l0 0 _ (hb0 0 (by decide)),
      pack_limb_byte_eq s.l0 8 1 _ (hb0 1 (by decide)),
      pack_limb_byte_eq s.l0 16 2 _ (hb0 2 (by decide)),
      pack_limb_byte_eq s.l0 24 3 _ (hb0 3 (by decide)),
      pack_limb_byte_eq s.l0 32 4 _ (hb0 4 (by decide)),
      pack_limb_byte_eq s.l0 40 5 _ (hb0 5 (by decide)),
      hs01,
      pack_limb_byte_eq s.l1 4 7 _ (hb1 0 (by decide)),
      pack_limb_byte_eq s.l1 12 8 _ (hb1 1 (by decide)),
      pack_limb_byte_eq s.l1 20 9 _ (hb1 2 (by decide)),
      pack_limb_byte_eq s.l1 28 10 _ (hb1 3 (by decide)),
      pack_limb_byte_eq s.l1 36 11 _ (hb1 4 (by decide)),
      pack_limb_byte_eq s.l1 44 12 _ (hb1 5 (by decide)),
      pack_limb_byte0_eq s.l2 13 _ (hb2 0 (by decide)),
      pack_limb_byte_eq s.l2 8 14 _ (hb2 1 (by decide)),
      pack_limb_byte_eq s.l2 16 15 _ (hb2 2 (by decide)),
      pack_limb_byte_eq s.l2 24 16 _ (hb2 3 (by decide)),
      pack_limb_byte_eq s.l2 32 17 _ (hb2 4 (by decide)),
      pack_limb_byte_eq s.l2 40 18 _ (hb2 5 (by decide)),
      hs23,
      pack_limb_byte_eq s.l3 4 20 _ (hb3 0 (by decide)),
      pack_limb_byte_eq s.l3 12 21 _ (hb3 1 (by decide)),
      pack_limb_byte_eq s.l3 20 22 _ (hb3 2 (by decide)),
      pack_limb_byte_eq s.l3 28 23 _ (hb3 3 (by decide)),
      pack_limb_byte_eq s.l3 36 24 _ (hb3 4 (by decide)),
      pack_limb_byte_eq s.l3 44 25 _ (hb3 5 (by decide)),
      pack_limb_byte0_eq s.l4 26 _ (hb4 0 (by decide)),
      pack_limb_byte_eq s.l4 8 27 _ (hb4 1 (by decide)),
      pack_limb_byte_eq s.l4 16 28 _ (hb4 2 (by decide)),
      pack_limb_byte_eq s.l4 24 29 _ (hb4 3 (by decide)),
      pack_limb_byte_eq s.l4 32 30 _ (hb4 4 (by decide)),
      pack_limb_byte_eq s.l4 40 31 _ (hb4 5 (by decide))]

/-! ## 3. 32-Byte Unpacking, Shift-Sub Identities, & Limbwise Addition -/

/-- Explicit bit-concatenation form of 32-byte little-endian `Scalar52` unpacking. -/
@[expose] def limbsFromBytes32
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) : Scalar52 where
  l0 := 0#12 ++ b6.truncate 4 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
  l1 := 0#12 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++ b7 ++ (b6 >>> 4).truncate 4
  l2 := 0#12 ++ b19.truncate 4 ++ b18 ++ b17 ++ b16 ++ b15 ++ b14 ++ b13
  l3 := 0#12 ++ b25 ++ b24 ++ b23 ++ b22 ++ b21 ++ b20 ++ (b19 >>> 4).truncate 4
  l4 := 0#16 ++ b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26

theorem bv64_lt_of_high_zero {x : BitVec 64} {bound : Nat}
    (hzero : ∀ k : Nat, bound ≤ k → k < 64 → x.getLsbD k = false) : x.toNat < 2 ^ bound := by
  apply Classical.byContradiction; intro hge
  have hge' : 2 ^ bound ≤ x.toNat := Nat.le_of_not_lt hge
  have hpos : x.toNat ≠ 0 := by have := Nat.two_pow_pos bound; omega
  have hlog_ge : bound ≤ Nat.log2 x.toNat := (Nat.le_log2 hpos).mpr hge'
  have hlog_lt : Nat.log2 x.toNat < 64 := by rw [Nat.log2_lt hpos]; exact x.isLt
  have htb : x.toNat.testBit (Nat.log2 x.toNat) = true := Nat.testBit_log2 hpos
  have hz := hzero (Nat.log2 x.toNat) hlog_ge hlog_lt
  rw [BitVec.getLsbD, htb] at hz; contradiction

private theorem high_zero_zero (w : Nat) :
    ∀ k : Nat, 0 ≤ k → k < w → (0#w).getLsbD k = false := by
  intro k _ _; simp

private theorem high_zero_append {w v : Nat} {x : BitVec w} (y : BitVec v) {b : Nat}
    (hx : ∀ k : Nat, b ≤ k → k < w → x.getLsbD k = false) :
    ∀ k : Nat, b + v ≤ k → k < w + v → (x ++ y).getLsbD k = false := by
  intro k hlo hhi
  rw [BitVec.getLsbD_append]
  simp only [show ¬(k < v) by omega, ↓reduceIte]
  exact hx (k - v) (by omega) (by omega)

theorem limbsFromBytes32_bounded
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    Scalar52Bounded (limbsFromBytes32
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) := by
  refine ⟨bv64_lt_of_high_zero (high_zero_append b0 (high_zero_append b1 (high_zero_append b2
            (high_zero_append b3 (high_zero_append b4 (high_zero_append b5
            (high_zero_append (b6.truncate 4) (high_zero_zero 12)))))))),
          bv64_lt_of_high_zero (high_zero_append ((b6 >>> 4).truncate 4) (high_zero_append b7
            (high_zero_append b8 (high_zero_append b9 (high_zero_append b10
            (high_zero_append b11 (high_zero_append b12 (high_zero_zero 12)))))))),
          bv64_lt_of_high_zero (high_zero_append b13 (high_zero_append b14 (high_zero_append b15
            (high_zero_append b16 (high_zero_append b17 (high_zero_append b18
            (high_zero_append (b19.truncate 4) (high_zero_zero 12)))))))),
          bv64_lt_of_high_zero (high_zero_append ((b19 >>> 4).truncate 4) (high_zero_append b20
            (high_zero_append b21 (high_zero_append b22 (high_zero_append b23
            (high_zero_append b24 (high_zero_append b25 (high_zero_zero 12)))))))),
          bv64_lt_of_high_zero (high_zero_append b26 (high_zero_append b27 (high_zero_append b28
            (high_zero_append b29 (high_zero_append b30 (high_zero_append b31
            (high_zero_zero 16)))))))⟩

private theorem trunc8_append_right {w : Nat} (x : BitVec w) (y : BitVec 8) :
    (x ++ y).truncate 8 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_append, hk]

private theorem trunc8_ushr_append {w v : Nat} (x : BitVec w) (y : BitVec v) (sh : Nat)
    (hv : v ≤ sh) :
    ((x ++ y) >>> sh).truncate 8 = (x >>> (sh - v)).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, show ¬(sh + k < v) by omega, ↓reduceIte]
  rw [show sh + k - v = sh - v + k by omega]

private theorem limb_low6_bytes (hi : BitVec 16) (c5 c4 c3 c2 c1 c0 : BitVec 8) :
    let x : BitVec 64 := hi ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0
    x.truncate 8 = c0 ∧ (x >>> 8).truncate 8 = c1 ∧ (x >>> 16).truncate 8 = c2 ∧
      (x >>> 24).truncate 8 = c3 ∧ (x >>> 32).truncate 8 = c4 ∧ (x >>> 40).truncate 8 = c5 := by
  intro x; dsimp only [x]
  refine ⟨trunc8_append_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trunc8_ushr_append _ _ 8 (by decide)]; simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 16 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 24 (by decide), trunc8_ushr_append _ _ 16 (by decide),
        trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 32 (by decide), trunc8_ushr_append _ _ 24 (by decide),
        trunc8_ushr_append _ _ 16 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 40 (by decide), trunc8_ushr_append _ _ 32 (by decide),
        trunc8_ushr_append _ _ 24 (by decide), trunc8_ushr_append _ _ 16 (by decide),
        trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]

private theorem limb_sh4_bytes (hi : BitVec 12) (c5 c4 c3 c2 c1 c0 : BitVec 8) (lo4 : BitVec 4) :
    let x : BitVec 64 := hi ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0 ++ lo4
    (x >>> 4).truncate 8 = c0 ∧ (x >>> 12).truncate 8 = c1 ∧ (x >>> 20).truncate 8 = c2 ∧
      (x >>> 28).truncate 8 = c3 ∧ (x >>> 36).truncate 8 = c4 ∧ (x >>> 44).truncate 8 = c5 := by
  intro x; dsimp only [x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trunc8_ushr_append _ _ 4 (by decide)]; simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 12 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 20 (by decide), trunc8_ushr_append _ _ 16 (by decide),
        trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 28 (by decide), trunc8_ushr_append _ _ 24 (by decide),
        trunc8_ushr_append _ _ 16 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 36 (by decide), trunc8_ushr_append _ _ 32 (by decide),
        trunc8_ushr_append _ _ 24 (by decide), trunc8_ushr_append _ _ 16 (by decide),
        trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]
  · rw [trunc8_ushr_append _ _ 44 (by decide), trunc8_ushr_append _ _ 40 (by decide),
        trunc8_ushr_append _ _ 32 (by decide), trunc8_ushr_append _ _ 24 (by decide),
        trunc8_ushr_append _ _ 16 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    simp [trunc8_append_right]

private theorem seam_bytes_eq
    (c5 c4 c3 c2 c1 c0 bSeam d5 d4 d3 d2 d1 d0 : BitVec 8) :
    let x : BitVec 64 := 0#12 ++ bSeam.truncate 4 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0
    let y : BitVec 64 := 0#12 ++ d5 ++ d4 ++ d3 ++ d2 ++ d1 ++ d0 ++ (bSeam >>> 4).truncate 4
    (((x >>> 48 &&& 15#64) ||| (y <<< 4))).truncate 8 = bSeam := by
  intro x y
  have hx48 : (x >>> 48).truncate 8 = 0#4 ++ bSeam.truncate 4 := by
    dsimp only [x]
    rw [trunc8_ushr_append _ _ 48 (by decide), trunc8_ushr_append _ _ 40 (by decide),
        trunc8_ushr_append _ _ 32 (by decide), trunc8_ushr_append _ _ 24 (by decide),
        trunc8_ushr_append _ _ 16 (by decide), trunc8_ushr_append _ _ 8 (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.ushiftRight_zero]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    by_cases hk4 : k < 4 <;> simp [hk4]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_15_64, BitVec.getLsbD_shiftLeft]
  simp only [hk, show k < 64 by omega, decide_true, Bool.true_and]
  by_cases hk4 : k < 4
  · simp [hk4]
    have h8 := congrArg (fun v => v.getLsbD k) hx48
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hk, hk4, decide_true, Bool.true_and, BitVec.getLsbD_append, ↓reduceIte] at h8
    exact h8
  · simp only [hk4, decide_false, Bool.and_false, Bool.false_or, Bool.not_false, Bool.true_and]
    dsimp only [y]
    have hsub4 : k - 4 < 4 := by omega
    simp only [BitVec.getLsbD_append, hsub4, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight]
    rw [show 4 + (k - 4) = k by omega]

theorem scalar52Val_limbsFromBytes32
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    scalar52Val (limbsFromBytes32
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31) =
    leBytesToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                  b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  let s := limbsFromBytes32
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  have hs := limbsFromBytes32_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  have hpack := scalar52PackedList_eq_natToLeBytes32 hs
  rcases limb_low6_bytes (0#12 ++ b6.truncate 4) b5 b4 b3 b2 b1 b0 with ⟨e0, e1, e2, e3, e4, e5⟩
  rcases limb_sh4_bytes 0#12 b12 b11 b10 b9 b8 b7 ((b6 >>> 4).truncate 4) with ⟨e7, e8, e9, e10, e11, e12⟩
  rcases limb_low6_bytes (0#12 ++ b19.truncate 4) b18 b17 b16 b15 b14 b13 with ⟨e13, e14, e15, e16, e17, e18⟩
  rcases limb_sh4_bytes 0#12 b25 b24 b23 b22 b21 b20 ((b19 >>> 4).truncate 4) with ⟨e20, e21, e22, e23, e24, e25⟩
  rcases limb_low6_bytes 0#16 b31 b30 b29 b28 b27 b26 with ⟨e26, e27, e28, e29, e30, e31⟩
  have e6 := seam_bytes_eq b5 b4 b3 b2 b1 b0 b6 b12 b11 b10 b9 b8 b7
  have e19 := seam_bytes_eq b18 b17 b16 b15 b14 b13 b19 b25 b24 b23 b22 b21 b20
  have hbs_eq : scalar52PackedList s =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
    dsimp only [scalar52PackedList, s, limbsFromBytes32]
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
        e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25,
        e26, e27, e28, e29, e30, e31]
  have hlt256 : scalar52Val s < 256 ^ 32 := by
    simpa [show (256 ^ 32 : Nat) = 2 ^ 256 by decide] using scalar52Val_lt_two_pow_256 hs
  calc scalar52Val s
      = leBytesToNat (natToLeBytes 32 (scalar52Val s)) := (leBytesToNat_natToLeBytes_of_lt hlt256).symm
    _ = leBytesToNat (scalar52PackedList s) := by rw [← hpack]
    _ = leBytesToNat [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
        rw [hbs_eq]

/-- Low-64-bit identity `(raw <<< 52) - a = a * (2^52 - 1)` when `raw` agrees with `a` on bits `0..11`. -/
theorem lsl52_sub_eq_mul_mask52 (raw a : BitVec 64)
    (h12 : raw.truncate 12 = a.truncate 12) :
    (raw <<< 52) - a = a * 0x000f_ffff_ffff_ffff#64 := by
  have hlsl : raw <<< 52 = a <<< 52 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hk52 : k < 52
    · simp [hk52]
    · have hsub : k - 52 < 12 := by omega
      have heq := congrArg (fun v => v.getLsbD (k - 52)) h12
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hsub,
        decide_true, Bool.true_and] at heq
      simp [hk, hk52, heq]
  have hm : (0x000f_ffff_ffff_ffff#64 : BitVec 64) = 0x0010_0000_0000_0000#64 - 1#64 := rfl
  have hsh : a <<< 52 = a * 0x0010_0000_0000_0000#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp : (2 ^ 52 : Nat) = 0x0010_0000_0000_0000 := by decide
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hp, BitVec.toNat_mul]
    rfl
  rw [hlsl, hm, BitVec.mul_sub, BitVec.mul_one, hsh]

/-- Low-64-bit identity `(raw <<< 44) - a = a * (2^44 - 1)` when `raw` agrees with `a` on bits `0..19`. -/
theorem lsl44_sub_eq_mul_mask44 (raw a : BitVec 64)
    (h20 : raw.truncate 20 = a.truncate 20) :
    (raw <<< 44) - a = a * 0x0000_0fff_ffff_ffff#64 := by
  have hlsl : raw <<< 44 = a <<< 44 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hk44 : k < 44
    · simp [hk44]
    · have hsub : k - 44 < 20 := by omega
      have heq := congrArg (fun v => v.getLsbD (k - 44)) h20
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hsub,
        decide_true, Bool.true_and] at heq
      simp [hk, hk44, heq]
  have hm : (0x0000_0fff_ffff_ffff#64 : BitVec 64) = 0x0000_1000_0000_0000#64 - 1#64 := rfl
  have hsh : a <<< 44 = a * 0x0000_1000_0000_0000#64 := by
    apply BitVec.eq_of_toNat_eq
    have hp : (2 ^ 44 : Nat) = 0x0000_1000_0000_0000 := by decide
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hp, BitVec.toNat_mul]
    rfl
  rw [hlsl, hm, BitVec.mul_sub, BitVec.mul_one, hsh]

/-- Pure carry-propagation specification for limbwise addition of two canonical `Scalar52` values. -/
theorem scalar52_add_carry_spec {a b : Scalar52}
    (ha : Scalar52Bounded a) (hb : Scalar52Bounded b)
    (haL : scalar52Val a < edOrderL) (hbL : scalar52Val b < edOrderL)
    {t0 t1 t2 t3 t4 : BitVec 64}
    (ht0 : t0.toNat = a.l0.toNat + b.l0.toNat)
    (ht1 : t1.toNat = a.l1.toNat + b.l1.toNat + (t0 >>> 52).toNat)
    (ht2 : t2.toNat = a.l2.toNat + b.l2.toNat + (t1 >>> 52).toNat)
    (ht3 : t3.toNat = a.l3.toNat + b.l3.toNat + (t2 >>> 52).toNat)
    (ht4 : t4.toNat = a.l4.toNat + b.l4.toNat + (t3 >>> 52).toNat) :
    let u : Scalar52 := ⟨t0 &&& mask52, t1 &&& mask52, t2 &&& mask52, t3 &&& mask52, t4 &&& mask52⟩
    u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧ u.l3.toNat < 2 ^ 52 ∧
      u.l4.toNat < 2 ^ 46 ∧
      scalar52Val u = scalar52Val a + scalar52Val b ∧
      scalar52Val u < 2 * edOrderL := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h46 : (2 ^ 46 : Nat) = 70368744177664 := by decide
  have h2L : 2 * edOrderL < 2 ^ 46 * 2 ^ 208 := by unfold edOrderL; decide
  intro u
  have hu0 : u.l0.toNat = t0.toNat % 2 ^ 52 := bv64_and_mask52_toNat t0
  have hu1 : u.l1.toNat = t1.toNat % 2 ^ 52 := bv64_and_mask52_toNat t1
  have hu2 : u.l2.toNat = t2.toNat % 2 ^ 52 := bv64_and_mask52_toNat t2
  have hu3 : u.l3.toNat = t3.toNat % 2 ^ 52 := bv64_and_mask52_toNat t3
  have hu4 : u.l4.toNat = t4.toNat % 2 ^ 52 := bv64_and_mask52_toNat t4
  rw [bv64_ushr52_toNat] at ht1 ht2 ht3 ht4
  have ht4_lt52 : t4.toNat < 2 ^ 52 := by
    have hsum : scalar52Val a + scalar52Val b < 2 * edOrderL := by omega
    unfold scalar52Val at hsum
    have hp104 : (2 ^ 52 * 2 ^ 52 : Nat) = 2 ^ 104 := by decide
    have hp156 : (2 ^ 52 * 2 ^ 104 : Nat) = 2 ^ 156 := by decide
    have hp208 : (2 ^ 52 * 2 ^ 156 : Nat) = 2 ^ 208 := by decide
    omega
  have hu4_eq : u.l4.toNat = t4.toNat := by rw [hu4, Nat.mod_eq_of_lt ht4_lt52]
  have hval : scalar52Val u = scalar52Val a + scalar52Val b := by
    unfold scalar52Val
    rw [hu0, hu1, hu2, hu3, hu4_eq]
    have hp104 : (2 ^ 52 * 2 ^ 52 : Nat) = 2 ^ 104 := by decide
    have hp156 : (2 ^ 52 * 2 ^ 104 : Nat) = 2 ^ 156 := by decide
    have hp208 : (2 ^ 52 * 2 ^ 156 : Nat) = 2 ^ 208 := by decide
    omega
  have hu_lt2L : scalar52Val u < 2 * edOrderL := by rw [hval]; omega
  have hu4_lt46 : u.l4.toNat < 2 ^ 46 := by
    have hle : u.l4.toNat * 2 ^ 208 ≤ scalar52Val u := by unfold scalar52Val; omega
    have hlt_prod : u.l4.toNat * 2 ^ 208 < 2 ^ 46 * 2 ^ 208 := Nat.lt_of_le_of_lt hle (Nat.lt_trans hu_lt2L h2L)
    exact (Nat.mul_lt_mul_right (by decide)).mp hlt_prod
  exact ⟨by rw [hu0]; exact Nat.mod_lt _ (by decide),
         by rw [hu1]; exact Nat.mod_lt _ (by decide),
         by rw [hu2]; exact Nat.mod_lt _ (by decide),
         by rw [hu3]; exact Nat.mod_lt _ (by decide),
         hu4_lt46, hval, hu_lt2L⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
