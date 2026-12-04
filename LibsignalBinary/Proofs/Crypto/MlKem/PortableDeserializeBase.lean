/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem

/-!
# `PortableVector::deserialize_{4, 5, 11}` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase`)

Proves `0-sorry` `AbiCallOk` contracts and `CryptoGames.MLKEM.byteDecodeRaw` bit-unpacking bridges
for `PortableVector::deserialize_4` and `PortableVector::deserialize_5`, plus the specification and
symbol wrapper for `PortableVector::deserialize_11` in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac SepProp Entails Reaches ptsTo ptsTo_append ptsToUninit
  ptsToUninit_add regsOwn StackBelow sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToBits byteDecodeRaw)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
)

/-- Symbol name of `PortableVector::deserialize_4`. -/
@[expose] def deserialize4Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4"

/-- Symbol name of `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5"

/-- Symbol name of `PortableVector::deserialize_11`. -/
@[expose] def deserialize11Sym : String :=
  "_RNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11"

/-- Pure 16-coefficient `d`-bit chunk decoder matching `ByteDecode_d` on one 16-lane vector. -/
@[expose] def decodeCoeff16 (d : Nat) (bs : List (BitVec 8)) (i : Nat) : BitVec 16 :=
  let bits := bytesToBits bs
  BitVec.ofNat 16 ((List.range d).foldl (fun acc k => acc ||| (bits.getD (i * d + k) 0 <<< k)) 0)

/-- 32-byte little-endian `i16[16]` output buffer of `PortableVector::deserialize_d`. -/
@[expose] def deserializeChunk16Bytes (d : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range 16).map fun i => leBytes16 (decodeCoeff16 d bs i)).flatten

@[simp] theorem deserializeChunk16Bytes_length (d : Nat) (bs : List (BitVec 8)) :
    (deserializeChunk16Bytes d bs).length = 32 := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  unfold deserializeChunk16Bytes
  rw [hr]
  simp [leBytes16]

/-! ## 0. Bit-Level Characterization of `decodeCoeff16` & `byteDecodeRaw` -/

private theorem testBit_and_one_shift_nat (x s r : Nat) :
    Nat.testBit ((x &&& 1) <<< s) r = (decide (r = s) && Nat.testBit x 0) := by
  by_cases hrs : r = s
  · subst hrs
    rw [Nat.testBit_shiftLeft]
    simp
  · by_cases hlt : r < s
    · have hge : ¬ (r ≥ s) := by omega
      simp [Nat.testBit_shiftLeft, hge, hrs]
    · have hge : r ≥ s := by omega
      have hone : Nat.testBit 1 (r - s) = false := by
        rcases h : r - s with _ | k
        · omega
        · simp [Nat.testBit, Nat.shiftRight_succ_inside]
      rw [Nat.testBit_shiftLeft]
      simp only [hge, decide_true, Bool.true_and, hrs, decide_false, Bool.false_and]
      rw [Nat.testBit_and, hone, Bool.and_false]

private theorem testBit_foldl_range_or_shift (f : Nat → Nat) :
    ∀ (m init r : Nat),
      Nat.testBit ((List.range m).foldl (fun acc k => acc ||| ((f k &&& 1) <<< k)) init) r =
        (Nat.testBit init r || (decide (r < m) && Nat.testBit (f r) 0))
  | 0, init, r => by simp
  | m + 1, init, r => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.testBit_or, testBit_foldl_range_or_shift f m init r,
        testBit_and_one_shift_nat (f m) m r]
    by_cases hrm : r = m
    · subst hrm; simp
    · by_cases hlt : r < m
      · have hlt1 : r < m + 1 := by omega
        simp [hrm, hlt, hlt1]
      · have hlt1 : ¬ (r < m + 1) := by omega
        simp [hrm, hlt, hlt1]

private theorem foldl_range_congr {α : Type _} (m : Nat) (f g : α → Nat → α) (init : α)
    (hfg : ∀ acc k, k < m → f acc k = g acc k) :
    (List.range m).foldl f init = (List.range m).foldl g init := by
  induction m generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
        List.foldl_nil, List.foldl_nil]
    rw [ih init (fun acc k hk => hfg acc k (by omega))]
    exact hfg _ n (by omega)

private theorem bytesToBits_getD_lt (bs : List (BitVec 8)) (idx : Nat) (hidx : idx < 8 * bs.length) :
    (bytesToBits bs).getD idx 0 =
      (((bs.getD (idx / 8) 0#8).toNat >>> (idx % 8)) &&& 1) := by
  unfold bytesToBits
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hidx, ↓reduceDIte, Option.getD_some]
  have harr : bs.toArray.getD (idx / 8) 0#8 = bs.getD (idx / 8) 0#8 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [harr]

/-- Exact bit-level characterization of `decodeCoeff16 d bs i`. -/
theorem getLsbD_decodeCoeff16 (d : Nat) (bs : List (BitVec 8)) (i r : Nat)
    (hd : d ≤ 16) (hlen : i * d + d ≤ 8 * bs.length) :
    (decodeCoeff16 d bs i).getLsbD r =
      (decide (r < d) && (bs.getD ((i * d + r) / 8) 0#8).getLsbD ((i * d + r) % 8)) := by
  by_cases hr16 : r < 16
  · dsimp only [decodeCoeff16]
    let g : Nat → Nat := fun k => (bs.getD ((i * d + k) / 8) 0#8).toNat >>> ((i * d + k) % 8)
    have hfold :
        (List.range d).foldl (fun acc k => acc ||| ((bytesToBits bs).getD (i * d + k) 0 <<< k)) 0 =
        (List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0 := by
      refine foldl_range_congr d _ _ 0 fun acc k hk => ?_
      rw [bytesToBits_getD_lt bs (i * d + k) (by omega)]
    rw [hfold, BitVec.getLsbD_ofNat, testBit_foldl_range_or_shift g d 0 r]
    simp only [hr16, decide_true, Bool.true_and, Nat.zero_testBit, Bool.false_or]
    by_cases hrd : r < d
    · simp only [hrd, decide_true, Bool.true_and, g, Nat.testBit_shiftRight, Nat.add_zero,
        BitVec.getLsbD]
    · simp [hrd]
  · have hrd : ¬ (r < d) := by omega
    dsimp only [decodeCoeff16]
    simp [BitVec.getLsbD_ofNat, hr16, hrd]

/-- Slice correspondence between `decodeCoeff16 d` on chunk `c` (`2 * d` bytes) and `byteDecodeRaw d`. -/
theorem decodeCoeff16_chunk_toNat_eq_byteDecodeRaw (d : Nat) (bs : List (BitVec 8))
    (c i : Nat) (hd : d ≤ 16) (hi : i < 16) (hc : 16 * c + i < 256)
    (hlen : 2 * d * (c + 1) ≤ bs.length) :
    (decodeCoeff16 d ((bs.drop (2 * d * c)).take (2 * d)) i).toNat =
      (byteDecodeRaw d bs).getD (16 * c + i) 0 := by
  have hlen_split : 2 * d * c + 2 * d ≤ bs.length := by
    have : 2 * d * (c + 1) = 2 * d * c + 2 * d := Nat.mul_succ (2 * d) c
    omega
  have hid_le : i * d + d ≤ 16 * d := by
    have : (i + 1) * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (i + 1) * d = i * d + d := Nat.succ_mul i d
    omega
  have hc_mul : (16 * c + i) * d = 16 * d * c + i * d := by
    rw [Nat.add_mul, Nat.mul_right_comm 16 c d]
  have hbs8 : 16 * d * c + 16 * d ≤ 8 * bs.length := by
    have h1 : 16 * d * c = 8 * (2 * d * c) := by
      calc 16 * d * c = (8 * (2 * d)) * c := by rw [← Nat.mul_assoc]
        _ = 8 * (2 * d * c) := Nat.mul_assoc 8 (2 * d) c
    have h2 : 16 * d = 8 * (2 * d) := by omega
    omega
  let sub := (bs.drop (2 * d * c)).take (2 * d)
  have hsub_len : sub.length = 2 * d := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  dsimp only [decodeCoeff16, byteDecodeRaw]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hc, ↓reduceDIte, Option.getD_some]
  have hfold_eq :
      (List.range d).foldl (fun acc k => acc ||| ((bytesToBits sub).getD (i * d + k) 0 <<< k)) 0 =
      (List.range d).foldl
        (fun acc k => acc ||| ((bytesToBits bs).getD ((16 * c + i) * d + k) 0 <<< k)) 0 := by
    refine foldl_range_congr d _ _ 0 fun acc k hk => ?_
    have hk_sub : i * d + k < 8 * sub.length := by rw [hsub_len]; omega
    have hk_bs : (16 * c + i) * d + k < 8 * bs.length := by omega
    rw [bytesToBits_getD_lt sub (i * d + k) hk_sub,
        bytesToBits_getD_lt bs ((16 * c + i) * d + k) hk_bs]
    have hdiv_eq : (16 * c + i) * d + k = 8 * (2 * d * c) + (i * d + k) := by
      have h1 : 16 * d * c = 8 * (2 * d * c) := by
        calc 16 * d * c = (8 * (2 * d)) * c := by rw [← Nat.mul_assoc]
          _ = 8 * (2 * d * c) := Nat.mul_assoc 8 (2 * d) c
      omega
    have hq : ((16 * c + i) * d + k) / 8 = 2 * d * c + (i * d + k) / 8 := by omega
    have hr : ((16 * c + i) * d + k) % 8 = (i * d + k) % 8 := by omega
    rw [hq, hr]
    have hget : sub.getD ((i * d + k) / 8) 0#8 = bs.getD (2 * d * c + (i * d + k) / 8) 0#8 := by
      have hlt2d : (i * d + k) / 8 < 2 * d := by omega
      simp [sub, List.getD_eq_getElem?_getD, List.getElem?_drop, hlt2d]
    rw [hget]
  change (BitVec.ofNat 16
      ((List.range d).foldl (fun acc k => acc ||| ((bytesToBits sub).getD (i * d + k) 0 <<< k)) 0)).toNat = _
  rw [hfold_eq, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  let g : Nat → Nat := fun k =>
    (bs.getD (((16 * c + i) * d + k) / 8) 0#8).toNat >>> (((16 * c + i) * d + k) % 8)
  have hfold_g :
      (List.range d).foldl
        (fun acc k => acc ||| ((bytesToBits bs).getD ((16 * c + i) * d + k) 0 <<< k)) 0 =
      (List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0 := by
    refine foldl_range_congr d _ _ 0 fun acc k hk => ?_
    rw [bytesToBits_getD_lt bs ((16 * c + i) * d + k) (by omega)]
  rw [hfold_g]
  by_contra hge
  have hpos : ((List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0) ≠ 0 := by omega
  have hlog : 16 ≤ Nat.log2 ((List.range d).foldl (fun acc k => acc ||| ((g k &&& 1) <<< k)) 0) :=
    (Nat.le_log2 hpos).mpr (by omega)
  have htb := Nat.testBit_log2 hpos
  rw [testBit_foldl_range_or_shift g d 0] at htb
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at htb
  omega

/-! ## 1. 32-Byte Output Buffer Split & Merge Helpers -/

theorem ptsToUninit_8_split4 (p : BitVec 64) :
    ptsToUninit p 8 =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 2 ∗
       ptsToUninit (p + 4#64) 2 ∗ ptsToUninit (p + 6#64) 2) := by
  have h44 : (4 : Nat) + 4 ≤ 2 ^ 64 := by decide
  have h22 : (2 : Nat) + 2 ≤ 2 ^ 64 := by decide
  rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add h44,
      show (4 : Nat) = 2 + 2 from rfl, ptsToUninit_add h22, ptsToUninit_add h22]
  rw [show BitVec.ofNat 64 (2 + 2) = 4#64 from rfl,
      show (p + 4#64) + BitVec.ofNat 64 2 = p + 6#64 by rw [BitVec.add_assoc]; rfl,
      show BitVec.ofNat 64 2 = 2#64 from rfl]
  sep_perm

private theorem ptsToUninit_32_split16 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 2 ∗
       ptsToUninit (p + 4#64) 2 ∗ ptsToUninit (p + 6#64) 2 ∗
       ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗
       ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2 ∗
       ptsToUninit (p + 16#64) 2 ∗ ptsToUninit (p + 18#64) 2 ∗
       ptsToUninit (p + 20#64) 2 ∗ ptsToUninit (p + 22#64) 2 ∗
       ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗
       ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2) := by
  have h1616 : (16 : Nat) + 16 ≤ 2 ^ 64 := by decide
  have h88 : (8 : Nat) + 8 ≤ 2 ^ 64 := by decide
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add h1616,
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add h88, ptsToUninit_add h88]
  rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl,
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsToUninit_8_split4 p, ptsToUninit_8_split4 (p + 8#64),
      ptsToUninit_8_split4 (p + 16#64), ptsToUninit_8_split4 (p + 24#64)]
  simp only [BitVec.add_assoc]
  change ((ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 2 ∗
           ptsToUninit (p + 4#64) 2 ∗ ptsToUninit (p + 6#64) 2) ∗
          (ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 2 ∗
           ptsToUninit (p + 12#64) 2 ∗ ptsToUninit (p + 14#64) 2)) ∗
         ((ptsToUninit (p + 16#64) 2 ∗ ptsToUninit (p + 18#64) 2 ∗
           ptsToUninit (p + 20#64) 2 ∗ ptsToUninit (p + 22#64) 2) ∗
          (ptsToUninit (p + 24#64) 2 ∗ ptsToUninit (p + 26#64) 2 ∗
           ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 2)) = _
  sep_perm

theorem ptsTo_8_split4 (p : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 : BitVec 16) :
    ptsTo p dq (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3) =
      (ptsTo p dq (leBytes16 w0) ∗ ptsTo (p + 2#64) dq (leBytes16 w1) ∗
       ptsTo (p + 4#64) dq (leBytes16 w2) ∗ ptsTo (p + 6#64) dq (leBytes16 w3)) := by
  have h1 : (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2).length + (leBytes16 w3).length ≤ 2 ^ 64 := by
    change 6 + 2 ≤ 2 ^ 64; decide
  have h2 : (leBytes16 w0 ++ leBytes16 w1).length + (leBytes16 w2).length ≤ 2 ^ 64 := by
    change 4 + 2 ≤ 2 ^ 64; decide
  have h3 : (leBytes16 w0).length + (leBytes16 w1).length ≤ 2 ^ 64 := by
    change 2 + 2 ≤ 2 ^ 64; decide
  rw [ptsTo_append h1, ptsTo_append h2, ptsTo_append h3]
  change ((ptsTo p dq (leBytes16 w0) ∗ ptsTo (p + 2#64) dq (leBytes16 w1)) ∗
          ptsTo (p + 4#64) dq (leBytes16 w2)) ∗
         ptsTo (p + 6#64) dq (leBytes16 w3) = _
  sep_perm

private theorem ptsTo_32_split16 (p : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 16) :
    ptsTo p dq
      (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 ++
       leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7 ++
       leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11 ++
       leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15) =
      (ptsTo p dq (leBytes16 w0) ∗ ptsTo (p + 2#64) dq (leBytes16 w1) ∗
       ptsTo (p + 4#64) dq (leBytes16 w2) ∗ ptsTo (p + 6#64) dq (leBytes16 w3) ∗
       ptsTo (p + 8#64) dq (leBytes16 w4) ∗ ptsTo (p + 10#64) dq (leBytes16 w5) ∗
       ptsTo (p + 12#64) dq (leBytes16 w6) ∗ ptsTo (p + 14#64) dq (leBytes16 w7) ∗
       ptsTo (p + 16#64) dq (leBytes16 w8) ∗ ptsTo (p + 18#64) dq (leBytes16 w9) ∗
       ptsTo (p + 20#64) dq (leBytes16 w10) ∗ ptsTo (p + 22#64) dq (leBytes16 w11) ∗
       ptsTo (p + 24#64) dq (leBytes16 w12) ∗ ptsTo (p + 26#64) dq (leBytes16 w13) ∗
       ptsTo (p + 28#64) dq (leBytes16 w14) ∗ ptsTo (p + 30#64) dq (leBytes16 w15)) := by
  let g0 := leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3
  let g1 := leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7
  let g2 := leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11
  let g3 := leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15
  have hg :
      (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 ++
       leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7 ++
       leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11 ++
       leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15) =
      (g0 ++ g1) ++ (g2 ++ g3) := by simp [g0, g1, g2, g3, List.append_assoc]
  rw [hg]
  have h1616 : (g0 ++ g1).length + (g2 ++ g3).length ≤ 2 ^ 64 := by change 16 + 16 ≤ 2 ^ 64; decide
  have h88_0 : g0.length + g1.length ≤ 2 ^ 64 := by change 8 + 8 ≤ 2 ^ 64; decide
  have h88_1 : g2.length + g3.length ≤ 2 ^ 64 := by change 8 + 8 ≤ 2 ^ 64; decide
  rw [ptsTo_append h1616, ptsTo_append h88_0, ptsTo_append h88_1]
  change (ptsTo p dq g0 ∗ ptsTo (p + 8#64) dq g1) ∗
      (ptsTo (p + 16#64) dq g2 ∗ ptsTo ((p + 16#64) + 8#64) dq g3) = _
  rw [show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [g0, g1, g2, g3]
  rw [ptsTo_8_split4 p dq, ptsTo_8_split4 (p + 8#64) dq,
      ptsTo_8_split4 (p + 16#64) dq, ptsTo_8_split4 (p + 24#64) dq]
  simp only [BitVec.add_assoc]
  change ((ptsTo p dq (leBytes16 w0) ∗ ptsTo (p + 2#64) dq (leBytes16 w1) ∗
           ptsTo (p + 4#64) dq (leBytes16 w2) ∗ ptsTo (p + 6#64) dq (leBytes16 w3)) ∗
          (ptsTo (p + 8#64) dq (leBytes16 w4) ∗ ptsTo (p + 10#64) dq (leBytes16 w5) ∗
           ptsTo (p + 12#64) dq (leBytes16 w6) ∗ ptsTo (p + 14#64) dq (leBytes16 w7))) ∗
         ((ptsTo (p + 16#64) dq (leBytes16 w8) ∗ ptsTo (p + 18#64) dq (leBytes16 w9) ∗
           ptsTo (p + 20#64) dq (leBytes16 w10) ∗ ptsTo (p + 22#64) dq (leBytes16 w11)) ∗
          (ptsTo (p + 24#64) dq (leBytes16 w12) ∗ ptsTo (p + 26#64) dq (leBytes16 w13) ∗
           ptsTo (p + 28#64) dq (leBytes16 w14) ∗ ptsTo (p + 30#64) dq (leBytes16 w15))) = _
  sep_perm

/-! ## 2. `PortableVector::deserialize_4` (`0-sorry`) -/

/-- Explicit 8-byte → 32-byte nibble unpacker executed by `PortableVector::deserialize_4`. -/
@[expose] def deserialize4Out (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : List (BitVec 8) :=
  leBytes16 ((b0 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b0 >>> 4).zeroExtend 16) ++
  leBytes16 ((b1 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b1 >>> 4).zeroExtend 16) ++
  leBytes16 ((b2 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b2 >>> 4).zeroExtend 16) ++
  leBytes16 ((b3 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b3 >>> 4).zeroExtend 16) ++
  leBytes16 ((b4 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b4 >>> 4).zeroExtend 16) ++
  leBytes16 ((b5 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b5 >>> 4).zeroExtend 16) ++
  leBytes16 ((b6 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b6 >>> 4).zeroExtend 16) ++
  leBytes16 ((b7 &&& 0xf#8).zeroExtend 16) ++
  leBytes16 ((b7 >>> 4).zeroExtend 16)

private theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
private theorem bfm_beq_ubfm : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
private theorem bfm_beq_sbfm : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := rfl
theorem shift1_1 : Nat.shiftLeft 1 1 - 1 = 1 := rfl
theorem shift1_2 : Nat.shiftLeft 1 2 - 1 = 3 := rfl
theorem shift1_3 : Nat.shiftLeft 1 3 - 1 = 7 := rfl
theorem shift1_4 : Nat.shiftLeft 1 4 - 1 = 15 := rfl
theorem shift1_5 : Nat.shiftLeft 1 5 - 1 = 31 := rfl
theorem shift1_7 : Nat.shiftLeft 1 7 - 1 = 127 := rfl

private theorem bv8_nibble_lo (b : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 b &&& 64424509455#64))) =
    (b &&& 0xf#8).zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i16
  all_goals first | omega | simp

private theorem bv8_nibble_hi (b : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 4))))) =
    (b >>> 4).zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i16
  all_goals first | omega | simp

/-- AAPCS64 contract for `PortableVector::deserialize_4(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize4Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜8 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
    ptsTo rb.x8 .full (deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7)

theorem deserialize4Spec_frameX16 (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem deserialize4Spec_frameX30 (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem deserialize4_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl)
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [deserialize4Spec, deserialize4Out]
  have hpure :
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 16 ∗
        (⌜8 ≤ rb.x1.toNat⌝ ∗
          ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7] ∗
          ptsToUninit rb.x8 32)) =
      (⌜8 ≤ rb.x1.toNat⌝ ∗
        (ptsToUninit rb.x8 32 ∗
          (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl ∗
            regsOwn rb ∗
            StackBelow rb.sp 16 ∗
            ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7]))) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun hx1 => ?_
  refine Carbon.Reaches_ptsToUninit_va_bound (by omega) fun hx8 => ?_
  rw [ptsToUninit_32_split16 rb.x8]
  simp only [ptsTo_32_split16]
  sym_stack_alloc 16
  sym_steps
  sym_branch hbr1
  · exfalso; simp [BitVec.le_def] at hbr1; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.le_def] at hbr2; omega
    · sym_steps
      sym_stack_free
      sym_ret
      simp only [ubfm_beq_self, ↓reduceIte, bv8_nibble_hi]
      sep_frame

theorem deserialize4_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [Carbon.SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom pl)
    (hsym : pl.symAddr deserialize4Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_4Atom.id := by decide)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize4Sym) ctx
      (deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (deserialize4_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7)

private theorem decodeCoeff16_4_even (bs : List (BitVec 8)) (k : Nat)
    (hk : k < bs.length) :
    decodeCoeff16 4 bs (2 * k) = ((bs.getD k 0#8) &&& 0xf#8).zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [getLsbD_decodeCoeff16 4 bs (2 * k) r (by decide) (by omega)]
  by_cases hr4 : r < 4
  · have hq : (2 * k * 4 + r) / 8 = k := by omega
    have hm : (2 * k * 4 + r) % 8 = r := by omega
    rw [hq, hm]
    rcases r with _ | _ | _ | _ | r4
    all_goals first | omega | simp [List.getD_eq_getElem?_getD]
  · rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16
    all_goals first | omega | simp

private theorem decodeCoeff16_4_odd (bs : List (BitVec 8)) (k : Nat)
    (hk : k < bs.length) :
    decodeCoeff16 4 bs (2 * k + 1) = ((bs.getD k 0#8) >>> 4).zeroExtend 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [getLsbD_decodeCoeff16 4 bs (2 * k + 1) r (by decide) (by omega)]
  by_cases hr4 : r < 4
  · have hq : ((2 * k + 1) * 4 + r) / 8 = k := by omega
    have hm : ((2 * k + 1) * 4 + r) % 8 = 4 + r := by omega
    rw [hq, hm]
    rcases r with _ | _ | _ | _ | r4
    all_goals first | omega | simp [List.getD_eq_getElem?_getD]
  · rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16
    all_goals first | omega | simp

/-- `deserialize4Out` matches `deserializeChunk16Bytes 4` on the 8 input bytes. -/
theorem deserialize4Out_eq_chunk (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7 =
      deserializeChunk16Bytes 4 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  let bs : List (BitVec 8) := [b0, b1, b2, b3, b4, b5, b6, b7]
  have hbs : bs.length = 8 := rfl
  have hr : List.range 16 =
      [2 * 0, 2 * 0 + 1, 2 * 1, 2 * 1 + 1, 2 * 2, 2 * 2 + 1, 2 * 3, 2 * 3 + 1,
       2 * 4, 2 * 4 + 1, 2 * 5, 2 * 5 + 1, 2 * 6, 2 * 6 + 1, 2 * 7, 2 * 7 + 1] := by decide
  change deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7 =
    ((List.range 16).map fun i => leBytes16 (decodeCoeff16 4 bs i)).flatten
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [decodeCoeff16_4_even bs 0 (by omega), decodeCoeff16_4_odd bs 0 (by omega),
      decodeCoeff16_4_even bs 1 (by omega), decodeCoeff16_4_odd bs 1 (by omega),
      decodeCoeff16_4_even bs 2 (by omega), decodeCoeff16_4_odd bs 2 (by omega),
      decodeCoeff16_4_even bs 3 (by omega), decodeCoeff16_4_odd bs 3 (by omega),
      decodeCoeff16_4_even bs 4 (by omega), decodeCoeff16_4_odd bs 4 (by omega),
      decodeCoeff16_4_even bs 5 (by omega), decodeCoeff16_4_odd bs 5 (by omega),
      decodeCoeff16_4_even bs 6 (by omega), decodeCoeff16_4_odd bs 6 (by omega),
      decodeCoeff16_4_even bs 7 (by omega), decodeCoeff16_4_odd bs 7 (by omega)]
  rfl

/-! ## 3. `PortableVector::deserialize_5` -/

/-- Explicit 5-byte → 16-byte (`8 × i16`) unpacker for half of `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Half (b0 b1 b2 b3 b4 : BitVec 8) : List (BitVec 8) :=
  leBytes16 ((b0 &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b0 >>> 5).zeroExtend 16) ||| (((b1 &&& 0x03#8).zeroExtend 16) <<< 3)) ++
  leBytes16 (((b1 >>> 2) &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b1 >>> 7).zeroExtend 16) ||| (((b2 &&& 0x0f#8).zeroExtend 16) <<< 1)) ++
  leBytes16 (((b2 >>> 4).zeroExtend 16) ||| (((b3 &&& 0x01#8).zeroExtend 16) <<< 4)) ++
  leBytes16 (((b3 >>> 1) &&& 0x1f#8).zeroExtend 16) ++
  leBytes16 (((b3 >>> 6).zeroExtend 16) ||| (((b4 &&& 0x07#8).zeroExtend 16) <<< 2)) ++
  leBytes16 ((b4 >>> 3).zeroExtend 16)

/-- Explicit 10-byte → 32-byte (`16 × i16`) unpacker for `PortableVector::deserialize_5`. -/
@[expose] def deserialize5Out (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) : List (BitVec 8) :=
  deserialize5Half b0 b1 b2 b3 b4 ++ deserialize5Half b5 b6 b7 b8 b9

/-- `deserialize5Out` matches `deserializeChunk16Bytes 5` on the 10 input bytes. -/
theorem deserialize5Out_eq_chunk (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 =
      deserializeChunk16Bytes 5 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  let bs : List (BitVec 8) := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  have hbs : 8 * bs.length = 80 := rfl
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  change deserialize5Half b0 b1 b2 b3 b4 ++ deserialize5Half b5 b6 b7 b8 b9 =
    ((List.range 16).map fun i => leBytes16 (decodeCoeff16 5 bs i)).flatten
  rw [hr]
  dsimp only [deserialize5Half, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
  simp only [List.append_assoc]
  have hlane (i : Nat) (w : BitVec 16)
      (h : decodeCoeff16 5 bs i = w) : leBytes16 w = leBytes16 (decodeCoeff16 5 bs i) := by
    rw [h]
  refine congrArg₂ (· ++ ·) (hlane 0 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 1 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 2 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 3 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 4 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 5 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 6 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 7 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 8 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 9 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 10 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 11 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 12 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 13 _ ?_) <|
    congrArg₂ (· ++ ·) (hlane 14 _ ?_) (hlane 15 _ ?_)
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro r hr'
    rw [getLsbD_decodeCoeff16 5 bs _ r (by decide) (by omega)]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16
    all_goals first | omega | simp [bs, List.getD_eq_getElem?_getD]

private theorem ptsTo_32_split_deser5_rev (p : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 16) :
    ptsTo p dq
      (leBytes16 w0 ++ leBytes16 w1 ++ leBytes16 w2 ++ leBytes16 w3 ++
       leBytes16 w4 ++ leBytes16 w5 ++ leBytes16 w6 ++ leBytes16 w7 ++
       leBytes16 w8 ++ leBytes16 w9 ++ leBytes16 w10 ++ leBytes16 w11 ++
       leBytes16 w12 ++ leBytes16 w13 ++ leBytes16 w14 ++ leBytes16 w15) =
      (ptsTo (p + 30#64) dq (leBytes16 w15) ∗
       ptsTo (p + 28#64) dq (leBytes16 w14) ∗
       ptsTo (p + 26#64) dq (leBytes16 w13) ∗
       ptsTo (p + 24#64) dq (leBytes16 w12) ∗
       ptsTo (p + 22#64) dq (leBytes16 w11) ∗
       ptsTo (p + 18#64) dq (leBytes16 w9) ∗
       ptsTo (p + 8#64) dq (leBytes16 w4) ∗
       ptsTo (p + 20#64) dq (leBytes16 w10) ∗
       ptsTo (p + 16#64) dq (leBytes16 w8) ∗
       ptsTo (p + 14#64) dq (leBytes16 w7) ∗
       ptsTo (p + 10#64) dq (leBytes16 w5) ∗
       ptsTo (p + 6#64) dq (leBytes16 w3) ∗
       ptsTo (p + 12#64) dq (leBytes16 w6) ∗
       ptsTo (p + 2#64) dq (leBytes16 w1) ∗
       ptsTo (p + 4#64) dq (leBytes16 w2) ∗
       ptsTo p dq (leBytes16 w0)) := by
  rw [ptsTo_32_split16]
  sep_perm

/-- AAPCS64 contract for `PortableVector::deserialize_5(bytes: &[u8]) -> PortableVector` (`x8` sret). -/
@[expose] def deserialize5Spec (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜10 ≤ rb.x1.toNat⌝ ∗
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
    ptsTo rb.x8 .full (deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)

theorem deserialize5Spec_frameX16 (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem deserialize5Spec_frameX30 (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

meta partial def collectRhsFullPtsTo (e : Lean.Expr) :
    Lean.MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let c := (← Lean.instantiateMVars e).cleanupAnnotations
  if c.isAppOfArity ``Carbon.sepConj 2 then
    return (← collectRhsFullPtsTo (c.getArg! 0)) ++ (← collectRhsFullPtsTo (c.getArg! 1))
  if c.isAppOfArity ``Carbon.sepExists 2 then
    return (← collectRhsFullPtsTo (c.getArg! 1))
  if let .lam _ _ body _ := c then
    return (← collectRhsFullPtsTo body).filter fun (a, v) => !a.hasLooseBVars && !v.hasLooseBVars
  if c.isAppOfArity ``Carbon.ptsTo 3 then
    if !(c.getArg! 0).hasLooseBVars && !(c.getArg! 2).hasLooseBVars then
      return #[(c.getArg! 0, c.getArg! 2)]
  return #[]

meta partial def rewriteLhsFullPtsTo (e : Lean.Expr)
    (rhsPts : Array (Lean.Expr × Lean.Expr)) :
    Lean.MetaM (Lean.Expr × Lean.Expr × List Lean.MVarId) := do
  let c := (← Lean.instantiateMVars e).cleanupAnnotations
  if c.isAppOfArity ``Carbon.sepConj 2 then
    let a := c.getArg! 0
    let b := c.getArg! 1
    let (a', ha, gs1) ← rewriteLhsFullPtsTo a rhsPts
    let (b', hb, gs2) ← rewriteLhsFullPtsTo b rhsPts
    let eqPrf ← Lean.Meta.mkCongr (← Lean.Meta.mkCongrArg (Lean.mkConst ``Carbon.sepConj) ha) hb
    return (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) a' b', eqPrf, gs1 ++ gs2)
  if c.isAppOfArity ``Carbon.ptsTo 3 then
    let addrL := c.getArg! 0
    let dqL := c.getArg! 1
    let valL := c.getArg! 2
    if (← Lean.Meta.withNewMCtxDepth <| Lean.Meta.isDefEq dqL (Lean.mkConst ``Dfrac.full)) then
      for (addrR, valR) in rhsPts do
        if (← Lean.Meta.withNewMCtxDepth <| Lean.Meta.isDefEq addrL addrR) then
          if valL == valR then
            return (e, ← Lean.Meta.mkEqRefl e, [])
          let eqTy ← Lean.Meta.mkEq valL valR
          let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar eqTy
          let ptsFn := Lean.mkApp2 (Lean.mkConst ``Carbon.ptsTo) addrL dqL
          let eqPrf ← Lean.Meta.mkCongrArg ptsFn m
          return (Lean.mkApp ptsFn valR, eqPrf, [m.mvarId!])
  return (e, ← Lean.Meta.mkEqRefl e, [])

local elab "equate_reaches_ptsTo" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let gTy := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  unless gTy.isAppOfArity ``Carbon.Reaches 4 do
    Lean.Meta.throwTacticEx `equate_reaches_ptsTo g "expected `Reaches onExit pc P post` goal"
  let onExit := gTy.getArg! 0
  let pc := gTy.getArg! 1
  let lhs := gTy.getArg! 2
  let post := gTy.getArg! 3
  let rhsPts ← collectRhsFullPtsTo post
  let (lhs', hEq, valGoals) ← rewriteLhsFullPtsTo lhs rhsPts
  let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
    (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc lhs' post)
  let hEnt := Lean.mkApp3 (Lean.mkConst ``Carbon.Entails.of_eq) lhs lhs' hEq
  g.assign (Lean.mkApp7 (Lean.mkConst ``Carbon.Reaches.mono_pre) onExit pc lhs lhs' post hEnt mNext)
  Lean.Elab.Tactic.replaceMainGoal (mNext.mvarId! :: valGoals)

private theorem deser5_lane0 (b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 133143986207#64))) =
    BitVec.zeroExtend 16 (b &&& 31#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane1 (a b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 5)))) &&&
              ~~~(3#64 <<< 3) |||
            (BitVec.zeroExtend 64 b &&& 3#64) <<< 3))) =
    BitVec.zeroExtend 16 (a >>> 5) ||| BitVec.zeroExtend 16 (b &&& 3#8) <<< 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane2 (b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 2 &&& 31#64))) =
    BitVec.zeroExtend 16 (b >>> 2 &&& 31#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane3 (a b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 7)))) &&&
              ~~~(15#64 <<< 1) |||
            (BitVec.zeroExtend 64 b &&& 15#64) <<< 1))) =
    BitVec.zeroExtend 16 (a >>> 7) ||| BitVec.zeroExtend 16 (b &&& 15#8) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane4 (a b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 4)))) &&&
              ~~~(1#64 <<< 4) |||
            (BitVec.zeroExtend 64 b &&& 1#64) <<< 4))) =
    BitVec.zeroExtend 16 (a >>> 4) ||| BitVec.zeroExtend 16 (b &&& 1#8) <<< 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane5 (b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 1 &&& 31#64))) =
    BitVec.zeroExtend 16 (b >>> 1 &&& 31#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane6 (a b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a >>> 6)))) &&&
              ~~~(7#64 <<< 2) |||
            (BitVec.zeroExtend 64 b &&& 7#64) <<< 2))) =
    BitVec.zeroExtend 16 (a >>> 6) ||| BitVec.zeroExtend 16 (b &&& 7#8) <<< 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

private theorem deser5_lane7 (b : BitVec 8) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 3))))) =
    BitVec.zeroExtend 16 (b >>> 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r16 <;>
    first | omega | simp

theorem deserialize5_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id)
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl)
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [deserialize5Spec, deserialize5Out, deserialize5Half]
  simp only [List.append_assoc]
  have hpure :
      (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 16 ∗
        (⌜10 ≤ rb.x1.toNat⌝ ∗
          ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
          ptsToUninit rb.x8 32)) =
      (⌜10 ≤ rb.x1.toNat⌝ ∗
        (ptsToUninit rb.x8 32 ∗
          (CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl ∗
            regsOwn rb ∗
            StackBelow rb.sp 16 ∗
            ptsTo rb.x0 dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]))) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun hx1 => ?_
  refine Carbon.Reaches_ptsToUninit_va_bound (by omega) fun hx8 => ?_
  rw [ptsToUninit_32_split16 rb.x8]
  simp only [← List.append_assoc, ptsTo_32_split16]
  sym_stack_alloc 16
  sym_steps
  sym_branch hbr1
  · exfalso; simp [BitVec.le_def] at hbr1; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.le_def] at hbr2; omega
    · sym_steps
      sym_stack_free
      equate_reaches_ptsTo
      · sym_ret
      all_goals
        clear hpure hx1 hx8 hsp_bound hbr1 hbr2 _hsp rb pl onExit dq
        try simp only [ubfm_beq_self, ↓reduceIte]
        try simp only [shift1_1, shift1_2, shift1_3, shift1_4, shift1_5]
        simp only [deser5_lane0, deser5_lane1, deser5_lane2, deser5_lane3,
          deser5_lane4, deser5_lane5, deser5_lane6, deser5_lane7]

theorem deserialize5_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [Carbon.SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom pl)
    (hsym : pl.symAddr deserialize5Sym =
      pl.atomAddr rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom.id := by decide)
    (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    AbiCallOk onExit (pl.symAddr deserialize5Sym) ctx
      (deserialize5Spec dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (deserialize5_atom_ok onExit pl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)


end LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
