/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure CityHash64 Model for LLVM 22 `libc++` `std::__1::__hash_memory`

ISA-free pure functional specification of LLVM `22.1.8` `libc++`
`std::__1::__hash_memory` / `std::__1::__murmur2_or_cityhash<size_t, 64>`
(CityHash64 ABI v1, `<__functional/hash.h>`):

1. **Constants & Primitives**: `cityK0`, `cityK1`, `cityK2`, `cityK3`, `cityMul`,
   `rotr64`, `shiftMix`, `hashLen16`, little-endian byte decoders `loadLE32` and
   `loadLE64`, and 32-byte weak mixers `weakHashLen32WithSeeds` / `weakHashLen32At`.
2. **Length-Dispatched Branches**: `cityHashLen0to16` (preserving ABI v1 32-bit
   wrap on `a32 <<< 3` for `4 ≤ len ≤ 8`), `cityHashLen17to32`, `cityHashLen33to64`,
   tail-recursive 64-byte chunk loop `cityHashLoopStep` / `cityHashLoop` /
   `cityHashLenGt64`, and top-level `cityHash64`.
3. **Unfolding & Byte-Indexing Lemmas**: branch specialization lemmas
   (`cityHash64_eq_len*`), loop step equations (`cityHashLoop_zero`,
   `cityHashLoop_succ`), rotation bridge (`rotr64_eq_rotateRight`), and little-endian
   indexing bridges (`loadLE32_eq_bytes`, `loadLE64_eq_bytes`, `loadLE32_eq_or`,
   `loadLE64_eq_or`).
4. **Differential Test Vectors**: kernel-checked `decide` theorems covering every
   length regime (`0` through `200`, including high-bit 32-bit shift wrap) matched
   against LLVM `22.1.8` `functional.cpp` compiled for AArch64.

Imports only Lean's prelude (`Init`); zero `Arm64` or `ProofLib` dependencies.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. CityHash64 Constants & Core Primitives -/

/-- Prime constant `k0` from `<__functional/hash.h>`. -/
@[expose] def cityK0 : BitVec 64 := 0xc3a5c85c97cb3127#64

/-- Prime constant `k1` from `<__functional/hash.h>`. -/
@[expose] def cityK1 : BitVec 64 := 0xb492b66fbe98f273#64

/-- Prime constant `k2` from `<__functional/hash.h>`. -/
@[expose] def cityK2 : BitVec 64 := 0x9ae16a3b2f90404f#64

/-- Prime constant `k3` from `<__functional/hash.h>`. -/
@[expose] def cityK3 : BitVec 64 := 0xc949d7c7509e6557#64

/-- Murmur-derived multiplier `mul` in `__hash_len_16`. -/
@[expose] def cityMul : BitVec 64 := 0x9ddfea08eb382d69#64

/-- Exact `__rotate` from `<__functional/hash.h>`. -/
@[expose] def rotr64 (val : BitVec 64) (shift : Nat) : BitVec 64 :=
  if shift == 0 then val else (val >>> shift) ||| (val <<< (64 - shift))

/-- Exact `__shift_mix` from `<__functional/hash.h>`. -/
@[expose] def shiftMix (val : BitVec 64) : BitVec 64 :=
  val ^^^ (val >>> 47)

/-- Exact `__hash_len_16` from `<__functional/hash.h>`. -/
@[expose] def hashLen16 (u v : BitVec 64) : BitVec 64 :=
  let a := (u ^^^ v) * cityMul
  let a := a ^^^ (a >>> 47)
  let b := (v ^^^ a) * cityMul
  let b := b ^^^ (b >>> 47)
  b * cityMul

/-- Little-endian 32-bit word decoded from `bs` at byte offset `off` (0-padded). -/
@[expose] def loadLE32 (bs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  (bs.getD (off + 3) 0#8) ++ (bs.getD (off + 2) 0#8) ++
  (bs.getD (off + 1) 0#8) ++ (bs.getD off 0#8)

/-- Little-endian 64-bit doubleword decoded from `bs` at byte offset `off` (0-padded). -/
@[expose] def loadLE64 (bs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (loadLE32 bs (off + 4)) ++ (loadLE32 bs off)

/-- Exact 6-argument `__weak_hash_len_32_with_seeds` from `<__functional/hash.h>`. -/
@[expose] def weakHashLen32WithSeeds (w x y z a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let a1 := a + w
  let b1 := rotr64 (b + a1 + z) 21
  let c := a1
  let a2 := a1 + x + y
  let b2 := b1 + rotr64 a2 44
  (a2 + z, b2 + c)

/-- Exact pointer-offset `__weak_hash_len_32_with_seeds` from `<__functional/hash.h>`. -/
@[expose] def weakHashLen32At (bs : List (BitVec 8)) (off : Nat) (a b : BitVec 64) :
    BitVec 64 × BitVec 64 :=
  weakHashLen32WithSeeds
    (loadLE64 bs off)
    (loadLE64 bs (off + 8))
    (loadLE64 bs (off + 16))
    (loadLE64 bs (off + 24))
    a b

/-! ## 2. Length-Dispatched CityHash64 Branches -/

/-- Exact `__hash_len_0_to_16` (ABI v1: `a32 <<< 3` wraps in `uint32_t` before
    zero-extending to 64 bits for `4 ≤ len ≤ 8`). -/
@[expose] def cityHashLen0to16 (bs : List (BitVec 8)) : BitVec 64 :=
  let len := bs.length
  let len64 : BitVec 64 := BitVec.ofNat 64 len
  if 8 < len then
    let a := loadLE64 bs 0
    let b := loadLE64 bs (len - 8)
    hashLen16 a (rotr64 (b + len64) len) ^^^ b
  else if 4 ≤ len then
    let a32 : BitVec 32 := loadLE32 bs 0
    let b32 : BitVec 32 := loadLE32 bs (len - 4)
    hashLen16 (len64 + (a32 <<< 3).zeroExtend 64) (b32.zeroExtend 64)
  else if 0 < len then
    let a := (bs.getD 0 0#8).zeroExtend 64
    let b := (bs.getD (len / 2) 0#8).zeroExtend 64
    let c := (bs.getD (len - 1) 0#8).zeroExtend 64
    let y := a + (b <<< 8)
    let z := len64 + (c <<< 2)
    shiftMix ((y * cityK2) ^^^ (z * cityK3)) * cityK2
  else
    cityK2

/-- Exact `__hash_len_17_to_32` from `<__functional/hash.h>`. -/
@[expose] def cityHashLen17to32 (bs : List (BitVec 8)) : BitVec 64 :=
  let len := bs.length
  let len64 : BitVec 64 := BitVec.ofNat 64 len
  let a := loadLE64 bs 0 * cityK1
  let b := loadLE64 bs 8
  let c := loadLE64 bs (len - 8) * cityK2
  let d := loadLE64 bs (len - 16) * cityK0
  hashLen16
    (rotr64 (a - b) 43 + rotr64 c 30 + d)
    (a + rotr64 (b ^^^ cityK3) 20 - c + len64)

/-- Exact `__hash_len_33_to_64` from `<__functional/hash.h>`. -/
@[expose] def cityHashLen33to64 (bs : List (BitVec 8)) : BitVec 64 :=
  let len := bs.length
  let len64 : BitVec 64 := BitVec.ofNat 64 len
  let z0 := loadLE64 bs 24
  let a0 := loadLE64 bs 0 + (len64 + loadLE64 bs (len - 16)) * cityK0
  let b0 := rotr64 (a0 + z0) 52
  let c0 := rotr64 a0 37
  let a1 := a0 + loadLE64 bs 8
  let c1 := c0 + rotr64 a1 7
  let a2 := a1 + loadLE64 bs 16
  let vf := a2 + z0
  let vs := b0 + rotr64 a2 31 + c1
  let a3 := loadLE64 bs 16 + loadLE64 bs (len - 32)
  let z1 := z0 + loadLE64 bs (len - 8)
  let b1 := rotr64 (a3 + z1) 52
  let c2 := rotr64 a3 37
  let a4 := a3 + loadLE64 bs (len - 24)
  let c3 := c2 + rotr64 a4 7
  let a5 := a4 + loadLE64 bs (len - 16)
  let wf := a5 + z1
  let ws := b1 + rotr64 a5 31 + c3
  let r := shiftMix ((vf + ws) * cityK2 + (wf + vs) * cityK0)
  shiftMix (r * cityK0 + vs) * cityK2

/-- One 64-byte chunk iteration of the `len > 64` loop (including `std::swap(z, x)`). -/
@[expose] def cityHashLoopStep (bs : List (BitVec 8)) (pos : Nat)
    (x y z v0 v1 w0 w1 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let x1 := rotr64 (x + y + v0 + loadLE64 bs (pos + 8)) 37 * cityK1
  let y1 := rotr64 (y + v1 + loadLE64 bs (pos + 48)) 42 * cityK1
  let x2 := x1 ^^^ w1
  let y2 := y1 + v0 + loadLE64 bs (pos + 40)
  let z1 := rotr64 (z + w0) 33 * cityK1
  let (v0', v1') := weakHashLen32At bs pos (v1 * cityK1) (x2 + w0)
  let (w0', w1') := weakHashLen32At bs (pos + 32) (z1 + w1) (y2 + loadLE64 bs (pos + 16))
  (z1, y2, x2, v0', v1', w0', w1')

/-- Generic `steps`-iteration tail-recursive 64-byte chunk stepper. -/
@[expose] def iter64 {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | 0, _, st => st
  | steps' + 1, pos, st => iter64 step steps' (pos + 64) (step pos st)

/-- Tail-recursive `steps`-iteration loop processing 64-byte chunks starting at `pos`. -/
@[expose] def cityHashLoop (bs : List (BitVec 8)) (pos steps : Nat)
    (x y z v0 v1 w0 w1 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  iter64
    (fun p st =>
      cityHashLoopStep bs p
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2)
    steps pos (x, y, z, v0, v1, w0, w1)

/-- Exact `len > 64` path of `__murmur2_or_cityhash<size_t, 64>::operator()`. -/
@[expose] def cityHashLenGt64 (bs : List (BitVec 8)) : BitVec 64 :=
  let len := bs.length
  let len64 : BitVec 64 := BitVec.ofNat 64 len
  let x0 := loadLE64 bs (len - 40)
  let y0 := loadLE64 bs (len - 16) + loadLE64 bs (len - 56)
  let z0 := hashLen16 (loadLE64 bs (len - 48) + len64) (loadLE64 bs (len - 24))
  let (v0, v1) := weakHashLen32At bs (len - 64) len64 z0
  let (w0, w1) := weakHashLen32At bs (len - 32) (y0 + cityK1) x0
  let x1 := x0 * cityK1 + loadLE64 bs 0
  let steps := (len - 1) / 64
  let (xf, yf, zf, v0f, v1f, w0f, w1f) := cityHashLoop bs 0 steps x1 y0 z0 v0 v1 w0 w1
  hashLen16
    (hashLen16 v0f w0f + shiftMix yf * cityK1 + zf)
    (hashLen16 v1f w1f + xf)

/-- Top-level CityHash64 model matching LLVM 22 `libc++` `std::__1::__hash_memory`. -/
@[expose] def cityHash64 (bs : List (BitVec 8)) : BitVec 64 :=
  let len := bs.length
  if len ≤ 32 then
    if len ≤ 16 then
      cityHashLen0to16 bs
    else
      cityHashLen17to32 bs
  else if len ≤ 64 then
    cityHashLen33to64 bs
  else
    cityHashLenGt64 bs

/-! ## 3. Pure Unfolding, Rotation, & Byte-Indexing Lemmas -/

private theorem getLsbD_false_of_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false := by
  cases hb : x.getLsbD i
  · rfl
  · exact absurd (BitVec.lt_of_getLsbD hb) (by omega)

theorem rotr64_eq_rotateRight (val : BitVec 64) (shift : Nat) (h : shift < 64) :
    rotr64 val shift = val.rotateRight shift := by
  unfold rotr64
  by_cases hs : shift = 0
  · subst hs
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [hi]
  · have hs_bne : (shift == 0) = false := beq_false_of_ne hs
    have hmod : shift % 64 = shift := Nat.mod_eq_of_lt h
    simp only [hs_bne, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getElem_rotateRight, hmod]
    by_cases hlt : i < 64 - shift
    · have h1 : i + shift < 64 := by omega
      have hcomm : shift + i = i + shift := Nat.add_comm shift i
      simp [hlt, h1, hcomm]
    · have hge : 64 ≤ shift + i := by omega
      simp [hlt, getLsbD_false_of_ge val hge]

theorem iter64_succ {α : Type} (step : Nat → α → α) (n pos : Nat) (st : α) :
    iter64 step (n + 1) pos st = iter64 step n (pos + 64) (step pos st) := rfl

theorem cityHashLoop_zero (bs : List (BitVec 8)) (pos : Nat)
    (x y z v0 v1 w0 w1 : BitVec 64) :
    cityHashLoop bs pos 0 x y z v0 v1 w0 w1 = (x, y, z, v0, v1, w0, w1) := rfl

private theorem prod7_eq {α : Type} (f : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 → α) (st) :
    f st = let (x', y', z', v0', v1', w0', w1') := st; f (x', y', z', v0', v1', w0', w1') := by
  rcases st with ⟨x', y', z', v0', v1', w0', w1'⟩
  rfl

theorem cityHashLoop_succ (bs : List (BitVec 8)) (pos steps : Nat)
    (x y z v0 v1 w0 w1 : BitVec 64) :
    cityHashLoop bs pos (steps + 1) x y z v0 v1 w0 w1 =
      let (x', y', z', v0', v1', w0', w1') := cityHashLoopStep bs pos x y z v0 v1 w0 w1
      cityHashLoop bs (pos + 64) steps x' y' z' v0' v1' w0' w1' :=
  (iter64_succ
    (fun p st =>
      cityHashLoopStep bs p
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2)
    steps pos (x, y, z, v0, v1, w0, w1)).trans
  (prod7_eq
    (iter64
      (fun p st =>
        cityHashLoopStep bs p
          st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2)
      steps (pos + 64))
    (cityHashLoopStep bs pos x y z v0 v1 w0 w1))

theorem cityHash64_eq_len0 {bs : List (BitVec 8)} (h : bs.length = 0) :
    cityHash64 bs = cityK2 := by
  simp [cityHash64, cityHashLen0to16, h]

theorem cityHash64_eq_len1to3 {bs : List (BitVec 8)}
    (hlo : 0 < bs.length) (hhi : bs.length < 4) :
    cityHash64 bs =
      let len := bs.length
      let len64 : BitVec 64 := BitVec.ofNat 64 len
      let a := (bs.getD 0 0#8).zeroExtend 64
      let b := (bs.getD (len / 2) 0#8).zeroExtend 64
      let c := (bs.getD (len - 1) 0#8).zeroExtend 64
      let y := a + (b <<< 8)
      let z := len64 + (c <<< 2)
      shiftMix ((y * cityK2) ^^^ (z * cityK3)) * cityK2 := by
  simp [cityHash64, cityHashLen0to16, show bs.length ≤ 32 by omega, show bs.length ≤ 16 by omega,
    show ¬ (8 < bs.length) by omega, show ¬ (4 ≤ bs.length) by omega, hlo]

theorem cityHash64_eq_len4to8 {bs : List (BitVec 8)}
    (hlo : 4 ≤ bs.length) (hhi : bs.length ≤ 8) :
    cityHash64 bs =
      let len := bs.length
      let len64 : BitVec 64 := BitVec.ofNat 64 len
      let a32 : BitVec 32 := loadLE32 bs 0
      let b32 : BitVec 32 := loadLE32 bs (len - 4)
      hashLen16 (len64 + (a32 <<< 3).zeroExtend 64) (b32.zeroExtend 64) := by
  simp [cityHash64, cityHashLen0to16, show bs.length ≤ 32 by omega, show bs.length ≤ 16 by omega,
    show ¬ (8 < bs.length) by omega, hlo]

theorem cityHash64_eq_len9to16 {bs : List (BitVec 8)}
    (hlo : 8 < bs.length) (hhi : bs.length ≤ 16) :
    cityHash64 bs =
      let len := bs.length
      let len64 : BitVec 64 := BitVec.ofNat 64 len
      let a := loadLE64 bs 0
      let b := loadLE64 bs (len - 8)
      hashLen16 a (rotr64 (b + len64) len) ^^^ b := by
  simp [cityHash64, cityHashLen0to16, show bs.length ≤ 32 by omega, hhi, hlo]

theorem cityHash64_eq_len17to32 {bs : List (BitVec 8)}
    (hlo : 16 < bs.length) (hhi : bs.length ≤ 32) :
    cityHash64 bs = cityHashLen17to32 bs := by
  simp [cityHash64, hhi, show ¬ (bs.length ≤ 16) by omega]

theorem cityHash64_eq_len33to64 {bs : List (BitVec 8)}
    (hlo : 32 < bs.length) (hhi : bs.length ≤ 64) :
    cityHash64 bs = cityHashLen33to64 bs := by
  simp [cityHash64, show ¬ (bs.length ≤ 32) by omega, hhi]

theorem cityHash64_eq_lenGt64 {bs : List (BitVec 8)}
    (hlo : 64 < bs.length) :
    cityHash64 bs = cityHashLenGt64 bs := by
  simp [cityHash64, show ¬ (bs.length ≤ 32) by omega, show ¬ (bs.length ≤ 64) by omega]

/-- Unfold `loadLE32` to exact indexed bytes when `[off, off + 4)` is in bounds. -/
theorem loadLE32_eq_bytes (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    loadLE32 bs off =
      bs[off + 3] ++ bs[off + 2] ++ bs[off + 1] ++ bs[off] := by
  unfold loadLE32
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : off + 3 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
    List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
    List.getElem?_eq_getElem (by omega : off < bs.length)]

/-- Unfold `loadLE64` to exact indexed bytes when `[off, off + 8)` is in bounds. -/
theorem loadLE64_eq_bytes (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    loadLE64 bs off =
      (bs[off + 7] ++ bs[off + 6] ++ bs[off + 5] ++ bs[off + 4]) ++
      (bs[off + 3] ++ bs[off + 2] ++ bs[off + 1] ++ bs[off]) := by
  unfold loadLE64
  rw [loadLE32_eq_bytes bs (off + 4) (by omega), loadLE32_eq_bytes bs off (by omega)]

/-- Shift-and-OR form of `loadLE32`. -/
theorem loadLE32_eq_or (bs : List (BitVec 8)) (off : Nat) :
    loadLE32 bs off =
      ((bs.getD off 0#8).zeroExtend 32) |||
      ((bs.getD (off + 1) 0#8).zeroExtend 32 <<< 8) |||
      ((bs.getD (off + 2) 0#8).zeroExtend 32 <<< 16) |||
      ((bs.getD (off + 3) 0#8).zeroExtend 32 <<< 24) := by
  unfold loadLE32
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · rw [getLsbD_false_of_ge (bs.getD off 0#8) (by omega)]
      simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · rw [getLsbD_false_of_ge (bs.getD off 0#8) (by omega),
          getLsbD_false_of_ge (bs.getD (off + 1) 0#8) (by omega)]
        simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega,
          show i - 16 < 8 by omega, show i - 8 - 8 = i - 16 by omega]
      · rw [getLsbD_false_of_ge (bs.getD off 0#8) (by omega),
          getLsbD_false_of_ge (bs.getD (off + 1) 0#8) (by omega),
          getLsbD_false_of_ge (bs.getD (off + 2) 0#8) (by omega)]
        simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega,
          show ¬ (i - 8 - 8 < 8) by omega, show i - 24 < 8 by omega,
          show i - 8 - 8 - 8 = i - 24 by omega]

/-- Shift-and-OR form of `loadLE64`. -/
theorem loadLE64_eq_or (bs : List (BitVec 8)) (off : Nat) :
    loadLE64 bs off =
      ((loadLE32 bs off).zeroExtend 64) |||
      ((loadLE32 bs (off + 4)).zeroExtend 64 <<< 32) := by
  unfold loadLE64
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub : i - 32 < 32 := by omega
    have hge : 32 ≤ i := by omega
    simp [h32, hsub, getLsbD_false_of_ge (loadLE32 bs off) hge]

/-! ## 4. Differential Test Vectors (Matched Against LLVM 22 AArch64 `functional.cpp`) -/

/-- Deterministic byte sequence generator used by differential test vectors. -/
@[expose] def cityHashTestSeq (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (i * 37 + 13)

theorem cityHash64_test_len0 : cityHash64 [] = 0x9ae16a3b2f90404f#64 := by decide
theorem cityHash64_test_len1 : cityHash64 [0x42#8] = 0xc3656765f0d2fe50#64 := by decide
theorem cityHash64_test_len2 : cityHash64 [0x01#8, 0xfe#8] = 0xf05705d593a8fbef#64 := by decide
theorem cityHash64_test_len3 : cityHash64 [0xde#8, 0xad#8, 0xbe#8] = 0x2586a2e15c3f9605#64 := by decide
theorem cityHash64_test_len4_lo :
    cityHash64 [0x01#8, 0x02#8, 0x03#8, 0x04#8] = 0x040af8adc45a80fa#64 := by decide
/-- Exercises ABI v1 32-bit wrap on `a32 <<< 3` for `4 ≤ len ≤ 8`. -/
theorem cityHash64_test_len4_ff :
    cityHash64 [0xff#8, 0xff#8, 0xff#8, 0xff#8] = 0xfbd9b98714adaeb5#64 := by decide
theorem cityHash64_test_len4_hi :
    cityHash64 [0x12#8, 0x34#8, 0x56#8, 0xe0#8] = 0x519613dcc538fb9d#64 := by decide
theorem cityHash64_test_len5_hi :
    cityHash64 [0x01#8, 0x23#8, 0x45#8, 0x89#8, 0xab#8] = 0x57b0f525b5b7aec5#64 := by decide
theorem cityHash64_test_len8_hi :
    cityHash64 [0xf0#8, 0xe1#8, 0xd2#8, 0xc3#8, 0xb4#8, 0xa5#8, 0x96#8, 0x87#8] =
      0xb62b4ab670c01329#64 := by decide
theorem cityHash64_test_len9 : cityHash64 (cityHashTestSeq 9) = 0x4bbfe8b02aa7ed20#64 := by decide
theorem cityHash64_test_len12 : cityHash64 (cityHashTestSeq 12) = 0x55ffd1f078fd07cc#64 := by decide
theorem cityHash64_test_len16 : cityHash64 (cityHashTestSeq 16) = 0x2a64fa8d2807757f#64 := by decide
theorem cityHash64_test_len17 : cityHash64 (cityHashTestSeq 17) = 0x97e2f29f8e852595#64 := by decide
theorem cityHash64_test_len24 : cityHash64 (cityHashTestSeq 24) = 0xf700dca92a44a46e#64 := by decide
theorem cityHash64_test_len32 : cityHash64 (cityHashTestSeq 32) = 0xb50cc3da5d288b71#64 := by decide
theorem cityHash64_test_len33 : cityHash64 (cityHashTestSeq 33) = 0xa2cd45c528416bfc#64 := by decide
theorem cityHash64_test_len48 : cityHash64 (cityHashTestSeq 48) = 0x621972774c99534d#64 := by decide
theorem cityHash64_test_len64 : cityHash64 (cityHashTestSeq 64) = 0x8143a8d2e2a9f40a#64 := by decide
theorem cityHash64_test_len65 : cityHash64 (cityHashTestSeq 65) = 0xf040b46fc8b7e6f8#64 := by decide
theorem cityHash64_test_len100 : cityHash64 (cityHashTestSeq 100) = 0x64eadd79d80c7f68#64 := by decide
theorem cityHash64_test_len128 : cityHash64 (cityHashTestSeq 128) = 0xa3c473f0700a97c1#64 := by decide
theorem cityHash64_test_len129 : cityHash64 (cityHashTestSeq 129) = 0x7bc94584ee9b8cb2#64 := by decide
theorem cityHash64_test_len200 : cityHash64 (cityHashTestSeq 200) = 0x2f7253293c0990cd#64 := by decide

end VerifiedLibraries.Libcxx.Pure
