/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Kdf.ChainBridge -- proof-setup: allow-public-import

/-!
# Pure RFC 5869 HKDF-Expand Tail Recursion & Byte-Split Helpers (`KdfExpandPure`)

Connects the iterative block-by-block loop of `spqr::kdf::hkdf_to_slice` (`hkdfBlockAt`,
`hkdfExpandTail`) to `CryptoGames.HKDF.hkdfExpand`, `hkdfToSliceUnchecked`, `hkdfToSlice`, and
`spqrHkdfWith` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfExpandPure

open Arm64
open CryptoGames.HMAC (ShaState hmacWith)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoVerification.LibsignalSpqrV1 (
  hkdfMaxOkmLen hkdfExtractBytes hkdfToSliceUnchecked hkdfToSlice hkdfToSlice_of_le
  length_hmacWith spqrHkdfWith
)

/-! ## 1. Iterative `hkdfBlockAt` & `hkdfExpandTail` Equivalence to `hkdfExpand` -/

/-- `0`-indexed HKDF-Expand block `T(k + 1)` (`k = 0` is `T(1) = HMAC(prk, info ++ [1])`;
`k + 1` is `T(k + 2) = HMAC(prk, T(k + 1) ++ info ++ [k + 2])`). -/
@[expose] def hkdfBlockAt (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => hmacWith F prk (info ++ [1#8])
  | k + 1 => hmacWith F prk (hkdfBlockAt F prk info k ++ info ++ [BitVec.ofNat 8 (k + 2)])

theorem length_hkdfBlockAt (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (k : Nat) :
    (hkdfBlockAt F prk info k).length = 32 := by
  cases k <;> simp [hkdfBlockAt, length_hmacWith]

/-- Contiguous slice of `count` HKDF blocks starting at `0`-based index `start`:
`[T(start + 1), ..., T(start + count)]`. -/
@[expose] def hkdfRange (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (start : Nat) : Nat → List (List (BitVec 8))
  | 0 => []
  | count + 1 => hkdfBlockAt F prk info start :: hkdfRange F prk info (start + 1) count

theorem hkdfRange_append_one (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (start count : Nat) :
    hkdfRange F prk info start (count + 1) =
      hkdfRange F prk info start count ++ [hkdfBlockAt F prk info (start + count)] := by
  induction count generalizing start with
  | zero => simp [hkdfRange]
  | succ n ih =>
    change hkdfBlockAt F prk info start :: hkdfRange F prk info (start + 1) (n + 1) =
      hkdfBlockAt F prk info start :: (hkdfRange F prk info (start + 1) n ++
        [hkdfBlockAt F prk info (start + (n + 1))])
    rw [ih (start + 1), show start + 1 + n = start + (n + 1) by omega]

theorem hkdfBlocks_eq_hkdfRange (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) :
    ∀ n : Nat, hkdfBlocks F prk info n = hkdfRange F prk info 0 n
  | 0 => rfl
  | 1 => by simp [hkdfBlocks, hkdfRange, hkdfBlockAt]
  | n + 2 => by
    have ih := hkdfBlocks_eq_hkdfRange F prk info (n + 1)
    change hkdfBlocks F prk info (n + 1) ++
      [hmacWith F prk (((hkdfBlocks F prk info (n + 1)).getLastD []) ++ info ++
        [BitVec.ofNat 8 (n + 2)])] = hkdfRange F prk info 0 (n + 2)
    rw [ih, hkdfRange_append_one F prk info 0 n, List.getLastD_concat]
    rw [hkdfRange_append_one F prk info 0 (n + 1), hkdfRange_append_one F prk info 0 n]
    simp [hkdfBlockAt, List.append_assoc]

/-- Tail output of `rem` bytes starting at `0`-based block `ctr`. -/
@[expose] def hkdfExpandTail (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (ctr rem : Nat) : List (BitVec 8) :=
  if rem = 0 then []
  else
    let step := min rem 32
    (hkdfBlockAt F prk info ctr).take step ++
      hkdfExpandTail F prk info (ctr + 1) (rem - step)
termination_by rem
decreasing_by omega

theorem hkdfExpandTail_zero (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (ctr : Nat) :
    hkdfExpandTail F prk info ctr 0 = [] := by
  rw [hkdfExpandTail]; simp

theorem hkdfExpandTail_pos (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (ctr : Nat) {rem : Nat} (h : 0 < rem) :
    hkdfExpandTail F prk info ctr rem =
      (hkdfBlockAt F prk info ctr).take (min rem 32) ++
        hkdfExpandTail F prk info (ctr + 1) (rem - min rem 32) := by
  conv => lhs; rw [hkdfExpandTail]
  have hne : rem ≠ 0 := by omega
  simp [hne]

theorem length_hkdfExpandTail (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (ctr rem : Nat) :
    (hkdfExpandTail F prk info ctr rem).length = rem := by
  induction rem using Nat.strongRecOn generalizing ctr with
  | ind rem ih =>
    by_cases hz : rem = 0
    · subst hz; simp [hkdfExpandTail_zero]
    · rw [hkdfExpandTail_pos F prk info ctr (by omega), List.length_append, List.length_take,
        length_hkdfBlockAt, ih (rem - min rem 32) (by omega) (ctr + 1)]
      omega

theorem hkdfExpandTail_eq_range_take (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) :
    ∀ (rem ctr : Nat),
      hkdfExpandTail F prk info ctr rem =
        ((hkdfRange F prk info ctr ((rem + 31) / 32)).flatten).take rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ctr
    by_cases hz : rem = 0
    · subst hz; simp [hkdfExpandTail_zero, hkdfRange]
    · rw [hkdfExpandTail_pos F prk info ctr (by omega)]
      by_cases hle : rem ≤ 32
      · have hdiv : (rem + 31) / 32 = 1 := by omega
        have hmin : min rem 32 = rem := by omega
        rw [hdiv, hmin, Nat.sub_self, hkdfExpandTail_zero, List.append_nil]
        simp [hkdfRange]
      · have hmin : min rem 32 = 32 := by omega
        have hdiv : (rem + 31) / 32 = (rem - 32 + 31) / 32 + 1 := by omega
        rw [hmin, hdiv, hkdfRange, List.flatten_cons,
          List.take_of_length_le (by rw [length_hkdfBlockAt]),
          ih (rem - 32) (by omega) (ctr + 1)]
        have hlen := length_hkdfBlockAt F prk info ctr
        have ht32 : (hkdfBlockAt F prk info ctr).take rem = hkdfBlockAt F prk info ctr :=
          List.take_of_length_le (by rw [hlen]; omega)
        have htake := List.take_append (l₁ := hkdfBlockAt F prk info ctr)
          (l₂ := (hkdfRange F prk info (ctr + 1) ((rem - 32 + 31) / 32)).flatten) (i := rem)
        rw [ht32, hlen] at htake
        exact htake.symm

theorem hkdfExpandTail_zero_eq_hkdfExpand (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (okmLen : Nat) :
    hkdfExpandTail F prk info 0 okmLen = hkdfExpand F prk info okmLen := by
  rw [hkdfExpandTail_eq_range_take, hkdfExpand, hkdfBlocks_eq_hkdfRange]

theorem hkdfToSliceUnchecked_eq_expandTail (F : ShaState → List (BitVec 8) → ShaState)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat) :
    hkdfToSliceUnchecked F salt ikm info okmLen =
      hkdfExpandTail F (hkdfExtractBytes F salt ikm) info 0 okmLen :=
  (hkdfExpandTail_zero_eq_hkdfExpand F (hkdfExtractBytes F salt ikm) info okmLen).symm

theorem hkdfToSlice_eq_ok_spqrHkdfWith (F : ShaState → List (BitVec 8) → ShaState)
    (salt ikm info : List (BitVec 8)) {okmLen : Nat} (h : okmLen ≤ hkdfMaxOkmLen) :
    hkdfToSlice F salt ikm info okmLen = .ok (spqrHkdfWith F salt ikm info okmLen) :=
  hkdfToSlice_of_le F salt ikm info h

/-! ## 2. Arithmetic & Bit-Level Helpers for `hkdf_to_slice` -/

theorem okmLen_add_neg8161_ge {okmLen : Nat} (h1 : 1 ≤ okmLen) (hle : okmLen ≤ hkdfMaxOkmLen) :
    0xffffffffffffe020#64 ≤ BitVec.ofNat 64 okmLen + 0xffffffffffffe01f#64 := by
  dsimp [hkdfMaxOkmLen] at hle
  have hokm : (BitVec.ofNat 64 okmLen).toNat = okmLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : okmLen < 2 ^ 64)]
  have h1f : (0xffffffffffffe01f#64 : BitVec 64).toNat = 2 ^ 64 - 8161 := rfl
  have h20 : (0xffffffffffffe020#64 : BitVec 64).toNat = 2 ^ 64 - 8160 := rfl
  rw [BitVec.le_def, BitVec.toNat_add, hokm, h1f, h20, Nat.mod_eq_of_lt (by omega)]; omega

theorem okmLen_zero_add_neg8161_lt :
    ¬ (0xffffffffffffe020#64 ≤ (0#64 : BitVec 64) + 0xffffffffffffe01f#64) := by decide

theorem csel_min32 {rem : Nat} (hrem : rem < 2 ^ 64) :
    (if BitVec.ofNat 64 rem < 32#64 then BitVec.ofNat 64 rem else 32#64) =
      BitVec.ofNat 64 (min rem 32) := by
  have hrem_nat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem]
  by_cases h : rem < 32
  · have hbv : BitVec.ofNat 64 rem < 32#64 := by
      rw [BitVec.lt_def, hrem_nat]; change rem < 32; exact h
    have hm : min rem 32 = rem := by omega
    simp [hbv, hm]
  · have hbv : ¬ (BitVec.ofNat 64 rem < 32#64) := by
      rw [BitVec.lt_def, hrem_nat]; change ¬ (rem < 32); omega
    have hm : min rem 32 = 32 := by omega
    simp [hbv, hm]

theorem add_w_ctr1 (ctr : Nat) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 ctr) + 1#32)) =
      BitVec.ofNat 8 (ctr + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

end LibsignalBinary.Proofs.Spqr.KdfExpandPure
