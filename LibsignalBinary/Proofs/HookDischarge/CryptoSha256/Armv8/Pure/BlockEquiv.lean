/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.OpsEquiv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge

/-!
# Single-Block & Multi-Block ARMv8 Hardware SHA-256 Equivalence (`CryptoSha256.Armv8.Pure.BlockEquiv`)

Proves end-to-end equivalence between `armv8Sha256Block128` (and its multi-block fold
`armv8Sha256FoldBlocks` over `CryptoGames.HMAC.chunks64`) and the FIPS 180-4 SHA-256 block
compression functions `Sha256Math.sha256CompressState` and
`CryptoVerification.LibsignalSpqrV1.sha256Compress`, both on packed `(abcd, efgh)` 128-bit register
pairs and on 32-byte little-endian `LibsignalHmac.shaStateBytes` buffers.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.BlockEquiv

open CryptoGames.HMAC (ShaState chunks64)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
  (armv8Sha256Block128 packSha256State128 sha256KQuad sha256QuadStep sha256SchedStep
   shaStateBytes simdAdd4S)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.OpsEquiv
  (bytesToU128LE_shaStateBytes_hi bytesToU128LE_shaStateBytes_lo packSha256State128_bytes
   packSha256State128_eq_packSha256Words8 packSha256WQuad packSha256Words8
   sha256QuadStep_packSha256WQuad sha256Rounds sha256Rounds_zero
   sha256SchedStep_packSha256WQuad shaStateBytes_drop_16 shaStateBytes_take_16
   simdAdd4S_sha256Rounds_64_eq_compressBlock simdRev32_bytesToU128LE_drop16_take16
   simdRev32_bytesToU128LE_drop32_take16 simdRev32_bytesToU128LE_drop48_take16
   simdRev32_bytesToU128LE_take16)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
  (chunks64_eq_map_range sha256CompressState sha256CompressState_toList)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
  (sha256CompressState_apply_eq sha256CompressState_eq_spqrSha256Compress)

export LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.OpsEquiv
  (packSha256State128_bytes bytesToU128LE_shaStateBytes_lo bytesToU128LE_shaStateBytes_hi
   shaStateBytes_take_16 shaStateBytes_drop_16)

/-! ## 1. Single-Block Equivalence (`armv8Sha256Block128` vs `sha256CompressState`) -/

/-- Direct packed-register single-block equivalence between `armv8Sha256Block128` and
`Sha256Math.sha256CompressState` on any 64-byte block `blk`. -/
theorem armv8Sha256Block128_pack_eq (st : CryptoGames.HMAC.ShaState) (blk : List (BitVec 8))
    (hblk : blk.length = 64) :
    armv8Sha256Block128 (packSha256State128 st).1 (packSha256State128 st).2 blk =
      packSha256State128 (sha256CompressState st blk) := by
  rw [packSha256State128_eq_packSha256Words8 st,
    packSha256State128_eq_packSha256Words8 (sha256CompressState st blk),
    sha256CompressState_toList]
  have hinit : packSha256Words8 st.toList = packSha256Words8 (sha256Rounds st.toList blk (4 * 0)) := by
    rw [Nat.mul_zero, sha256Rounds_zero]
  conv_lhs => rw [hinit]
  unfold armv8Sha256Block128
  simp +zetaHave only [
    simdRev32_bytesToU128LE_take16 blk hblk,
    simdRev32_bytesToU128LE_drop16_take16 blk hblk,
    simdRev32_bytesToU128LE_drop32_take16 blk hblk,
    simdRev32_bytesToU128LE_drop48_take16 blk hblk,
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 4),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 5),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 6),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 7),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 8),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 9),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 10),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 11),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 12),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 13),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 14),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 15),
    sha256QuadStep_packSha256WQuad]
  simpa only [Nat.reduceMul, sha256Rounds_zero] using
    simdAdd4S_sha256Rounds_64_eq_compressBlock st.toList blk

/-- Existential witness form of single-block equivalence for `armv8Sha256Block128`. -/
theorem armv8Sha256Block128_eq_sha256CompressState
    (st : CryptoGames.HMAC.ShaState) (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    ∃ st' : CryptoGames.HMAC.ShaState,
      st' = Sha256Math.sha256CompressState st blk ∧
      armv8Sha256Block128 (packSha256State128 st).1 (packSha256State128 st).2 blk =
        packSha256State128 st' :=
  ⟨Sha256Math.sha256CompressState st blk, rfl, armv8Sha256Block128_pack_eq st blk hblk⟩

/-- Byte-level single-block equivalence between `armv8Sha256Block128` and
`Sha256Math.sha256CompressState`. -/
theorem armv8Sha256Block128_bytes_eq_sha256CompressState
    (st : CryptoGames.HMAC.ShaState) (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    let (abcd0, efgh0) := packSha256State128 st
    let (abcd1, efgh1) := armv8Sha256Block128 abcd0 efgh0 blk
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 =
      shaStateBytes (Sha256Math.sha256CompressState st blk) := by
  change (let (abcd1, efgh1) :=
    armv8Sha256Block128 (packSha256State128 st).1 (packSha256State128 st).2 blk
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 = _)
  rw [armv8Sha256Block128_pack_eq st blk hblk]
  exact packSha256State128_bytes (Sha256Math.sha256CompressState st blk)

/-- Packed-register single-block corollary for `CryptoVerification.LibsignalSpqrV1.sha256Compress`. -/
theorem armv8Sha256Block128_pack_eq_spqr
    (st : CryptoGames.HMAC.ShaState) (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    armv8Sha256Block128 (packSha256State128 st).1 (packSha256State128 st).2 blk =
      packSha256State128 (sha256Compress st blk) := by
  rw [← sha256CompressState_apply_eq, armv8Sha256Block128_pack_eq st blk hblk]

/-- Byte-level single-block corollary for `CryptoVerification.LibsignalSpqrV1.sha256Compress`. -/
theorem armv8Sha256Block128_bytes_eq_spqrSha256Compress
    (st : CryptoGames.HMAC.ShaState) (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    let (abcd0, efgh0) := packSha256State128 st
    let (abcd1, efgh1) := armv8Sha256Block128 abcd0 efgh0 blk
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 =
      shaStateBytes (sha256Compress st blk) := by
  rw [← sha256CompressState_apply_eq]
  exact armv8Sha256Block128_bytes_eq_sha256CompressState st blk hblk

/-! ## 2. Multi-Block Fold Equivalence (`armv8Sha256FoldBlocks` & `chunks64`) -/

/-- Fold `armv8Sha256Block128` across a list of 64-byte blocks starting from `(abcd, efgh)`. -/
@[expose] def armv8Sha256FoldBlocks (abcd efgh : BitVec 128)
    (blks : List (List (BitVec 8))) : BitVec 128 × BitVec 128 :=
  blks.foldl (fun (a, e) blk => armv8Sha256Block128 a e blk) (abcd, efgh)

@[simp] theorem armv8Sha256FoldBlocks_nil (abcd efgh : BitVec 128) :
    armv8Sha256FoldBlocks abcd efgh [] = (abcd, efgh) := rfl

@[simp] theorem armv8Sha256FoldBlocks_cons (abcd efgh : BitVec 128)
    (blk : List (BitVec 8)) (blks : List (List (BitVec 8))) :
    armv8Sha256FoldBlocks abcd efgh (blk :: blks) =
      let (abcd', efgh') := armv8Sha256Block128 abcd efgh blk
      armv8Sha256FoldBlocks abcd' efgh' blks := rfl

theorem armv8Sha256FoldBlocks_append (abcd efgh : BitVec 128)
    (blks1 blks2 : List (List (BitVec 8))) :
    armv8Sha256FoldBlocks abcd efgh (blks1 ++ blks2) =
      let (abcd', efgh') := armv8Sha256FoldBlocks abcd efgh blks1
      armv8Sha256FoldBlocks abcd' efgh' blks2 := by
  unfold armv8Sha256FoldBlocks
  rw [List.foldl_append]

/-- Fold equivalence over any list of 64-byte blocks `blks`. -/
theorem armv8Sha256FoldBlocks_eq_foldl_of_forall
    (st : CryptoGames.HMAC.ShaState) (blks : List (List (BitVec 8)))
    (hblks : ∀ blk ∈ blks, blk.length = 64) :
    armv8Sha256FoldBlocks (packSha256State128 st).1 (packSha256State128 st).2 blks =
      packSha256State128 (blks.foldl sha256CompressState st) := by
  induction blks generalizing st with
  | nil =>
    simp only [armv8Sha256FoldBlocks_nil, List.foldl_nil, Prod.mk.eta]
  | cons blk blks ih =>
    have hblk : blk.length = 64 := hblks blk List.mem_cons_self
    have hrest : ∀ b ∈ blks, b.length = 64 := fun b hb => hblks b (List.mem_cons_of_mem blk hb)
    rw [armv8Sha256FoldBlocks_cons, armv8Sha256Block128_pack_eq st blk hblk, List.foldl_cons]
    exact ih (sha256CompressState st blk) hrest

theorem length_mem_chunks64 {bs blk : List (BitVec 8)} (h : blk ∈ chunks64 bs) :
    blk.length = 64 := by
  rw [chunks64_eq_map_range, List.mem_map] at h
  rcases h with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  simp only [List.length_take, List.length_drop]
  omega

theorem chunks64_append_of_length64 (blk rest : List (BitVec 8)) (hblk : blk.length = 64) :
    chunks64 (blk ++ rest) = blk :: chunks64 rest := by
  unfold chunks64
  have hdiv : (blk ++ rest).length / 64 = 1 + rest.length / 64 := by
    rw [List.length_append, hblk]; omega
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_cons, List.length_ofFn, hdiv]; omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp [List.take_append_of_le_length (by omega : 64 ≤ blk.length),
        List.take_of_length_le (by omega : blk.length ≤ 64)]
    | succ j =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ]
      rw [show 64 * (j + 1) = blk.length + 64 * j by omega, List.drop_append,
        List.drop_eq_nil_of_le (by omega : blk.length ≤ blk.length + 64 * j), List.nil_append,
        Nat.add_sub_cancel_left]

theorem chunks64_eq_cons_of_le {bs : List (BitVec 8)} (h : 64 ≤ bs.length) :
    chunks64 bs = bs.take 64 :: chunks64 (bs.drop 64) := by
  conv_lhs => rw [← List.take_append_drop 64 bs]
  exact chunks64_append_of_length64 (bs.take 64) (bs.drop 64) (by simp; omega)

/-- Multi-block equivalence of `armv8Sha256FoldBlocks` over `CryptoGames.HMAC.chunks64 bs` (holding
for arbitrary `bs`, and in particular when `bs.length = 64 * n`). -/
theorem armv8Sha256Blocks_eq_foldl
    (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    armv8Sha256FoldBlocks (packSha256State128 st).1 (packSha256State128 st).2 (chunks64 bs) =
      packSha256State128 ((chunks64 bs).foldl sha256CompressState st) :=
  armv8Sha256FoldBlocks_eq_foldl_of_forall st (chunks64 bs) fun _ h => length_mem_chunks64 h

/-- Byte-level `u128ToBytesLE` concatenation corollary for `armv8Sha256FoldBlocks` over
`chunks64 bs` (`Sha256Math.sha256CompressState`). -/
theorem armv8Sha256Blocks_bytes_eq_foldl
    (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    let (abcd0, efgh0) := packSha256State128 st
    let (abcd1, efgh1) := armv8Sha256FoldBlocks abcd0 efgh0 (chunks64 bs)
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 =
      shaStateBytes
        ((chunks64 bs).foldl sha256CompressState st) := by
  change (let (abcd1, efgh1) :=
    armv8Sha256FoldBlocks (packSha256State128 st).1 (packSha256State128 st).2 (chunks64 bs)
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 = _)
  rw [armv8Sha256Blocks_eq_foldl st bs]
  exact packSha256State128_bytes ((chunks64 bs).foldl sha256CompressState st)

/-- Multi-block packed-register corollary for `CryptoVerification.LibsignalSpqrV1.sha256Compress`. -/
theorem armv8Sha256Blocks_eq_foldl_spqr
    (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    armv8Sha256FoldBlocks (packSha256State128 st).1 (packSha256State128 st).2 (chunks64 bs) =
      packSha256State128 ((chunks64 bs).foldl sha256Compress st) := by
  rw [← sha256CompressState_eq_spqrSha256Compress]
  exact armv8Sha256Blocks_eq_foldl st bs

/-- Multi-block `u128ToBytesLE` concatenation corollary for
`CryptoVerification.LibsignalSpqrV1.sha256Compress`. -/
theorem armv8Sha256Blocks_bytes_eq_foldl_spqr
    (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    let (abcd0, efgh0) := packSha256State128 st
    let (abcd1, efgh1) := armv8Sha256FoldBlocks abcd0 efgh0 (chunks64 bs)
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 =
      shaStateBytes
        ((chunks64 bs).foldl sha256Compress st) := by
  rw [← sha256CompressState_eq_spqrSha256Compress]
  exact armv8Sha256Blocks_bytes_eq_foldl st bs

/-- End-to-end memory-bytes bridge matching `LibsignalHmac.compress256Hook`: loading `(abcd0, efgh0)`
from `(shaStateBytes st).take 16` and `(shaStateBytes st).drop 16`, folding `armv8Sha256Block128`
across `chunks64 bs`, and storing back `u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1` produces
`shaStateBytes ((chunks64 bs).foldl sha256CompressState st)`. -/
theorem armv8Sha256Blocks_from_shaStateBytes
    (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    let abcd0 := bytesToU128LE ((shaStateBytes st).take 16)
    let efgh0 := bytesToU128LE ((shaStateBytes st).drop 16)
    let (abcd1, efgh1) := armv8Sha256FoldBlocks abcd0 efgh0 (chunks64 bs)
    u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 =
      shaStateBytes ((chunks64 bs).foldl sha256CompressState st) := by
  dsimp only
  rw [bytesToU128LE_shaStateBytes_lo, bytesToU128LE_shaStateBytes_hi,
    armv8Sha256Blocks_eq_foldl st bs]
  exact packSha256State128_bytes ((chunks64 bs).foldl sha256CompressState st)

end LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Pure.BlockEquiv
