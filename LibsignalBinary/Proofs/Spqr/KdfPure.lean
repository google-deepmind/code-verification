/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Proofs.SpqrV1.Kdf.ChainBridge -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Pure Streaming SHA-256, HMAC-SHA256, & HKDF-SHA256 Bridges (`KdfPure`)

Defines the in-memory `ShaState` / `Hmac<Sha256>` layouts (`shaStateBytes`, `HmacSha256Bytes`,
`HmacSha256Own`), the external `sha2::sha256::compress256` `AbiSpec` (`sha256CompressSpec`), and
pure streaming equivalence lemmas connecting block-at-a-time SHA-256 / HMAC / HKDF execution to
`CryptoGames.HMAC.hmacWith` and `CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KdfPure

open Arm64
open Carbon (AbiSpec SepProp Dfrac ptsTo)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes sha256Pad chunks64 sha256With hmacWith)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator hkdfExtractBytes hkdfToSliceUnchecked length_hmacWith
)
open LibsignalBinary.Generated.Spqr (
  cst32_off0Atom cst32_off40Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom
)

/-! ## 1. `.rodata` Constant Identities & `ShaState` Byte Encoding -/

/-- 32-byte native little-endian representation of `st : ShaState` (`[u32; 8]` on AArch64). -/
@[expose] def shaStateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap leBytes32

theorem length_shaStateBytes (st : ShaState) :
    (shaStateBytes st).length = 32 := by
  rcases st with ⟨ws, hlen⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | cases hlen

theorem cst32_off40_eq_sha256IV :
    cst32_off40Atom.bytes = shaStateBytes sha256IV := by
  decide

theorem cst32_off0_eq_zeros32 :
    cst32_off0Atom.bytes = List.replicate 32 0#8 := by
  decide

theorem lanon_138_eq_updateLabel :
    lanon_ee2a7c9dd87421076c4efda6f1cccc03_138Atom.bytes = Authenticator.updateLabel := by
  decide

theorem lanon_140_eq_hdrLabel :
    lanon_ee2a7c9dd87421076c4efda6f1cccc03_140Atom.bytes = Authenticator.hdrLabel := by
  decide

theorem leBytes64_rev64_eq_toBEBytes8 (x : BitVec 64) :
    leBytes64 (rev64 x) = toBEBytes 8 x := by
  have hbyte : ∀ k : Nat, k < 8 →
      (rev64 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (7 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; rfl)
  dsimp only [leBytes64, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  refine congrArg₂ List.cons (hbyte 0 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 1 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 2 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 3 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 4 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 5 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 6 (by omega)) ?_
  exact congrArg₂ List.cons (hbyte 7 (by omega)) rfl

/-! ## 2. `sha2::sha256::compress256` Contract & `Hmac<Sha256>` State Layout -/

/-- `AbiSpec` for `sha2::sha256::compress256(state: &mut [u32; 8], blocks: &[[u8; 64]])`:
folds `F` across the `rb.x2.toNat` (`≥ 1`) 64-byte blocks `bs` into `st` at `stPtr`. -/
@[expose] def sha256CompressSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState)
    (bs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧
      stPtr.toNat % 4 = 0 ∧
      stPtr.toNat + 32 ≤ 2 ^ 64 ∧
      rb.x1 = blkPtr ∧
      bs.length = 64 * rb.x2.toNat ∧
      1 ≤ rb.x2.toNat ∧
      blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    shaInv ∗
    ptsTo stPtr .full (shaStateBytes st) ∗
    ptsTo blkPtr dqBlk bs
  post := fun _ _ =>
    shaInv ∗
    ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗
    ptsTo blkPtr dqBlk bs

theorem sha256CompressSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState)
    (bs : List (BitVec 8)) (stackNeed : Nat) :
    (sha256CompressSpec F shaInv stPtr blkPtr dqBlk st bs stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sha256CompressSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState)
    (bs : List (BitVec 8)) (stackNeed : Nat) :
    (sha256CompressSpec F shaInv stPtr blkPtr dqBlk st bs stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 64-byte zero-padded (or SHA-256-hashed) key block `k₀` of RFC 2104 HMAC-SHA256. -/
@[expose] def hmacKeyBlock (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) : List (BitVec 8) :=
  let k' := if 64 < key.length then sha256With F key else key
  k' ++ List.replicate (64 - k'.length) 0#8

/-- 64-byte inner pad `k₀ ⊕ 0x36`. -/
@[expose] def hmacIpad (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) : List (BitVec 8) :=
  (hmacKeyBlock F key).map (· ^^^ 0x36#8)

/-- 64-byte outer pad `k₀ ⊕ 0x5c`. -/
@[expose] def hmacOpad (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) : List (BitVec 8) :=
  (hmacKeyBlock F key).map (· ^^^ 0x5c#8)

theorem length_hmacKeyBlock (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (hmacKeyBlock F key).length = 64 := by
  dsimp only [hmacKeyBlock]
  split_ifs with h
  · have hs : (sha256With F key).length = 32 := CryptoVerification.LibsignalSpqrV1.length_sha256With F key
    simp [hs]
  · simp; omega

theorem length_hmacIpad (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (hmacIpad F key).length = 64 := by
  simp [hmacIpad, length_hmacKeyBlock]

theorem length_hmacOpad (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (hmacOpad F key).length = 64 := by
  simp [hmacOpad, length_hmacKeyBlock]

theorem hmacIpad_xor_6a (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (hmacIpad F key).map (· ^^^ 0x6a#8) = hmacOpad F key := by
  simp only [hmacIpad, hmacOpad, List.map_map]
  congr 1
  funext b
  revert b
  decide

theorem hmacWith_eq_pads (F : ShaState → List (BitVec 8) → ShaState)
    (key msg : List (BitVec 8)) :
    hmacWith F key msg =
      sha256With F (hmacOpad F key ++ sha256With F (hmacIpad F key ++ msg)) :=
  rfl

/-- Exact 144-byte (`0x90` B) serialization of a live `Hmac<Sha256>` struct on AArch64. -/
@[expose] def HmacSha256Bytes (pending tail : List (BitVec 8))
    (innerSt : ShaState) (innerBlocks : Nat) (opadSt : ShaState) : List (BitVec 8) :=
  pending ++ tail ++ [BitVec.ofNat 8 pending.length] ++
    shaStateBytes innerSt ++ leBytes64 (BitVec.ofNat 64 innerBlocks) ++
    shaStateBytes opadSt ++ leBytes64 1#64

theorem length_hmacSha256Bytes {pending tail : List (BitVec 8)}
    {innerSt opadSt : ShaState} {innerBlocks : Nat}
    (htail : pending.length + tail.length = 63) :
    (HmacSha256Bytes pending tail innerSt innerBlocks opadSt).length = 144 := by
  simp [HmacSha256Bytes, length_shaStateBytes, leBytes64, List.length_append]
  omega

/-- Separation-logic ownership of a 144-byte (`0x90` B) `Hmac<Sha256>` at `ptr`. -/
@[expose] def HmacSha256Own (ptr : BitVec 64) (dq : Dfrac)
    (pending : List (BitVec 8)) (innerSt : ShaState) (innerBlocks : Nat) (opadSt : ShaState) :
    SepProp :=
  ∃ₛ tail : List (BitVec 8),
    ⌜ptr.toNat % 8 = 0 ∧
      ptr.toNat + 144 ≤ 2 ^ 64 ∧
      pending.length ≤ 63 ∧
      tail.length = 63 - pending.length ∧
      innerBlocks < 2 ^ 55⌝ ∗
    ptsTo ptr dq (HmacSha256Bytes pending tail innerSt innerBlocks opadSt)

/-! ## 3. Streaming `chunks64` & `sha256Pad` Equivalence Lemmas -/

theorem chunks64_of_lt {bs : List (BitVec 8)} (h : bs.length < 64) :
    chunks64 bs = [] := by
  simp [chunks64, Nat.div_eq_of_lt h]

theorem chunks64_cons {b0 rest : List (BitVec 8)} (h0 : b0.length = 64) :
    chunks64 (b0 ++ rest) = b0 :: chunks64 rest := by
  unfold chunks64
  have hdiv : (b0 ++ rest).length / 64 = rest.length / 64 + 1 := by
    rw [List.length_append, h0, Nat.add_comm]
    exact Nat.add_div_right rest.length (by decide : 0 < 64)
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_cons, List.length_ofFn, hdiv]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    cases i with
    | zero =>
      simp only [List.getElem_ofFn, List.getElem_cons_zero, Nat.mul_zero, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ j =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ]
      have hmul : 64 * (j + 1) = b0.length + 64 * j := by omega
      rw [hmul, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      simp [h0]

theorem chunks64_single {blk : List (BitVec 8)} (h : blk.length = 64) :
    chunks64 blk = [blk] := by
  have hc := chunks64_cons (rest := []) h
  rw [List.append_nil] at hc
  rw [hc]
  rfl

theorem chunks64_append_of_dvd {xs ys : List (BitVec 8)} (h : 64 ∣ xs.length) :
    chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing xs with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    simp [chunks64]
  | succ k ih =>
    have h64 : 64 ≤ xs.length := by omega
    have hsplit : xs = xs.take 64 ++ xs.drop 64 := (List.take_append_drop 64 xs).symm
    have htake : (xs.take 64).length = 64 := List.length_take_of_le h64
    have hdrop : (xs.drop 64).length = 64 * k := by simp; omega
    rw [hsplit, List.append_assoc, chunks64_cons htake, chunks64_cons htake, List.cons_append,
      ih hdrop]

theorem foldl_chunks64_append_of_dvd (F : ShaState → List (BitVec 8) → ShaState)
    (st : ShaState) {xs ys : List (BitVec 8)} (h : 64 ∣ xs.length) :
    (chunks64 (xs ++ ys)).foldl F st =
      (chunks64 ys).foldl F ((chunks64 xs).foldl F st) := by
  rw [chunks64_append_of_dvd h, List.foldl_append]

theorem foldl_chunks64_single (F : ShaState → List (BitVec 8) → ShaState)
    (st : ShaState) {blk : List (BitVec 8)} (h : blk.length = 64) :
    (chunks64 blk).foldl F st = F st blk := by
  rw [chunks64_single h]; rfl

theorem bitLen_bv_eq {blkCnt remLen : Nat}
    (hblk : blkCnt < 2 ^ 55) (hrem : remLen < 64) :
    ((BitVec.ofNat 64 blkCnt <<< 9) ||| (BitVec.ofNat 64 remLen <<< 3)) =
      BitVec.ofNat 64 (8 * (64 * blkCnt + remLen)) := by
  have h512 : 512 * blkCnt < 2 ^ 64 := by omega
  have h8 : 8 * remLen < 2 ^ 64 := by omega
  have htot : 512 * blkCnt + 8 * remLen < 2 ^ 64 := by omega
  have h1 : (BitVec.ofNat 64 blkCnt <<< 9) = BitVec.ofNat 64 (512 * blkCnt) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2 : (BitVec.ofNat 64 remLen <<< 3) = BitVec.ofNat 64 (8 * remLen) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [h1, h2, show 8 * (64 * blkCnt + remLen) = 512 * blkCnt + 8 * remLen by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  by_cases hi9 : i < 9
  · have hlowA : BitVec.setWidth 9 (BitVec.ofNat 64 (512 * blkCnt)) = 0#9 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h512]
      change (512 * blkCnt) % 512 = 0
      omega
    have hlowC : BitVec.setWidth 9 (BitVec.ofNat 64 (512 * blkCnt + 8 * remLen)) =
        BitVec.setWidth 9 (BitVec.ofNat 64 (8 * remLen)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htot, Nat.mod_eq_of_lt h8]
      change (512 * blkCnt + 8 * remLen) % 512 = (8 * remLen) % 512
      omega
    have hg (v : BitVec 64) : v.getLsbD i = (BitVec.setWidth 9 v).getLsbD i := by
      simp [hi9]
    rw [hg, hg, hg, hlowA, hlowC]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = 9 + j := ⟨i - 9, by omega⟩
    simp only [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h512, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt htot,
      Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (9 + j) = 512 * 2 ^ j := by rw [Nat.pow_add]
    have hd1 : (512 * blkCnt) / 512 = blkCnt := by omega
    have hd2 : (8 * remLen) / 512 = 0 := by omega
    have hd3 : (512 * blkCnt + 8 * remLen) / 512 = blkCnt := by omega
    simp [hpow, ← Nat.div_div_eq_div_mul, hd1, hd2, hd3]

theorem sha256Pad_of_lt56 {processed pending : List (BitVec 8)} {blkCnt : Nat}
    (hproc : processed.length = 64 * blkCnt)
    (hrem : pending.length < 56) :
    sha256Pad (processed ++ pending) =
      processed ++ (pending ++ [0x80#8] ++ List.replicate (55 - pending.length) 0#8 ++
        toBEBytes 8 (BitVec.ofNat 64 (8 * (64 * blkCnt + pending.length)))) := by
  unfold sha256Pad
  have hlen : (processed ++ pending).length = 64 * blkCnt + pending.length := by
    rw [List.length_append, hproc]
  have hmod1 : (64 * blkCnt + pending.length) % 64 = pending.length := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (119 - pending.length) % 64 = 55 - pending.length := by
    have : 119 - pending.length = 64 + (55 - pending.length) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hlen, hmod1, hmod2]
  simp only [List.append_assoc]
  rfl

theorem sha256Pad_of_ge56 {processed pending : List (BitVec 8)} {blkCnt : Nat}
    (hproc : processed.length = 64 * blkCnt)
    (hge : 56 ≤ pending.length) (hlt : pending.length < 64) :
    sha256Pad (processed ++ pending) =
      processed ++ (pending ++ [0x80#8] ++ List.replicate (63 - pending.length) 0#8) ++
        (List.replicate 56 0#8 ++
          toBEBytes 8 (BitVec.ofNat 64 (8 * (64 * blkCnt + pending.length)))) := by
  unfold sha256Pad
  have hlen : (processed ++ pending).length = 64 * blkCnt + pending.length := by
    rw [List.length_append, hproc]
  have hmod1 : (64 * blkCnt + pending.length) % 64 = pending.length := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmod2 : (119 - pending.length) % 64 = (63 - pending.length) + 56 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlen, hmod1, hmod2, List.replicate_add]
  simp only [List.append_assoc]
  rfl

/-! ## 4. `REV32` & `EOR` 128-Bit Lane Bridges -/

/-- Reverse the 4 bytes of a 32-bit word (`REV32` lane operation). -/
@[expose] def revWord32 (w : BitVec 32) : BitVec 32 :=
  (((w >>> 0) &&& 0xff#32) <<< 24) |||
  (((w >>> 8) &&& 0xff#32) <<< 16) |||
  (((w >>> 16) &&& 0xff#32) <<< 8) |||
  (((w >>> 24) &&& 0xff#32) <<< 0)

theorem leBytes32_revWord32_eq_toBEBytes4 (w : BitVec 32) :
    leBytes32 (revWord32 w) = toBEBytes 4 w := by
  have hb : ∀ k : Nat, k < 4 →
      (revWord32 w).extractLsb' (8 * k) 8 = w.extractLsb' (8 * (3 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [revWord32, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
     simp)
  dsimp only [leBytes32, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  refine congrArg₂ List.cons (hb 0 (by omega)) ?_
  refine congrArg₂ List.cons (hb 1 (by omega)) ?_
  refine congrArg₂ List.cons (hb 2 (by omega)) ?_
  exact congrArg₂ List.cons (hb 3 (by omega)) rfl

/-- Broadcast byte `b` across all 16 lanes of a 128-bit NEON vector (`movi v.16b, #b`). -/
@[expose] def repByte128 (b : BitVec 8) : BitVec 128 :=
  let w16 := b ++ b
  let w32 := w16 ++ w16
  let w64 := w32 ++ w32
  w64 ++ w64

theorem leBytes128_xor_repByte128 (v : BitVec 128) (b : BitVec 8) :
    leBytes128 (v ^^^ repByte128 b) = (leBytes128 v).map (· ^^^ b) := by
  have hlane : ∀ (w : Nat) (x : BitVec 128) (_hw : w < 2),
      ∀ k : Nat, k < 8 →
        ((x ^^^ repByte128 b).extractLsb' (64 * w) 64).extractLsb' (8 * k) 8 =
          (x.extractLsb' (64 * w) 64).extractLsb' (8 * k) 8 ^^^ b := by
    intro w x hw k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [repByte128, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_xor, BitVec.getLsbD_append]; rfl)
  dsimp only [leBytes128, leBytes64, List.map, List.append]
  refine congrArg₂ List.cons (hlane 0 v (by omega) 0 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 1 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 2 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 3 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 4 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 5 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 6 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 0 v (by omega) 7 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 0 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 1 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 2 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 3 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 4 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 5 (by omega)) ?_
  refine congrArg₂ List.cons (hlane 1 v (by omega) 6 (by omega)) ?_
  exact congrArg₂ List.cons (hlane 1 v (by omega) 7 (by omega)) rfl

theorem leBytes128_quad32 (c3 c2 c1 c0 : BitVec 32) :
    leBytes128 (c3 ++ c2 ++ c1 ++ c0) =
      leBytes32 c0 ++ leBytes32 c1 ++ leBytes32 c2 ++ leBytes32 c3 := by
  have hlo : (c3 ++ c2 ++ c1 ++ c0).extractLsb' 0 64 = c1 ++ c0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append]
    split_ifs <;> first | rfl | omega
  have hhi : (c3 ++ c2 ++ c1 ++ c0).extractLsb' 64 64 = c3 ++ c2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hpair : ∀ a b : BitVec 32, leBytes64 (a ++ b) = leBytes32 b ++ leBytes32 a := by
    intro a b
    have hb : ∀ k : Nat, k < 8 →
        (a ++ b).extractLsb' (8 * k) 8 =
          if k < 4 then b.extractLsb' (8 * k) 8 else a.extractLsb' (8 * (k - 4)) 8 := by
      intro k hk
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [ite_true, ite_false, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    dsimp only [leBytes64, leBytes32, List.append]
    refine congrArg₂ List.cons (by simpa using hb 0 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 1 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 2 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 3 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 4 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 5 (by omega)) ?_
    refine congrArg₂ List.cons (by simpa using hb 6 (by omega)) ?_
    exact congrArg₂ List.cons (by simpa using hb 7 (by omega)) rfl
  dsimp only [leBytes128]
  rw [hlo, hhi, hpair, hpair]
  simp only [List.append_assoc]

theorem word128OfBytesLE_quad32 (s0 s1 s2 s3 : BitVec 32) :
    word128OfBytesLE (leBytes32 s0 ++ leBytes32 s1 ++ leBytes32 s2 ++ leBytes32 s3) 0 =
      s3 ++ s2 ++ s1 ++ s0 := by
  rw [← leBytes128_quad32]
  simp

theorem leBytes128_rev32_quad (f : BitVec 32 → BitVec 32)
    (hf : ∀ w : BitVec 32, f w = revWord32 w)
    (s0 s1 s2 s3 : BitVec 32) :
    let vn := word128OfBytesLE (leBytes32 s0 ++ leBytes32 s1 ++ leBytes32 s2 ++ leBytes32 s3) 0
    leBytes128 (f (vn.extractLsb' 96 32) ++ f (vn.extractLsb' 64 32) ++
      f (vn.extractLsb' 32 32) ++ f (vn.extractLsb' 0 32)) =
      [s0, s1, s2, s3].flatMap (toBEBytes 4) := by
  dsimp only
  rw [word128OfBytesLE_quad32, hf, hf, hf, hf, leBytes128_quad32]
  have he0 : (s3 ++ s2 ++ s1 ++ s0).extractLsb' 0 32 = s0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add, ite_true]
  have he1 : (s3 ++ s2 ++ s1 ++ s0).extractLsb' 32 32 = s1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have he2 : (s3 ++ s2 ++ s1 ++ s0).extractLsb' 64 32 = s2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have he3 : (s3 ++ s2 ++ s1 ++ s0).extractLsb' 96 32 = s3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [he0, he1, he2, he3,
    leBytes32_revWord32_eq_toBEBytes4, leBytes32_revWord32_eq_toBEBytes4,
    leBytes32_revWord32_eq_toBEBytes4, leBytes32_revWord32_eq_toBEBytes4]
  simp [List.flatMap, List.append_assoc]

/-! ## 5. HKDF-Expand Iterative Block Recurrence -/

private theorem getLastD_snoc {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getLastD d = a := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-- `k`-th 0-indexed 32-byte HKDF-Expand block `T(k + 1)` (`k = 0` is `T(1)`). -/
@[expose] def hkdfBlock (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => hmacWith F prk (info ++ [1#8])
  | k + 1 => hmacWith F prk (hkdfBlock F prk info k ++ info ++ [BitVec.ofNat 8 (k + 2)])

theorem length_hkdfBlock (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (k : Nat) :
    (hkdfBlock F prk info k).length = 32 := by
  cases k <;> exact length_hmacWith F _ _

theorem hkdfBlocks_eq_map_range (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (n : Nat) :
    hkdfBlocks F prk info n = (List.range n).map (hkdfBlock F prk info) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold hkdfBlocks
    rw [ih, List.range_succ, List.map_append, List.map_singleton]
    dsimp only
    congr 2
    cases n with
    | zero => rfl
    | succ m =>
      rw [List.range_succ, List.map_append, List.map_singleton, getLastD_snoc]
      rfl

theorem length_hkdfBlocks_flatten (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (n : Nat) :
    ((hkdfBlocks F prk info n).flatten).length = 32 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hkdfBlocks_eq_map_range, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.length_append,
      ← hkdfBlocks_eq_map_range, ih, length_hkdfBlock]
    omega

theorem hkdfExpand_zero (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) :
    hkdfExpand F prk info 0 = [] :=
  rfl

theorem hkdfExpand_step_prefix (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) {n L : Nat}
    (hL : L ≤ 32 * (n + 1)) (hge : 32 * n ≤ L) :
    ((hkdfBlocks F prk info (n + 1)).flatten).take L =
      (hkdfBlocks F prk info n).flatten ++
        (hkdfBlock F prk info n).take (L - 32 * n) := by
  rw [hkdfBlocks_eq_map_range, List.range_succ, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, ← hkdfBlocks_eq_map_range]
  have hlen : ((hkdfBlocks F prk info n).flatten).length = 32 * n :=
    length_hkdfBlocks_flatten F prk info n
  have _ := hL
  rw [List.take_append, hlen, List.take_of_length_le (by omega)]

theorem hkdfExpand_full_blocks (F : ShaState → List (BitVec 8) → ShaState)
    (prk info : List (BitVec 8)) (k m : Nat) (hkm : k ≤ m) :
    ((hkdfBlocks F prk info m).flatten).take (32 * k) =
      (hkdfBlocks F prk info k).flatten := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero =>
    simp [List.take_of_length_le (Nat.le_of_eq (length_hkdfBlocks_flatten F prk info k))]
  | succ d ih =>
    rw [Nat.add_succ, hkdfBlocks_eq_map_range _ _ _ (k + d + 1), List.range_succ,
      List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
      ← hkdfBlocks_eq_map_range]
    have hlen : ((hkdfBlocks F prk info (k + d)).flatten).length = 32 * (k + d) :=
      length_hkdfBlocks_flatten F prk info (k + d)
    rw [List.take_append_of_le_length (by omega), ih (Nat.le_add_right k d)]

end LibsignalBinary.Proofs.Spqr.KdfPure
