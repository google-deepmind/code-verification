/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import

/-!
# Pure Streaming Equivalence for `libcrux_sha2::hacl` & `libcrux_hmac::hmac`

Pure byte/word bridges (`shaStateBytes`, `leBytes32_rev32_eq_toBEBytes_4`,
`rev32_word32OfBytesLE_eq_beU32OfBytes`), `chunks64` splitting lemmas, `haclPadTail` /
`haclUpdateLastState`, and streaming equivalence to `CryptoGames.HMAC.sha256With` and
`CryptoGames.HMAC.hmacWith` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclPure

open Arm64 (Reg leBytes32 word32OfBytesLE rev32_64)
open AtomSep (SepProp Dfrac MachineRegs ptsTo ptsToU32)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256Pad sha256With hmacWith)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (beU32OfBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
  (sha256CompressState chunks64_eq_map_range)

/-! ## 1. Little-Endian `ShaState` Byte Encoding & Big-Endian `rev32` Bridges -/

/-- 32-byte in-memory representation of a `ShaState` (`&mut [u32; 8]` on AArch64):
eight 4-byte little-endian words concatenated in order. -/
@[expose] def shaStateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap leBytes32

@[simp] theorem length_shaStateBytes (st : ShaState) :
    (shaStateBytes st).length = 32 := by
  rcases st with ⟨ws, hlen⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hlen)
  rfl

theorem shaStateBytes_eq_append8 (st : ShaState) :
    shaStateBytes st =
      leBytes32 (st.toList.getD 0 0#32) ++ leBytes32 (st.toList.getD 1 0#32) ++
      leBytes32 (st.toList.getD 2 0#32) ++ leBytes32 (st.toList.getD 3 0#32) ++
      leBytes32 (st.toList.getD 4 0#32) ++ leBytes32 (st.toList.getD 5 0#32) ++
      leBytes32 (st.toList.getD 6 0#32) ++ leBytes32 (st.toList.getD 7 0#32) := by
  rcases st with ⟨ws, hlen⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hlen)
  rfl

theorem ptsTo_shaStateBytes_eq_cells32 (stA : BitVec 64) (dq : Dfrac) (st : ShaState) :
    ptsTo stA dq (shaStateBytes st) =
      (ptsToU32 stA dq (st.toList.getD 0 0#32) ∗
       ptsToU32 (stA + 4#64) dq (st.toList.getD 1 0#32) ∗
       ptsToU32 (stA + 8#64) dq (st.toList.getD 2 0#32) ∗
       ptsToU32 (stA + 12#64) dq (st.toList.getD 3 0#32) ∗
       ptsToU32 (stA + 16#64) dq (st.toList.getD 4 0#32) ∗
       ptsToU32 (stA + 20#64) dq (st.toList.getD 5 0#32) ∗
       ptsToU32 (stA + 24#64) dq (st.toList.getD 6 0#32) ∗
       ptsToU32 (stA + 28#64) dq (st.toList.getD 7 0#32)) := by
  rw [shaStateBytes_eq_append8 st]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes32, BitVec.add_assoc]
  rfl

private theorem extractLsb'_setWidth_le {w m : Nat} (v : BitVec w) (k l : Nat)
    (hm : k + l ≤ m) :
    (v.setWidth m).extractLsb' k l = v.extractLsb' k l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  simp [hi, show k + i < m by omega]

private theorem extractLsb'_self_8 (b : BitVec 8) :
    b.extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add]
  simp [hi]

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
  simp [hlt]

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) (k l : Nat)
    (hk : n ≤ k) :
    (hi ++ lo).extractLsb' k l = hi.extractLsb' (k - n) l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hnot : ¬ (k + i < n) := by omega
  have hsub : k + i - n = k - n + i := by omega
  simp [hlt, hnot, hsub]

private theorem truncate32_tail4 {m : Nat} (p : BitVec m) (b3 b2 b1 b0 : BitVec 8) :
    (p ++ b3 ++ b2 ++ b1 ++ b0).truncate 32 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_setWidth]
  simp only [hlt, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · simp only [h8, ↓reduceIte]
    by_cases h16 : i - 8 < 8
    · simp [h16]
    · simp only [h16, ↓reduceIte]
      by_cases h24 : i - 8 - 8 < 8
      · simp [h24]
      · have h32 : i - 8 - 8 - 8 < 8 := by omega
        simp [h24, h32]

private theorem rev32_truncate_zeroExtend (w : BitVec 32) :
    (rev32_64 (w.zeroExtend 64)).truncate 32 =
      w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 := by
  unfold rev32_64
  dsimp only [BitVec.zeroExtend]
  rw [extractLsb'_setWidth_le w 0 8 (by omega),
      extractLsb'_setWidth_le w 8 8 (by omega),
      extractLsb'_setWidth_le w 16 8 (by omega),
      extractLsb'_setWidth_le w 24 8 (by omega)]
  exact truncate32_tail4 _ _ _ _ _

private theorem leBytes32_bytes4 (b3 b2 b1 b0 : BitVec 8) :
    leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  unfold leBytes32
  rw [extractLsb'_append_lo,
      extractLsb'_append_hi _ b0 8 8 (by omega), extractLsb'_append_lo,
      extractLsb'_append_hi _ b0 16 8 (by omega), extractLsb'_append_hi _ b1 8 8 (by omega),
      extractLsb'_append_lo,
      extractLsb'_append_hi _ b0 24 8 (by omega), extractLsb'_append_hi _ b1 16 8 (by omega),
      extractLsb'_append_hi _ b2 8 8 (by omega), extractLsb'_self_8]

theorem leBytes32_rev32_eq_toBEBytes_4 (w : BitVec 32) :
    leBytes32 ((rev32_64 (w.zeroExtend 64)).truncate 32) = toBEBytes 4 w := by
  rw [rev32_truncate_zeroExtend, leBytes32_bytes4]
  rfl

private theorem drop_take4_eq_getD (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 =
      [bs.getD off 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8] := by
  induction off generalizing bs with
  | zero =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> (try simp at h)
    rfl
  | succ k ih =>
    rcases bs with _ | ⟨b, rest⟩
    · simp at h
    · simp only [List.drop_succ_cons]
      rw [ih rest (by simp at h; omega)]
      have h1 : k + 1 + 1 = k + 2 := by omega
      have h2 : k + 1 + 2 = k + 3 := by omega
      have h3 : k + 1 + 3 = k + 4 := by omega
      rw [List.getD_cons_succ, h1, List.getD_cons_succ, h2, List.getD_cons_succ, h3,
          List.getD_cons_succ]

private theorem beU32OfBytes_four (b0 b1 b2 b3 : BitVec 8) :
    beU32OfBytes [b0, b1, b2, b3] = b0 ++ b1 ++ b2 ++ b3 := by
  unfold beU32OfBytes
  dsimp only [List.foldl, BitVec.zeroExtend]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
            show b3.getLsbD i = false from BitVec.getLsbD_of_ge b3 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
              show i - 8 < 32 by omega, show i - 8 - 8 < 32 by omega,
              show b3.getLsbD i = false from BitVec.getLsbD_of_ge b3 i (by omega),
              show b2.getLsbD (i - 8) = false from BitVec.getLsbD_of_ge b2 (i - 8) (by omega)]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show i - 8 < 32 by omega, show i - 8 - 8 < 32 by omega,
              show i - 8 - 8 - 8 < 32 by omega,
              show b3.getLsbD i = false from BitVec.getLsbD_of_ge b3 i (by omega),
              show b2.getLsbD (i - 8) = false from BitVec.getLsbD_of_ge b2 (i - 8) (by omega),
              show b1.getLsbD (i - 8 - 8) = false from BitVec.getLsbD_of_ge b1 (i - 8 - 8) (by omega)]

theorem rev32_word32OfBytesLE_eq_beU32OfBytes (bs : List (BitVec 8)) (off : Nat)
    (h : off + 4 ≤ bs.length) :
    (rev32_64 ((word32OfBytesLE bs off).zeroExtend 64)).truncate 32 =
      beU32OfBytes ((bs.drop off).take 4) := by
  rw [rev32_truncate_zeroExtend, drop_take4_eq_getD bs off h, beU32OfBytes_four]
  unfold word32OfBytesLE
  rw [extractLsb'_append_lo,
      extractLsb'_append_hi _ _ 8 8 (by omega), extractLsb'_append_lo,
      extractLsb'_append_hi _ _ 16 8 (by omega), extractLsb'_append_hi _ _ 8 8 (by omega),
      extractLsb'_append_lo,
      extractLsb'_append_hi _ _ 24 8 (by omega), extractLsb'_append_hi _ _ 16 8 (by omega),
      extractLsb'_append_hi _ _ 8 8 (by omega), extractLsb'_self_8]

/-! ## 2. `chunks64` Splitting & Output-Length Lemmas -/

theorem chunks64_of_length_lt {bs : List (BitVec 8)} (h : bs.length < 64) :
    chunks64 bs = [] := by
  rw [chunks64_eq_map_range, Nat.div_eq_of_lt h, List.range_zero, List.map_nil]

theorem chunks64_cons_take_drop {bs : List (BitVec 8)} (h : 64 ≤ bs.length) :
    chunks64 bs = bs.take 64 :: chunks64 (bs.drop 64) := by
  have hdiv : bs.length / 64 = (bs.length - 64) / 64 + 1 := by omega
  rw [chunks64_eq_map_range, chunks64_eq_map_range, List.length_drop, hdiv,
      List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.drop_zero, Function.comp_def, List.drop_drop]
  congr 2
  funext b
  have hm : 64 + 64 * b = 64 * (b + 1) := by omega
  rw [hm]

theorem chunks64_append_of_dvd (xs ys : List (BitVec 8)) (hdvd : xs.length % 64 = 0) :
    chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
  have go : ∀ k (xs : List (BitVec 8)), xs.length ≤ k → xs.length % 64 = 0 →
      chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
    intro k
    induction k with
    | zero =>
      intro xs hle _
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [chunks64_of_length_lt]
    | succ k ih =>
      intro xs hle hd
      by_cases h64 : xs.length < 64
      · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp [chunks64_of_length_lt]
      · have hge : 64 ≤ xs.length := by omega
        have hge_app : 64 ≤ (xs ++ ys).length := by rw [List.length_append]; omega
        rw [chunks64_cons_take_drop hge_app, chunks64_cons_take_drop hge,
            List.take_append_of_le_length hge, List.drop_append_of_le_length hge,
            List.cons_append, ih (xs.drop 64) (by simp; omega) (by simp; omega)]
  exact go xs.length xs (Nat.le_refl _) hdvd

theorem chunks64_exact_one (bs : List (BitVec 8)) (h : bs.length = 64) :
    chunks64 bs = [bs] := by
  rw [chunks64_cons_take_drop (by omega), List.take_of_length_le (by omega),
      chunks64_of_length_lt (by simp [h])]

theorem chunks64_exact_two (bs : List (BitVec 8)) (h : bs.length = 128) :
    chunks64 bs = [bs.take 64, bs.drop 64] := by
  rw [chunks64_cons_take_drop (by omega), chunks64_exact_one (bs.drop 64) (by simp [h])]

theorem chunks64_take_succ_blocks (bs : List (BitVec 8)) (k : Nat)
    (h : 64 * (k + 1) ≤ bs.length) :
    chunks64 (bs.take (64 * (k + 1))) =
      bs.take 64 :: chunks64 ((bs.drop 64).take (64 * k)) := by
  have hlen : (bs.take (64 * (k + 1))).length = 64 * (k + 1) := List.length_take_of_le h
  rw [chunks64_cons_take_drop (by omega), List.take_take,
      show min 64 (64 * (k + 1)) = 64 from by omega]
  congr 1
  rw [List.drop_take]
  have hsub : 64 * (k + 1) - 64 = 64 * k := by omega
  rw [hsub]

theorem sha256With_length (F : ShaState → List (BitVec 8) → ShaState) (m : List (BitVec 8)) :
    (sha256With F m).length = 32 := by
  unfold sha256With
  have hlen : ((chunks64 (sha256Pad m)).foldl F sha256IV).toList.length = 8 :=
    ((chunks64 (sha256Pad m)).foldl F sha256IV).2
  rcases h : ((chunks64 (sha256Pad m)).foldl F sha256IV).toList with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (rw [h] at hlen; try (simp at hlen))
  simp [toBEBytes]

theorem hmacWith_length (F : ShaState → List (BitVec 8) → ShaState) (k m : List (BitVec 8)) :
    (hmacWith F k m).length = 32 := by
  unfold hmacWith
  exact sha256With_length F _

/-! ## 3. `sha256_update_last` Padding Tail (`0 ≤ rem.length ≤ 64`) & Streaming Equivalence -/

/-- The 64-byte (`rem.length < 56`) or 128-byte (`56 ≤ rem.length ≤ 64`) padded tail buffer
constructed on the stack by `libcrux_sha2::hacl::sha256_update_last`. -/
@[expose] def haclPadTail (totlen : Nat) (rem : List (BitVec 8)) : List (BitVec 8) :=
  let zlen := if rem.length < 56 then 55 - rem.length else 119 - rem.length
  rem ++ [0x80#8] ++ List.replicate zlen 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * totlen))

/-- Pure state transition of `sha256_update_last`: 1 compression call when `rem.length < 56`,
2 compression calls when `56 ≤ rem.length ≤ 64`. -/
@[expose] def haclUpdateLastState (F : ShaState → List (BitVec 8) → ShaState)
    (totlen : Nat) (rem : List (BitVec 8)) (st : ShaState) : ShaState :=
  let pad := haclPadTail totlen rem
  if rem.length < 56 then
    F st pad
  else
    F (F st (pad.take 64)) (pad.drop 64)

private theorem toBEBytes_8_length (w : BitVec 64) : (toBEBytes 8 w).length = 8 := by
  simp [toBEBytes]

theorem haclPadTail_length_lt56 (totlen : Nat) {rem : List (BitVec 8)} (h : rem.length < 56) :
    (haclPadTail totlen rem).length = 64 := by
  unfold haclPadTail
  simp only [h, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate,
    toBEBytes_8_length]
  omega

theorem haclPadTail_length_ge56 (totlen : Nat) {rem : List (BitVec 8)}
    (hlo : 56 ≤ rem.length) (hhi : rem.length ≤ 64) :
    (haclPadTail totlen rem).length = 128 := by
  have hnot : ¬ rem.length < 56 := by omega
  unfold haclPadTail
  simp only [hnot, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate,
    toBEBytes_8_length]
  omega

theorem sha256Pad_append_eq_haclPadTail (pref rem : List (BitVec 8))
    (hpref : pref.length % 64 = 0) (hrem : rem.length ≤ 64) :
    sha256Pad (pref ++ rem) = pref ++ haclPadTail (pref.length + rem.length) rem := by
  unfold sha256Pad haclPadTail
  have hmod : (pref.length + rem.length) % 64 = rem.length % 64 := by omega
  have hz : (119 - rem.length % 64) % 64 =
      (if rem.length < 56 then 55 - rem.length else 119 - rem.length) := by
    split <;> omega
  rw [List.length_append, hmod, hz]
  dsimp only
  have h128 : (128 : BitVec 8) = 0x80#8 := rfl
  have h0 : (0 : BitVec 8) = 0#8 := rfl
  rw [h128, h0]
  simp only [List.append_assoc]

theorem foldl_chunks64_haclPadTail_eq (F : ShaState → List (BitVec 8) → ShaState)
    (totlen : Nat) (rem : List (BitVec 8)) (st : ShaState) (hrem : rem.length ≤ 64) :
    (chunks64 (haclPadTail totlen rem)).foldl F st = haclUpdateLastState F totlen rem st := by
  unfold haclUpdateLastState
  by_cases h56 : rem.length < 56
  · simp only [h56, ↓reduceIte,
      chunks64_exact_one _ (haclPadTail_length_lt56 totlen h56),
      List.foldl_cons, List.foldl_nil]
  · simp only [h56, ↓reduceIte,
      chunks64_exact_two _ (haclPadTail_length_ge56 totlen (by omega) hrem),
      List.foldl_cons, List.foldl_nil]

theorem haclStreaming_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (pref rem : List (BitVec 8)) (hpref : pref.length % 64 = 0) (hrem : rem.length ≤ 64) :
    (haclUpdateLastState F (pref.length + rem.length) rem
      ((chunks64 pref).foldl F sha256IV)).toList.flatMap (toBEBytes 4) =
      sha256With F (pref ++ rem) := by
  unfold sha256With
  rw [sha256Pad_append_eq_haclPadTail pref rem hpref hrem,
      chunks64_append_of_dvd pref _ hpref, List.foldl_append,
      foldl_chunks64_haclPadTail_eq F _ rem _ hrem]

theorem haclHash256Pure_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (msg : List (BitVec 8)) :
    let nbytes := 64 * (msg.length / 64)
    (haclUpdateLastState F msg.length (msg.drop nbytes)
      ((chunks64 (msg.take nbytes)).foldl F sha256IV)).toList.flatMap (toBEBytes 4) =
      sha256With F msg := by
  dsimp only
  let nbytes := 64 * (msg.length / 64)
  have hle : nbytes ≤ msg.length := Nat.mul_div_le msg.length 64
  have htake_len : (msg.take nbytes).length = nbytes := List.length_take_of_le hle
  have hdrop_len : (msg.drop nbytes).length = msg.length - nbytes := List.length_drop
  have htot : (msg.take nbytes).length + (msg.drop nbytes).length = msg.length := by omega
  have hs := haclStreaming_eq_sha256With F (msg.take nbytes) (msg.drop nbytes)
    (by rw [htake_len]; omega) (by rw [hdrop_len]; omega)
  rwa [htot, List.take_append_drop] at hs

theorem hmacInnerEmpty_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad : List (BitVec 8)) (hipad : ipad.length = 64) :
    (haclUpdateLastState F 64 ipad sha256IV).toList.flatMap (toBEBytes 4) =
      sha256With F (ipad ++ []) := by
  have h := haclStreaming_eq_sha256With F [] ipad (by decide) (by omega)
  rw [chunks64_of_length_lt (by decide), List.foldl_nil, List.nil_append, List.length_nil,
      Nat.zero_add, hipad] at h
  rw [List.append_nil]
  exact h

theorem hmacInnerNonEmpty_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) (hipad : ipad.length = 64) (hpos : 0 < data.length) :
    let nblk := 64 * ((data.length - 1) / 64)
    (haclUpdateLastState F (64 + data.length) (data.drop nblk)
      ((chunks64 (data.take nblk)).foldl F (F sha256IV ipad))).toList.flatMap (toBEBytes 4) =
      sha256With F (ipad ++ data) := by
  dsimp only
  let nblk := 64 * ((data.length - 1) / 64)
  have hnblk_lt : nblk < data.length := by
    have := Nat.mul_div_le (data.length - 1) 64
    omega
  have hrem_le : (data.drop nblk).length ≤ 64 := by
    rw [List.length_drop]
    have := Nat.div_mul_le_self (data.length - 1) 64
    omega
  have htake_len : (data.take nblk).length = nblk := List.length_take_of_le (by omega)
  have hpref_dvd : (ipad ++ data.take nblk).length % 64 = 0 := by
    rw [List.length_append, hipad, htake_len]; omega
  have htot : (ipad ++ data.take nblk).length + (data.drop nblk).length = 64 + data.length := by
    rw [List.length_append, hipad, htake_len, List.length_drop]; omega
  have hfold :
      (chunks64 (ipad ++ data.take nblk)).foldl F sha256IV =
        (chunks64 (data.take nblk)).foldl F (F sha256IV ipad) := by
    rw [chunks64_append_of_dvd ipad _ (by omega), List.foldl_append,
        chunks64_exact_one ipad hipad, List.foldl_cons, List.foldl_nil]
  have hs := haclStreaming_eq_sha256With F (ipad ++ data.take nblk) (data.drop nblk)
    hpref_dvd hrem_le
  rwa [hfold, htot, List.append_assoc, List.take_append_drop] at hs

theorem hmacOuter_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (opad inner : List (BitVec 8)) (hopad : opad.length = 64) (hinner : inner.length = 32) :
    (haclUpdateLastState F 96 inner (F sha256IV opad)).toList.flatMap (toBEBytes 4) =
      sha256With F (opad ++ inner) := by
  have hfold : (chunks64 opad).foldl F sha256IV = F sha256IV opad := by
    rw [chunks64_exact_one opad hopad, List.foldl_cons, List.foldl_nil]
  have htot : opad.length + inner.length = 96 := by omega
  have hs := haclStreaming_eq_sha256With F opad inner (by omega) (by omega)
  rwa [hfold, htot] at hs

/-! ## 4. Pure `libcrux_hmac::hmac` (`Algorithm::Sha256`) Streaming Model & Equivalence -/

@[expose] def libcruxHmacKeyBlock (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) : List (BitVec 8) :=
  if 64 < key.length then
    let nbytes := 64 * (key.length / 64)
    (haclUpdateLastState F key.length (key.drop nbytes)
      ((chunks64 (key.take nbytes)).foldl F sha256IV)).toList.flatMap (toBEBytes 4) ++
      List.replicate 32 0#8
  else
    key ++ List.replicate (64 - key.length) 0#8

@[expose] def libcruxHmacInnerPure (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) : List (BitVec 8) :=
  if data.isEmpty then
    (haclUpdateLastState F 64 ipad sha256IV).toList.flatMap (toBEBytes 4)
  else
    let nblk := 64 * ((data.length - 1) / 64)
    (haclUpdateLastState F (64 + data.length) (data.drop nblk)
      ((chunks64 (data.take nblk)).foldl F (F sha256IV ipad))).toList.flatMap (toBEBytes 4)

@[expose] def libcruxHmacPure (F : ShaState → List (BitVec 8) → ShaState)
    (key data : List (BitVec 8)) : List (BitVec 8) :=
  let k₀ := libcruxHmacKeyBlock F key
  let ipad := k₀.map (· ^^^ 0x36#8)
  let opad := k₀.map (· ^^^ 0x5c#8)
  let inner := libcruxHmacInnerPure F ipad data
  (haclUpdateLastState F 96 inner (F sha256IV opad)).toList.flatMap (toBEBytes 4)

theorem libcruxHmacKeyBlock_eq (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    libcruxHmacKeyBlock F key =
      (let k' := if 64 < key.length then sha256With F key else key
       k' ++ List.replicate (64 - k'.length) 0) := by
  unfold libcruxHmacKeyBlock
  have h0 : (0 : BitVec 8) = 0#8 := rfl
  rw [h0]
  by_cases hgt : 64 < key.length
  · simp only [hgt, ↓reduceIte]
    rw [haclHash256Pure_eq_sha256With F key, sha256With_length F key]
  · simp only [hgt, ↓reduceIte]

theorem libcruxHmacKeyBlock_length (F : ShaState → List (BitVec 8) → ShaState)
    (key : List (BitVec 8)) :
    (libcruxHmacKeyBlock F key).length = 64 := by
  unfold libcruxHmacKeyBlock
  by_cases hgt : 64 < key.length
  · simp only [hgt, ↓reduceIte, List.length_append, List.length_replicate]
    rw [haclHash256Pure_eq_sha256With F key, sha256With_length F key]
  · simp only [hgt, ↓reduceIte, List.length_append, List.length_replicate]
    omega

theorem libcruxHmacInnerPure_eq_sha256With (F : ShaState → List (BitVec 8) → ShaState)
    (ipad data : List (BitVec 8)) (hipad : ipad.length = 64) :
    libcruxHmacInnerPure F ipad data = sha256With F (ipad ++ data) := by
  unfold libcruxHmacInnerPure
  rcases data with _ | ⟨b, bs⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    exact hmacInnerEmpty_eq_sha256With F ipad hipad
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact hmacInnerNonEmpty_eq_sha256With F ipad (b :: bs) hipad (by simp)

theorem libcruxHmacPure_eq_hmacWith (key data : List (BitVec 8)) :
    libcruxHmacPure sha256CompressState key data =
      hmacWith sha256CompressState key data := by
  unfold libcruxHmacPure hmacWith
  dsimp only
  have hk0_len : (libcruxHmacKeyBlock sha256CompressState key).length = 64 :=
    libcruxHmacKeyBlock_length sha256CompressState key
  have hipad_len : ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x36#8)).length = 64 := by
    rw [List.length_map, hk0_len]
  have hopad_len : ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x5c#8)).length = 64 := by
    rw [List.length_map, hk0_len]
  rw [libcruxHmacInnerPure_eq_sha256With sha256CompressState _ data hipad_len]
  rw [hmacOuter_eq_sha256With sha256CompressState _ _ hopad_len
      (sha256With_length sha256CompressState _)]
  rw [libcruxHmacKeyBlock_eq sha256CompressState key]
  rfl

/-! ## 5. Closed-Form 32-Bit Pure-Step Evaluator Lemmas -/

private theorem trunc32_zext64_p (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

private theorem trunc32_zext64_and_p (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& BitVec.zeroExtend 64 b) = a &&& b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

private theorem trunc32_zext64_bic_p (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a &&& ~~~BitVec.zeroExtend 64 b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

private theorem trunc32_zext64_xor_p (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [BitVec.truncate, BitVec.zeroExtend]; simp [hi]

theorem evalPure_add32 (pc : BitVec 64) (rd rn rm : Reg) (amt : Nat) (rb : MachineRegs)
    (vn vm res : BitVec 32) (hamt : amt = 0) (hvn : rb.readReg32 rn = vn)
    (hvm : rb.readReg32 rm = vm) (hres : vn + vm = res) :
    AtomSep.evalPureInstr? pc (.addSubShift .W32 .ADD rd rn rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg32 rd res) := by
  subst hamt hvn hvm hres; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, trunc32_zext64_p]

theorem evalPure_and32 (pc : BitVec 64) (rd rn rm : Reg) (amt : Nat) (rb : MachineRegs)
    (vn vm : BitVec 32) (hamt : amt = 0) (hvn : rb.readReg32 rn = vn) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .AND rd rn rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg32 rd (vn &&& vm)) := by
  subst hamt hvn hvm; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, trunc32_zext64_p, trunc32_zext64_and_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_bic32 (pc : BitVec 64) (rd rn rm : Reg) (amt : Nat) (rb : MachineRegs)
    (vn vm : BitVec 32) (hamt : amt = 0) (hvn : rb.readReg32 rn = vn) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .BIC rd rn rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg32 rd (vn &&& ~~~vm)) := by
  subst hamt hvn hvm; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, trunc32_zext64_p, trunc32_zext64_bic_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_eor32 (pc : BitVec 64) (rd rn rm : Reg) (amt : Nat) (rb : MachineRegs)
    (vn vm : BitVec 32) (hamt : amt = 0) (hvn : rb.readReg32 rn = vn) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .EOR rd rn rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg32 rd (vn ^^^ vm)) := by
  subst hamt hvn hvm; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, AtomSep.MachineRegs.readReg,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, trunc32_zext64_p, trunc32_zext64_xor_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_eor32_lsr (pc : BitVec 64) (rd rn rm : Reg) (amt amtC : Nat)
    (rb : MachineRegs) (vn vm : BitVec 32) (hamt_eq : amt = amtC)
    (hamt : Nat.ble (amtC + 1) 32 = true) (hvn : rb.readReg32 rn = vn) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .EOR rd rn rm .LSR amt) rb =
      some (pc + 4#64, rb.writeReg32 rd (vn ^^^ (vm >>> amtC))) := by
  subst hamt_eq hvn hvm; have hlt : amt < 32 := Nat.le_of_ble_eq_true hamt
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg,
    AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.mod_eq_of_lt hlt, trunc32_zext64_p, trunc32_zext64_xor_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_eor32_ror (pc : BitVec 64) (rd rn rm : Reg) (amt amtC : Nat)
    (rb : MachineRegs) (vn vm : BitVec 32) (hamt_eq : amt = amtC)
    (hamt : Nat.ble (amtC + 1) 32 = true) (hvn : rb.readReg32 rn = vn) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .EOR rd rn rm .ROR amt) rb =
      some (pc + 4#64, rb.writeReg32 rd (vn ^^^ vm.rotateRight amtC)) := by
  subst hamt_eq hvn hvm; have hlt : amt < 32 := Nat.le_of_ble_eq_true hamt
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg,
    AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  simp only [Nat.mod_eq_of_lt hlt, trunc32_zext64_p, trunc32_zext64_xor_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_mov32 (pc : BitVec 64) (rd rm : Reg) (amt : Nat) (rb : MachineRegs)
    (vm : BitVec 32) (hamt : amt = 0) (hvm : rb.readReg32 rm = vm) :
    AtomSep.evalPureInstr? pc (.logicalShift .W32 .ORR rd .xzr rm .LSL amt) rb =
      some (pc + 4#64, rb.writeReg32 rd vm) := by
  subst hamt hvm; have hzr : rb.readReg32 .xzr = 0#32 := rfl
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg,
    AtomSep.MachineRegs.writeReg32, Arm64.shiftVal, Arm64.shift32]
  rw [hzr, show BitVec.zeroExtend 64 (0#32 : BitVec 32) = 0#64 from rfl]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, trunc32_zext64_p, Bool.false_eq_true, ↓reduceIte]

theorem evalPure_ror32 (pc : BitVec 64) (rd rn : Reg) (lsb lsbC : Nat)
    (rb : MachineRegs) (vn : BitVec 32) (hlsb_eq : lsb = lsbC)
    (hlsb : Nat.ble (lsbC + 1) 32 = true) (hvn : rb.readReg32 rn = vn) :
    AtomSep.evalPureInstr? pc (.extr .W32 rd rn rn lsb) rb =
      some (pc + 4#64, rb.writeReg32 rd (BitVec.setWidth 32 ((vn ++ vn) >>> lsbC))) := by
  subst hlsb_eq hvn; have hlt : lsb < 32 := Nat.le_of_ble_eq_true hlsb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalExtrPure, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]
  simp only [Nat.mod_eq_of_lt hlt, trunc32_zext64_p]

theorem evalPure_movz32 (pc : BitVec 64) (rd : Reg) (imm16 : BitVec 16) (hw : Nat)
    (rb : MachineRegs) (res : BitVec 32) (hhw : hw = 0)
    (hres : BitVec.truncate 32 (imm16.zeroExtend 64) = res) :
    AtomSep.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 hw) rb =
      some (pc + 4#64, rb.writeReg32 rd res) := by
  subst hhw hres; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]; simp only [BitVec.shiftLeft_zero]

theorem evalPure_movk32_16 (pc : BitVec 64) (rd : Reg) (imm16 : BitVec 16) (hw : Nat)
    (rb : MachineRegs) (vd res : BitVec 32) (hhw : hw = 16) (hvd : rb.readReg32 rd = vd)
    (hres : BitVec.truncate 32
      ((vd.zeroExtend 64 &&& ~~~(0xffff#64 <<< 16)) ||| (imm16.zeroExtend 64 <<< 16)) = res) :
    AtomSep.evalPureInstr? pc (.moveWide .W32 .MOVK rd imm16 hw) rb =
      some (pc + 4#64, rb.writeReg32 rd res) := by
  subst hhw hvd hres; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]

theorem evalPure_rev32 (pc : BitVec 64) (rd rn : Reg) (rb : MachineRegs)
    (vn res : BitVec 32) (hvn : rb.readReg32 rn = vn)
    (hres : BitVec.truncate 32 (rev32_64 (vn.zeroExtend 64)) = res) :
    AtomSep.evalPureInstr? pc (.dataProc1 .W32 .REV rd rn) rb =
      some (pc + 4#64, rb.writeReg32 rd res) := by
  subst hvn hres; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc1Pure,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]
  simp only [trunc32_zext64_p]

theorem evalPure_rev32_alt (pc : BitVec 64) (rd rn : Reg) (rb : MachineRegs)
    (vn res : BitVec 32) (hvn : rb.readReg32 rn = vn)
    (hres : BitVec.truncate 32 (rev32_64 (vn.zeroExtend 64)) = res) :
    AtomSep.evalPureInstr? pc (.dataProc1 .W32 .REV32 rd rn) rb =
      some (pc + 4#64, rb.writeReg32 rd res) := by
  subst hvn hres; dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc1Pure,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]
  simp only [trunc32_zext64_p]

end LibsignalBinary.Proofs.Crypto.Sha2.HaclPure
