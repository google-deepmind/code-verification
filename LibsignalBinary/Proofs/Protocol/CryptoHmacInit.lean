/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import GeneratedLean.ProtocolAtoms

/-!
# `Hmac<Sha256>` Representation, Pure Helpers, & `finalize_fixed` (`Protocol.CryptoHmacInit`)

Defines `HmacSha256At` / `HmacSha256Own` (`144` B), pure SHA-256 streaming/padding/SIMD helpers,
and proves `<Hmac<Sha256> as FixedOutput>::finalize_fixed` over abstract `F : ShaCompress` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHmacInit

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded StackBelow bupd_mono pers_dup emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero
  ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes sha256Pad chunks64 sha256With hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (cst32_off100Atom
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtom
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCsaH01afIOROt_18libsignal_protocolAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30

abbrev hmacNewFromSliceAtom :=
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtom
abbrev hmacFinalizeFixedAtom :=
  rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCsaH01afIOROt_18libsignal_protocolAtom

/-! ## 1. Pure SHA-256 Padding, Streaming, SIMD, & `Hmac<Sha256>` Representation -/

@[expose] def hmacKeyPadded (F : ShaCompress) (k : List (BitVec 8)) : List (BitVec 8) :=
  let k' := if 64 < k.length then sha256With F k else k
  k' ++ List.replicate (64 - k'.length) 0#8
@[expose] def hmacIpadBlock (F : ShaCompress) (k : List (BitVec 8)) : List (BitVec 8) :=
  (hmacKeyPadded F k).map (· ^^^ 0x36#8)
@[expose] def hmacOpadBlock (F : ShaCompress) (k : List (BitVec 8)) : List (BitVec 8) :=
  (hmacKeyPadded F k).map (· ^^^ 0x5c#8)

theorem shaStateBytes_length (st : ShaState) : (shaStateBytes st).length = 32 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl); rfl
theorem sha256With_length (F : ShaCompress) (m : List (BitVec 8)) : (sha256With F m).length = 32 := by
  unfold sha256With; rcases (chunks64 (sha256Pad m)).foldl F sha256IV with ⟨l, hl⟩
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl); rfl
theorem hmacWith_length (F : ShaCompress) (k m : List (BitVec 8)) : (hmacWith F k m).length = 32 := sha256With_length F _
theorem hmacKeyPadded_length (F : ShaCompress) (k : List (BitVec 8)) : (hmacKeyPadded F k).length = 64 := by
  unfold hmacKeyPadded; by_cases h64 : 64 < k.length <;>
    simp only [h64, ↓reduceIte, List.length_append, List.length_replicate, sha256With_length]; omega
theorem hmacIpadBlock_length (F : ShaCompress) (k : List (BitVec 8)) : (hmacIpadBlock F k).length = 64 := by
  simp [hmacIpadBlock, hmacKeyPadded_length]
theorem hmacOpadBlock_length (F : ShaCompress) (k : List (BitVec 8)) : (hmacOpadBlock F k).length = 64 := by
  simp [hmacOpadBlock, hmacKeyPadded_length]
theorem toBEBytes_8_length (w : BitVec 64) : (toBEBytes 8 w).length = 8 := by simp [toBEBytes]

attribute [local simp] shaStateBytes_length sha256With_length hmacWith_length
  hmacKeyPadded_length hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

private theorem chunks64_eq_map_range (bs : List (BitVec 8)) :
    chunks64 bs = (List.range (bs.length / 64)).map (fun i => (bs.drop (64 * i)).take 64) := by
  unfold chunks64; apply List.ext_getElem <;> simp
theorem chunks64_of_length_lt {bs : List (BitVec 8)} (h : bs.length < 64) : chunks64 bs = [] := by
  rw [chunks64_eq_map_range, Nat.div_eq_of_lt h, List.range_zero, List.map_nil]
theorem chunks64_cons_take_drop {bs : List (BitVec 8)} (h : 64 ≤ bs.length) :
    chunks64 bs = bs.take 64 :: chunks64 (bs.drop 64) := by
  rw [chunks64_eq_map_range, chunks64_eq_map_range, List.length_drop,
      show bs.length / 64 = (bs.length - 64) / 64 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.drop_zero, Function.comp_def, List.drop_drop]
  congr 2; funext b; rw [show 64 + 64 * b = 64 * (b + 1) by omega]
theorem chunks64_append_of_dvd (xs ys : List (BitVec 8)) (hdvd : xs.length % 64 = 0) :
    chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := by
  have go : ∀ k (xs : List (BitVec 8)), xs.length ≤ k → xs.length % 64 = 0 →
      chunks64 (xs ++ ys) = chunks64 xs ++ chunks64 ys := fun k => by
    induction k with
    | zero => intro xs hle _; rw [List.eq_nil_of_length_eq_zero (l := xs) (by omega)]; simp [chunks64_of_length_lt]
    | succ k ih =>
      intro xs hle hd; by_cases h64 : xs.length < 64
      · rw [List.eq_nil_of_length_eq_zero (l := xs) (by omega)]; simp [chunks64_of_length_lt]
      · have hge : 64 ≤ xs.length := by omega
        rw [chunks64_cons_take_drop (by rw [List.length_append]; omega), chunks64_cons_take_drop hge,
            List.take_append_of_le_length hge, List.drop_append_of_le_length hge,
            List.cons_append, ih (xs.drop 64) (by simp; omega) (by simp; omega)]
  exact go xs.length xs (Nat.le_refl _) hdvd
theorem chunks64_exact_one (bs : List (BitVec 8)) (h : bs.length = 64) : chunks64 bs = [bs] := by
  rw [chunks64_cons_take_drop (by omega), List.take_of_length_le (by omega), chunks64_of_length_lt (by simp [h])]

@[expose] def sha256FinalizeState (F : ShaCompress) (totlen : Nat) (rem : List (BitVec 8)) (st : ShaState) : ShaState :=
  if rem.length < 56 then
    F st (rem ++ [0x80#8] ++ List.replicate (55 - rem.length) 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * totlen)))
  else
    F (F st (rem ++ [0x80#8] ++ List.replicate (63 - rem.length) 0#8))
      (List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * totlen)))

theorem sha256Streaming_eq_sha256With (F : ShaCompress) (pref rem : List (BitVec 8))
    (hpref : pref.length % 64 = 0) (hrem : rem.length < 64) :
    (sha256FinalizeState F (pref.length + rem.length) rem
      ((chunks64 pref).foldl F sha256IV)).toList.flatMap (toBEBytes 4) = sha256With F (pref ++ rem) := by
  unfold sha256With sha256Pad sha256FinalizeState
  rw [List.length_append, show (pref.length + rem.length) % 64 = rem.length by omega,
      show (128 : BitVec 8) = 0x80#8 from rfl, show (0 : BitVec 8) = 0#8 from rfl]
  by_cases h56 : rem.length < 56
  · rw [show (119 - rem.length) % 64 = 55 - rem.length by omega]; simp only [h56, ↓reduceIte]
    set blk := rem ++ [0x80#8] ++ List.replicate (55 - rem.length) 0#8 ++
      toBEBytes 8 (BitVec.ofNat 64 (8 * (pref.length + rem.length)))
    have hlen : blk.length = 64 := by simp [blk]; omega
    rw [show pref ++ rem ++ [0x80#8] ++ List.replicate (55 - rem.length) 0#8 ++
          toBEBytes 8 (BitVec.ofNat 64 (8 * (pref.length + rem.length))) = pref ++ blk by simp [blk, List.append_assoc],
        chunks64_append_of_dvd pref blk hpref, List.foldl_append, chunks64_exact_one blk hlen, List.foldl_cons, List.foldl_nil]
  · rw [show (119 - rem.length) % 64 = (63 - rem.length) + 56 by omega, List.replicate_add]; simp only [h56, ↓reduceIte]
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - rem.length) 0#8
    set blk2 := List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (pref.length + rem.length)))
    have hlen1 : blk1.length = 64 := by simp [blk1]; omega
    have hlen2 : blk2.length = 64 := by simp [blk2]
    rw [show pref ++ rem ++ [0x80#8] ++ (List.replicate (63 - rem.length) 0#8 ++ List.replicate 56 0#8) ++
          toBEBytes 8 (BitVec.ofNat 64 (8 * (pref.length + rem.length))) = pref ++ (blk1 ++ blk2) by
          simp [blk1, blk2, List.append_assoc],
        chunks64_append_of_dvd pref _ hpref, chunks64_append_of_dvd blk1 blk2 (by rw [hlen1]),
        chunks64_exact_one blk1 hlen1, chunks64_exact_one blk2 hlen2,
        List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]

theorem hmacFinalize_eq_hmacWith (F : ShaCompress) (key streamed : List (BitVec 8)) :
    let nblk := streamed.length / 64
    let rem := streamed.drop (64 * nblk)
    let ipadSt := (chunks64 (streamed.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
    let innerSt := sha256FinalizeState F (64 + streamed.length) rem ipadSt
    let outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
    (F (F sha256IV (hmacOpadBlock F key)) outerBlk).toList.flatMap (toBEBytes 4) = hmacWith F key streamed := by
  dsimp only; set nblk := streamed.length / 64
  have htake_len : (streamed.take (64 * nblk)).length = 64 * nblk :=
    List.length_take_of_le (Nat.mul_div_le streamed.length 64)
  have hipad_len := hmacIpadBlock_length F key; have hopad_len := hmacOpadBlock_length F key
  have hfold_in : (chunks64 (hmacIpadBlock F key ++ streamed.take (64 * nblk))).foldl F sha256IV =
      (chunks64 (streamed.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)) := by
    rw [chunks64_append_of_dvd _ _ (by rw [hipad_len]), chunks64_exact_one _ hipad_len,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hs := sha256Streaming_eq_sha256With F (hmacIpadBlock F key ++ streamed.take (64 * nblk))
    (streamed.drop (64 * nblk)) (by rw [List.length_append, hipad_len, htake_len]; omega) (by rw [List.length_drop]; omega)
  rw [hfold_in, show (hmacIpadBlock F key ++ streamed.take (64 * nblk)).length +
      (streamed.drop (64 * nblk)).length = 64 + streamed.length by
      rw [List.length_append, hipad_len, htake_len, List.length_drop]; omega,
      List.append_assoc, List.take_append_drop] at hs
  rw [hs]; set inner := sha256With F (hmacIpadBlock F key ++ streamed)
  have hinner_len : inner.length = 32 := sha256With_length F _
  have hout_eq := sha256Streaming_eq_sha256With F (hmacOpadBlock F key) inner (by rw [hopad_len]) (by omega)
  rw [chunks64_exact_one _ hopad_len, List.foldl_cons, List.foldl_nil, hopad_len, hinner_len] at hout_eq
  unfold sha256FinalizeState at hout_eq
  simp only [hinner_len, show (32 : Nat) < 56 by decide, ↓reduceIte,
    show 55 - 32 = 23 from rfl, show BitVec.ofNat 64 (8 * (64 + 32)) = 768#64 from rfl] at hout_eq
  exact hout_eq

private theorem extractLsb'_self_8 (b : BitVec 8) : b.extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem extractLsb'_append_lo {n : Nat} (hi : BitVec n) (lo : BitVec 8) : (hi ++ lo).extractLsb' 0 8 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp [BitVec.getLsbD_append, hi8]
private theorem extractLsb'_append_hi {n : Nat} (hi : BitVec n) (lo : BitVec 8) (s len : Nat) (hs : 8 ≤ s) :
    (hi ++ lo).extractLsb' s len = hi.extractLsb' (s - 8) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hilen
  simp [BitVec.getLsbD_append, hilen, show ¬(s + i < 8) by omega, show s + i - 8 = s - 8 + i by omega]
private theorem extractLsb'_append32_lo {n : Nat} (hi : BitVec n) (lo : BitVec 32) : (hi ++ lo).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32; simp [BitVec.getLsbD_append, hi32]
private theorem extractLsb'_append32_hi {n : Nat} (hi : BitVec n) (lo : BitVec 32) (s len : Nat) (hs : 32 ≤ s) :
    (hi ++ lo).extractLsb' s len = hi.extractLsb' (s - 32) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hilen
  simp [BitVec.getLsbD_append, hilen, show ¬(s + i < 32) by omega, show s + i - 32 = s - 32 + i by omega]
private theorem leBytes32_bytes4 (b3 b2 b1 b0 : BitVec 8) : leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
  unfold leBytes32
  rw [extractLsb'_append_lo, extractLsb'_append_hi _ b0 8 8 (by omega), extractLsb'_append_lo,
      extractLsb'_append_hi _ b0 16 8 (by omega), extractLsb'_append_hi _ b1 8 8 (by omega),
      extractLsb'_append_lo, extractLsb'_append_hi _ b0 24 8 (by omega),
      extractLsb'_append_hi _ b1 16 8 (by omega), extractLsb'_append_hi _ b2 8 8 (by omega), extractLsb'_self_8]
theorem leBytes64_rev64_eq_toBEBytes_8 (w : BitVec 64) : leBytes64 (rev64 w) = toBEBytes 8 w := by
  unfold leBytes64 rev64; dsimp only
  repeat first | rw [extractLsb'_append_lo] | rw [extractLsb'_append_hi _ _ _ 8 (by omega)] | rw [extractLsb'_self_8]
  rfl
theorem bitlen_orr_eq {nblk pos : Nat} (hpos : pos < 64) (_htot : 8 * (64 * nblk + pos) < 2 ^ 64) :
    (BitVec.ofNat 64 nblk <<< 9) ||| (BitVec.ofNat 64 pos <<< 3) = BitVec.ofNat 64 (8 * (64 * nblk + pos)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h9 : i < 9
  · simp only [h9, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    rw [show 8 * (64 * nblk + pos) = 8 * pos + nblk * 512 by omega, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; omega)
  · simp only [h9, show ¬(i < 3) by omega, decide_false, Bool.not_false, Bool.true_and]
    have hpos_z : pos.testBit (i - 3) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by omega : pos < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hpos_z, Bool.and_false, Bool.or_false, show i - 9 < 64 by omega, decide_true, Bool.true_and]
    rw [show 8 * (64 * nblk + pos) = 8 * pos + nblk * 2 ^ 9 by omega, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        show 2 ^ i = 2 ^ 9 * 2 ^ (i - 9) by rw [← Nat.pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 9), Nat.div_eq_of_lt (by omega : 8 * pos < 2 ^ 9), Nat.zero_add]
theorem eor63_of_lt64 {pos : Nat} (hpos : pos < 64) :
    (BitVec.ofNat 8 pos).zeroExtend 64 ^^^ 63#64 = BitVec.ofNat 64 (63 - pos) := by interval_cases pos <;> decide
theorem bv_lsr6_eq_lt61 {n : Nat} (hn : n < 2 ^ 61) : BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
theorem bv_lsr6_eq {n : Nat} (hn : n < 2 ^ 60) : BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) :=
  bv_lsr6_eq_lt61 (by omega)
theorem bv_and_mod64_eq_any {n : Nat} : BitVec.ofNat 64 n &&& 0x3f#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : ∀ k < 64, (0x3f#64 : BitVec 64).getLsbD k = decide (k < 6) := fun k hk => by interval_cases k <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hm i hi, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · simp only [h6, decide_true, Bool.and_true]; rw [show n = n % 64 + (n / 64) * 64 by omega]
    conv_lhs => rw [Nat.testBit_eq_decide_div_mod_eq]
    conv_rhs => rw [Nat.testBit_eq_decide_div_mod_eq]
    interval_cases i <;> (simp; omega)
  · simp only [h6, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt n (by decide : 0 < 2 ^ 6)) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
theorem bv_and_mod64_eq {n : Nat} (_hn : n < 2 ^ 60) : BitVec.ofNat 64 n &&& 0x3f#64 = BitVec.ofNat 64 (n % 64) :=
  bv_and_mod64_eq_any
theorem bv_and_align64_eq_lt61 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffffc0#64 = BitVec.ofNat 64 (64 * (n / 64)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : ∀ k < 64, (0x7fffffffffffffc0#64 : BitVec 64).getLsbD k = decide (6 ≤ k ∧ k < 63) := fun k hk => by interval_cases k <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hm i hi, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · simp only [show ¬(6 ≤ i ∧ i < 63) by omega, decide_false, Bool.and_false]; rw [Nat.testBit_eq_decide_div_mod_eq]; interval_cases i <;> (simp; omega)
  · by_cases h63 : i < 63
    · rw [show decide (6 ≤ i ∧ i < 63) = true by simp [show 6 ≤ i by omega, h63], Bool.and_true]
      conv_lhs => rw [show n = n % 64 + (n / 64) * 2 ^ 6 by omega, Nat.testBit_eq_decide_div_mod_eq]
      conv_rhs => rw [show 64 * (n / 64) = 0 + (n / 64) * 2 ^ 6 by omega, Nat.testBit_eq_decide_div_mod_eq]
      rw [show 2 ^ i = 2 ^ 6 * 2 ^ (i - 6) by rw [← Nat.pow_add]; congr 1; omega,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 6),
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 6), Nat.div_eq_of_lt (by omega : n % 64 < 2 ^ 6),
          Nat.div_eq_of_lt (by decide : 0 < 2 ^ 6), Nat.zero_add]
    · have hi63 : i = 63 := by omega
      subst hi63; simp only [show ¬(6 ≤ 63 ∧ 63 < 63) by omega, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (by omega : 64 * (n / 64) < 2 ^ 63)).symm
theorem bv_and_align64_eq {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffffc0#64 = BitVec.ofNat 64 (64 * (n / 64)) :=
  bv_and_align64_eq_lt61 (by omega)
@[expose] def simdRev32Word (w : BitVec 32) : BitVec 32 :=
  0#32 ||| (((w >>> 0) &&& 0xff#32) <<< 24) ||| (((w >>> 8) &&& 0xff#32) <<< 16) |||
    (((w >>> 16) &&& 0xff#32) <<< 8) ||| (((w >>> 24) &&& 0xff#32) <<< 0)
@[expose] def simdRev32_128 (v : BitVec 128) : BitVec 128 :=
  simdRev32Word (v.extractLsb' 96 32) ++ simdRev32Word (v.extractLsb' 64 32) ++
    simdRev32Word (v.extractLsb' 32 32) ++ simdRev32Word (v.extractLsb' 0 32)
private theorem simdRev32Word_eq_append (w : BitVec 32) :
    simdRev32Word w = w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 := by
  unfold simdRev32Word; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : ∀ k, (0xff#32 : BitVec 32).getLsbD k = decide (k < 8) := fun k => by
    by_cases hk32 : k < 32
    · interval_cases k <;> decide
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬(k < 8) by omega]
  have hz : ∀ k, (0#32 : BitVec 32).getLsbD k = false := fun _ => by simp
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hmask, hz, Bool.false_or, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega, show i - 8 - 8 = i - 16 by omega]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show ¬(i - 8 - 8 < 8) by omega, show i - 24 < 8 by omega, show i - 8 - 8 - 8 = i - 24 by omega]
private theorem leBytes32_simdRev32Word (w : BitVec 32) : leBytes32 (simdRev32Word w) = toBEBytes 4 w := by
  rw [simdRev32Word_eq_append, leBytes32_bytes4]; rfl
private theorem leBytes64_pair32 (hi lo : BitVec 32) : leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
  unfold leBytes64 leBytes32
  have hlo : ∀ s, s + 8 ≤ 32 → (hi ++ lo).extractLsb' s 8 = lo.extractLsb' s 8 := fun s hs => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and, show s + k < 32 by omega, ↓reduceIte]
  rw [hlo 0 (by omega), hlo 8 (by omega), hlo 16 (by omega), hlo 24 (by omega),
      extractLsb'_append32_hi hi lo 32 8 (by omega), extractLsb'_append32_hi hi lo 40 8 (by omega),
      extractLsb'_append32_hi hi lo 48 8 (by omega), extractLsb'_append32_hi hi lo 56 8 (by omega)]; rfl
private theorem leBytes128_pack4_32 (a b c d : BitVec 32) :
    leBytes128 (d ++ c ++ b ++ a) = leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ leBytes32 d := by
  have h1 : d ++ c ++ b ++ a = (d ++ c) ++ (b ++ a) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp [h32, show i < 64 by omega]
    · by_cases h64 : i < 64
      · simp [h32, h64, show i - 32 < 32 by omega]
      · by_cases h96 : i < 96
        · simp [h32, h64, show ¬(i - 32 < 32) by omega, show i - 64 < 32 by omega, show i - 32 - 32 = i - 64 by omega]
        · simp [h32, h64, show ¬(i - 32 < 32) by omega, show ¬(i - 64 < 32) by omega,
            show ¬(i - 32 - 32 < 32) by omega, show i - 32 - 32 - 32 = i - 64 - 32 by omega]
  rw [h1, Carbon.Pure.leBytes128_append (d ++ c) (b ++ a), leBytes64_pair32 b a, leBytes64_pair32 d c]; simp only [List.append_assoc]
private theorem extract32_word128_leBytes32_quad (w0 w1 w2 w3 : BitVec 32) :
    let v := word128OfBytesLE (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) 0
    v.extractLsb' 0 32 = w0 ∧ v.extractLsb' 32 32 = w1 ∧ v.extractLsb' 64 32 = w2 ∧ v.extractLsb' 96 32 = w3 := by
  have hv : word128OfBytesLE (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) 0 = w3 ++ w2 ++ w1 ++ w0 := by
    rw [← leBytes128_pack4_32 w0 w1 w2 w3]; exact Carbon.Pure.word128OfBytesLE_leBytes128 _
  dsimp only; rw [hv]; refine ⟨extractLsb'_append32_lo _ w0, ?_, ?_, ?_⟩
  · rw [extractLsb'_append32_hi _ w0 32 32 (by omega), extractLsb'_append32_lo]
  · rw [extractLsb'_append32_hi _ w0 64 32 (by omega), extractLsb'_append32_hi _ w1 32 32 (by omega), extractLsb'_append32_lo]
  · rw [extractLsb'_append32_hi _ w0 96 32 (by omega), extractLsb'_append32_hi _ w1 64 32 (by omega),
        extractLsb'_append32_hi _ w2 32 32 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem drop_step16 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    bs.drop off = leBytes128 (word128OfBytesLE bs off) ++ bs.drop (off + 16) := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE h, ← List.drop_drop, List.take_append_drop]
theorem bytes32_chunks2 (bs : List (BitVec 8)) (h : bs.length = 32) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 32)]
theorem bytes56_chunks (bs : List (BitVec 8)) (h : bs.length = 56) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes64 (word64OfBytesLE bs 48) := by
  have h48 : bs.drop 48 = leBytes64 (word64OfBytesLE bs 48) ++ bs.drop 56 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), show (56 : Nat) = 48 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), h48]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 56), List.append_assoc]
theorem bytes64_chunks4 (bs : List (BitVec 8)) (h : bs.length = 64) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 64), List.append_assoc]
theorem bytes144_chunks9 (bs : List (BitVec 8)) (h : bs.length = 144) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) ++
      leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) ++
      leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112) ++
      leBytes128 (word128OfBytesLE bs 128) := by
  conv_lhs =>
    rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega),
        drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega),
        drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 144), List.append_assoc]

theorem shaStateBytes_rev32_pair_eq (st : ShaState) :
    leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st) 0)) ++
      leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st) 16)) = st.toList.flatMap (toBEBytes 4) := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl)
  change leBytes128 (simdRev32_128 (word128OfBytesLE ([w0, w1, w2, w3, w4, w5, w6, w7].flatMap leBytes32) 0)) ++
      leBytes128 (simdRev32_128 (word128OfBytesLE ([w0, w1, w2, w3, w4, w5, w6, w7].flatMap leBytes32) 16)) =
      [w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 4)
  set lo := leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3
  set hi := leBytes32 w4 ++ leBytes32 w5 ++ leBytes32 w6 ++ leBytes32 w7
  have hlen_lo : lo.length = 16 := by simp [lo, Carbon.Pure.leBytes32_length]
  have hlen_hi : hi.length = 16 := by simp [hi, Carbon.Pure.leBytes32_length]
  rw [show [w0, w1, w2, w3, w4, w5, w6, w7].flatMap leBytes32 = lo ++ hi by simp [lo, hi, List.append_assoc]]
  have hw0 : word128OfBytesLE (lo ++ hi) 0 = word128OfBytesLE lo 0 := by
    rw [← Carbon.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (lo ++ hi) 0),
        Carbon.Pure.leBytes128_word128OfBytesLE (by rw [List.length_append, hlen_lo, hlen_hi]; omega),
        List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hw16 : word128OfBytesLE (lo ++ hi) 16 = word128OfBytesLE hi 0 := by
    rw [← Carbon.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (lo ++ hi) 16),
        Carbon.Pure.leBytes128_word128OfBytesLE (by rw [List.length_append, hlen_lo, hlen_hi]),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  rw [hw0, hw16]
  obtain ⟨e0, e1, e2, e3⟩ := extract32_word128_leBytes32_quad w0 w1 w2 w3
  obtain ⟨e4, e5, e6, e7⟩ := extract32_word128_leBytes32_quad w4 w5 w6 w7
  unfold simdRev32_128; rw [e0, e1, e2, e3, e4, e5, e6, e7, leBytes128_pack4_32, leBytes128_pack4_32]
  simp only [leBytes32_simdRev32Word, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem cst32_off100Atom_bytes_eq : cst32_off100Atom.bytes = shaStateBytes sha256IV := by decide
theorem roData_sha256IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst32_off100Atom pl ⊢ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) := by
  rw [← cst32_off100Atom_bytes_eq]; exact roDataAtomLoaded_noRelocs (atom := cst32_off100Atom) (pl := pl) rfl rfl
theorem intro_sha256IV_ro {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx
    (Entails.trans hcrypto (Entails.trans (by unfold ProtocolCryptoCtx; sep_cancel) (roData_sha256IV_ptsTo pl))))

/-- 144-byte (`0x90` B) memory encoding of `hmac::Hmac<sha2::Sha256>`. -/
@[expose] def hmacSha256Bytes (F : ShaCompress) (key streamed bufPad : List (BitVec 8)) : List (BitVec 8) :=
  let nblk := streamed.length / 64
  let pos := streamed.length % 64
  streamed.drop (64 * nblk) ++ bufPad ++ [BitVec.ofNat 8 pos] ++
    shaStateBytes ((chunks64 (streamed.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))) ++
    leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64

theorem hmacSha256Bytes_length (F : ShaCompress) (key streamed bufPad : List (BitVec 8))
    (hpad : bufPad.length = 63 - streamed.length % 64) : (hmacSha256Bytes F key streamed bufPad).length = 144 := by
  unfold hmacSha256Bytes; dsimp only
  have hrem : (streamed.drop (64 * (streamed.length / 64))).length = streamed.length % 64 := by rw [List.length_drop]; omega
  simp only [List.length_append, List.length_singleton, hrem, hpad, shaStateBytes_length, Carbon.Pure.leBytes64_length]; omega

/-- Fractional ownership of `hmac::Hmac<sha2::Sha256>` (`144` B = `0x90` B) at `ptr`. -/
@[expose] def HmacSha256At (F : ShaCompress) (ptr : BitVec 64) (dq : Dfrac) (key streamed : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPad : List (BitVec 8),
    ⌜ptr.toNat % 4 = 0 ∧ ptr.toNat + 144 ≤ 2 ^ 64 ∧ bufPad.length = 63 - streamed.length % 64⌝ ∗
    ptsTo ptr dq (hmacSha256Bytes F key streamed bufPad)

/-- Exclusive (`.full`) ownership of `hmac::Hmac<sha2::Sha256>` (`144` B = `0x90` B) at `ptr`. -/
abbrev HmacSha256Own (F : ShaCompress) (ptr : BitVec 64) (key streamed : List (BitVec 8)) : SepProp :=
  HmacSha256At F ptr .full key streamed

theorem hmacOwn_intro (F : ShaCompress) (ptr : BitVec 64) (key streamed bufPad : List (BitVec 8))
    (hal : ptr.toNat % 4 = 0) (h144 : ptr.toNat + 144 ≤ 2 ^ 64)
    (hpad : bufPad.length = 63 - streamed.length % 64) :
    ptsTo ptr .full (hmacSha256Bytes F key streamed bufPad) ⊢ |==> HmacSha256Own F ptr key streamed := by
  dsimp only [HmacSha256Own, HmacSha256At]
  exact Entails.trans (Entails.trans (pure_sepConj_intro_left ⟨hal, h144, hpad⟩ Entails.rfl)
    (sepExists_intro (fun bp => ⌜ptr.toNat % 4 = 0 ∧ ptr.toNat + 144 ≤ 2 ^ 64 ∧
      bp.length = 63 - streamed.length % 64⌝ ∗ ptsTo ptr .full (hmacSha256Bytes F key streamed bp)) bufPad))
    (Carbon.bupd_intro _)

theorem hmacBytes_split (F : ShaCompress) (ptr : BitVec 64) (dq : Dfrac) (key streamed bufPad : List (BitVec 8))
    (_h144 : ptr.toNat + 144 ≤ 2 ^ 64) (hpad : bufPad.length = 63 - streamed.length % 64) :
    ptsTo ptr dq (hmacSha256Bytes F key streamed bufPad) =
      (ptsTo ptr dq (streamed.drop (64 * (streamed.length / 64))) ∗
       ptsTo (ptr + BitVec.ofNat 64 (streamed.length % 64)) dq bufPad ∗
       ptsToU8 (ptr + 63#64) dq (BitVec.ofNat 8 (streamed.length % 64)) ∗
       ptsTo (ptr + 64#64) dq (shaStateBytes
         ((chunks64 (streamed.take (64 * (streamed.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))) ∗
       ptsToU64 (ptr + 96#64) dq (BitVec.ofNat 64 (1 + streamed.length / 64)) ∗
       ptsTo (ptr + 104#64) dq (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
       ptsToU64 (ptr + 136#64) dq 1#64) := by
  unfold hmacSha256Bytes ptsToU8 ptsToU64; dsimp only
  have hrem : (streamed.drop (64 * (streamed.length / 64))).length = streamed.length % 64 := by rw [List.length_drop]; omega
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [hrem, hpad, Carbon.Pure.leBytes64_length]; omega), hrem,
      ptsTo_append (by simp [hpad, Carbon.Pure.leBytes64_length]; omega), hpad,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), List.length_singleton,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), shaStateBytes_length,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), Carbon.Pure.leBytes64_length,
      ptsTo_append (by simp [Carbon.Pure.leBytes64_length]), shaStateBytes_length,
      show (ptr + BitVec.ofNat 64 (streamed.length % 64)) + BitVec.ofNat 64 (63 - streamed.length % 64) = ptr + 63#64 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show streamed.length % 64 + (63 - streamed.length % 64) = 63 by omega]]
  simp only [Carbon.atomAddr_add_off_add]

theorem chunk48_hmacBytes_eq (F : ShaCompress) (key streamed bufPad : List (BitVec 8))
    (hpad : bufPad.length = 63 - streamed.length % 64) :
    leBytes128 (word128OfBytesLE (hmacSha256Bytes F key streamed bufPad) 48) =
      (streamed.drop (64 * (streamed.length / 64)) ++ bufPad).drop 48 ++ [BitVec.ofNat 8 (streamed.length % 64)] := by
  set pref := streamed.drop (64 * (streamed.length / 64)) ++ bufPad
  have h63 : pref.length = 63 := by rw [List.length_append, List.length_drop, hpad]; omega
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by rw [hmacSha256Bytes_length F key streamed bufPad hpad]; omega)]
  unfold hmacSha256Bytes; dsimp only; simp only [List.append_assoc]
  rw [← List.append_assoc (streamed.drop _) bufPad, show streamed.drop _ ++ bufPad = pref from rfl,
      List.drop_append_of_le_length (by omega), ← List.append_assoc _ [BitVec.ofNat 8 (streamed.length % 64)],
      List.take_append_of_le_length (by simp [h63]), List.take_of_length_le (by simp [h63])]

/-! ## 2. Stepping, Framing, & Spatial Helpers -/

theorem reaches_bupd_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (h : A ⊢ |==> B) (heq : P = (A ∗ R)) (hcont : Reaches onExit pc (B ∗ R) post) : Reaches onExit pc P post := by
  rw [heq]; exact Reaches.bupd_left (Entails.trans (sepConj_mono h Entails.rfl) (Carbon.bupd_frame_r B R)) hcont
theorem ptsTo_demote_eq (addr : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := hlen ▸ ptsTo_uninit_of_full addr bs
theorem ptsTo_merge_at (ptr : BitVec 64) (dq : Dfrac) (a b : List (BitVec 8)) (k : Nat)
    (hk : a.length = k) (h2 : k + b.length ≤ 2 ^ 64) :
    (ptsTo ptr dq a ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq b) = ptsTo ptr dq (a ++ b) := by
  conv_rhs => rw [ptsTo_append (by omega), hk]
theorem merge_ptsTo_qpair2 (base : BitVec 64) (u0 u1 u2 u3 : BitVec 128) :
    (ptsTo base .full (leBytes128 u0 ++ leBytes128 u1) ∗
      ptsTo (base + 32#64) .full (leBytes128 u2 ++ leBytes128 u3)) =
    ptsTo base .full ((leBytes128 u0 ++ leBytes128 u1) ++ (leBytes128 u2 ++ leBytes128 u3)) :=
  ptsTo_merge_at base .full _ _ 32 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length])
theorem demote_63_plus_zero1 (base p63 : BitVec 64) (hp : p63 = base + BitVec.ofNat 64 63) :
    (ptsToUninit base 63 ∗ ptsTo p63 .full [0#8]) ⊢ |==> ptsToUninit base 64 := by
  refine Entails.trans (sepConj_mono Entails.rfl (ptsTo_demote_eq _ [0#8] rfl))
    (Entails.trans (Carbon.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_)))
  dsimp only [List.length]; rw [show (0 + 1 : Nat) = 1 from rfl, hp, ← @ptsToUninit_add base 63 1 (by decide)]
theorem reaches_materialize_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (heq : P = (ptsToUninit addr len ∗ R))
    (hcont : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post := heq ▸ Reaches.materialize_uninit addr len hcont
theorem reachesAt_done {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    (h : P ⊢ Q) : Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.conseq h (fun _ => Entails.rfl) (Reaches.refl onExit pc Q)
theorem reaches_pure_left2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B) post) : Reaches onExit pc ((⌜φ⌝ ∗ A) ∗ B) post := by
  rw [sepConj_assoc]; exact Reaches.pure_left h
theorem reaches_spec_pure4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 A4 B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ B) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ ⌜φ⌝ ∗ B) post :=
  Reaches.conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.rfl) (Reaches.pure_left h)
theorem bind_reaches_frame' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (midPc : BitVec 64) {P A : SepProp} (R B : SepProp) {post : BitVec 64 → SepProp}
    (hsplit : P = (R ∗ A)) (h1 : Reaches onExit pc A (fun pc' => ⌜pc' = midPc⌝ ∗ B))
    (h2 : Reaches onExit midPc (B ∗ R) post) : Reaches onExit pc P post := by
  rw [hsplit, sepConj_comm]; exact (Carbon.ReachesAt.frame R h1).to_reaches h2

class FindRegsOwn (P : SepProp) (r : outParam MachineRegs) : Prop
instance (r : MachineRegs) : FindRegsOwn (regsOwn r) r := ⟨⟩
instance {A B : SepProp} {r : MachineRegs} [FindRegsOwn A r] : FindRegsOwn (A ∗ B) r := ⟨⟩
instance (priority := low) {A B : SepProp} {r : MachineRegs} [FindRegsOwn B r] : FindRegsOwn (A ∗ B) r := ⟨⟩

theorem reachesAt_reg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {r : MachineRegs} [FindRegsOwn P r] {Φ : MachineRegs → Prop} {Rest : MachineRegs → SepProp}
    (hφ : Φ r) (hrest : P ⊢ Rest r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r' : MachineRegs, ⌜Φ r'⌝ ∗ Rest r') :=
  reachesAt_done (Entails.trans (pure_sepConj_intro_left hφ hrest)
    (sepExists_intro (fun r' => ⌜Φ r'⌝ ∗ Rest r') r))

@[expose] def Simd8Eq (a rb : MachineRegs) : Prop :=
  a.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧ a.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  a.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧ a.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  a.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧ a.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  a.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧ a.simd.v15.truncate 64 = rb.simd.v15.truncate 64
theorem simd8_init (rb : MachineRegs) : Simd8Eq rb rb := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem simd_ch {a b rb : MachineRegs} (h : CalleeSavedPreserved a b) (e : Simd8Eq a rb) : Simd8Eq b rb :=
  ⟨h.d8_eq.trans e.1, h.d9_eq.trans e.2.1, h.d10_eq.trans e.2.2.1, h.d11_eq.trans e.2.2.2.1,
    h.d12_eq.trans e.2.2.2.2.1, h.d13_eq.trans e.2.2.2.2.2.1, h.d14_eq.trans e.2.2.2.2.2.2.1,
    h.d15_eq.trans e.2.2.2.2.2.2.2⟩
theorem csp_of_keep {rb r : MachineRegs}
    (hsp : r.sp = rb.sp) (h19 : r.x19 = rb.x19) (h20 : r.x20 = rb.x20)
    (h21 : r.x21 = rb.x21) (h22 : r.x22 = rb.x22) (h23 : r.x23 = rb.x23)
    (h24 : r.x24 = rb.x24) (h25 : r.x25 = rb.x25) (h26 : r.x26 = rb.x26)
    (h27 : r.x27 = rb.x27) (h28 : r.x28 = rb.x28) (h29 : r.x29 = rb.x29)
    (hd : Simd8Eq r rb) : CalleeSavedPreserved rb r :=
  { sp_eq := hsp, x19_eq := h19, x20_eq := h20, x21_eq := h21, x22_eq := h22,
    x23_eq := h23, x24_eq := h24, x25_eq := h25, x26_eq := h26, x27_eq := h27, x28_eq := h28, x29_eq := h29,
    d8_eq := hd.1, d9_eq := hd.2.1, d10_eq := hd.2.2.1, d11_eq := hd.2.2.2.1,
    d12_eq := hd.2.2.2.2.1, d13_eq := hd.2.2.2.2.2.1, d14_eq := hd.2.2.2.2.2.2.1, d15_eq := hd.2.2.2.2.2.2.2 }

theorem simdRev32Word_fold (w : BitVec 32) :
    0#32 ||| (((w >>> 0) &&& 0xff#32) <<< 24) ||| (((w >>> 8) &&& 0xff#32) <<< 16) |||
      (((w >>> 16) &&& 0xff#32) <<< 8) ||| (((w >>> 24) &&& 0xff#32) <<< 0) = simdRev32Word w := rfl
theorem simdRev32Word_quad_eq (v : BitVec 128) :
    simdRev32Word (v.extractLsb' 96 32) ++ simdRev32Word (v.extractLsb' 64 32) ++
      simdRev32Word (v.extractLsb' 32 32) ++ simdRev32Word (v.extractLsb' 0 32) = simdRev32_128 v := rfl
theorem trunc32_255 : BitVec.truncate 32 255#64 = 0xff#32 := rfl
theorem add1_1 : (1 : Nat) + 1 = 2 := rfl
theorem add2_1 : (2 : Nat) + 1 = 3 := rfl
theorem mul2_8 : (2 : Nat) * 8 = 16 := rfl
theorem mul3_8 : (3 : Nat) * 8 = 24 := rfl
theorem sub3_1 : (3 : Nat) - 1 = 2 := rfl
theorem sub3_2 : (3 : Nat) - 2 = 1 := rfl
scoped macro "norm_rev32" : tactic =>
  `(tactic| simp only [Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range',
      List.forIn_cons, List.forIn_nil, List.forIn'_cons, List.forIn'_nil,
      Id.run, Pure.pure, Bind.bind, pure, bind, Nat.zero_add, add1_1, add2_1,
      Nat.zero_mul, Nat.one_mul, Nat.sub_self, sub3_1, sub3_2, mul2_8, mul3_8, trunc32_255,
      simdRev32Word_fold, simdRev32Word_quad_eq, shaStateBytes_rev32_pair_eq])

theorem rev64_768_eq :
    leBytes64 (rev64 (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64) ||| 512#64)) = toBEBytes 8 768#64 := by
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64) ||| 512#64) = 768#64 by decide, leBytes64_rev64_eq_toBEBytes_8]

theorem split_byte48_zero8 (base p41 p48 p49 : BitVec 64)
    (hp41 : p41 = base + 41#64) (hp48 : p48 = base + 48#64) (hp49 : p49 = base + 49#64) :
    (ptsTo p41 .full (leBytes64 0#64) ∗ ptsToUninit p49 15) ⊢
    |==> (ptsTo p41 .full (List.replicate 7 0#8) ∗ ptsToUninit p48 16) := by
  rw [hp41, hp48, hp49, show (leBytes64 0#64 : List (BitVec 8)) = List.replicate 7 0#8 ++ [0#8] by decide,
      ptsTo_append (by simp), List.length_replicate, Carbon.atomAddr_add_off_add base 41 7, sepConj_assoc]
  refine Entails.trans (sepConj_mono Entails.rfl
    (Entails.trans (sepConj_mono (ptsTo_demote_eq _ [0#8] rfl) Entails.rfl) (Carbon.bupd_frame_r _ _)))
    (Entails.trans (Carbon.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_)))
  dsimp only [List.length]; rw [show (0 + 1 : Nat) = 1 from rfl, show base + BitVec.ofNat 64 (41 + 7) = base + 48#64 from rfl,
      show base + 49#64 = (base + 48#64) + BitVec.ofNat 64 1 by rw [Carbon.atomAddr_add_off_add], ← @ptsToUninit_add (base + 48#64) 1 15 (by decide)]
theorem merge_outerBlk_64 (base p32 p33 p41 p48 : BitVec 64) (inner : List (BitVec 8))
    (hp32 : p32 = base + 32#64) (hp33 : p33 = base + 33#64)
    (hp41 : p41 = base + 41#64) (hp48 : p48 = base + 48#64) (hi32 : inner.length = 32) :
    (ptsTo base .full inner ∗ ptsTo p32 .full [0x80#8] ∗ ptsTo p33 .full (leBytes64 0#64) ∗
      ptsTo p41 .full (List.replicate 7 0#8) ∗ ptsTo p48 .full (leBytes64 0#64 ++ toBEBytes 8 768#64)) =
    ptsTo base .full (inner ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64) := by
  rw [hp32, hp33, hp41, hp48, ← sepConj_assoc, ptsTo_merge_at base .full inner [0x80#8] 32 hi32 (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 33 (by simp [hi32]) (by simp [Carbon.Pure.leBytes64_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 41 (by simp [hi32, Carbon.Pure.leBytes64_length]) (by simp),
      ptsTo_merge_at base .full _ _ 48 (by simp [hi32, Carbon.Pure.leBytes64_length]) (by simp [Carbon.Pure.leBytes64_length])]
  congr 1; simp only [List.append_assoc]; congr 2
theorem split_pref56_at (base p32 p56 : BitVec 64) (rem pref56 : List (BitVec 8)) (pos : Nat)
    (hp32 : p32 = base + 32#64) (hp56 : p56 = base + 56#64) (hrem : rem.length = pos) (h56 : pos < 56)
    (hpref : pref56 = rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8) :
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) ⊢
      |==> (ptsTo base .full (leBytes128 (word128OfBytesLE pref56 0) ++ leBytes128 (word128OfBytesLE pref56 16)) ∗
        ptsTo p32 .full (leBytes128 (word128OfBytesLE pref56 32) ++ leBytes64 (word64OfBytesLE pref56 48)) ∗ ptsToUninit p56 8) := by
  have hlen56 : pref56.length = 56 := by simp [hpref, hrem]; omega
  rw [hp32, hp56, show List.replicate (63 - pos) 0#8 = List.replicate (55 - pos) 0#8 ++ List.replicate 8 0#8 by
        rw [← List.replicate_add]; congr 1; omega, ← List.append_assoc, ← hpref, ptsTo_append (by simp [hlen56]), hlen56]
  refine Entails.trans (sepConj_mono Entails.rfl (ptsTo_demote_eq _ _ rfl))
    (Entails.trans (Carbon.bupd_frame_l _ _) (bupd_mono (Entails.of_eq ?_)))
  conv_lhs => enter [1]; rw [bytes56_chunks pref56 hlen56, List.append_assoc _ (leBytes128 (word128OfBytesLE pref56 32)),
    ptsTo_append (by simp [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length]),
    show (leBytes128 (word128OfBytesLE pref56 0) ++ leBytes128 (word128OfBytesLE pref56 16)).length = 32 by simp [Carbon.Pure.leBytes128_length]]
  exact sepConj_assoc _ _ _
theorem merge_blkIn32_at (p32 p56 : BitVec 64) (pref56 : List (BitVec 8)) (hp56 : p56 = p32 + 24#64) (bw : BitVec 64) :
    (ptsTo p32 .full (leBytes128 (word128OfBytesLE pref56 32) ++ leBytes64 (word64OfBytesLE pref56 48)) ∗ ptsTo p56 .full (leBytes64 bw)) =
    ptsTo p32 .full (leBytes128 (word128OfBytesLE pref56 32) ++ leBytes128 (bw ++ word64OfBytesLE pref56 48)) := by
  rw [hp56, Carbon.Pure.leBytes128_append, ← List.append_assoc, ptsTo_merge_at p32 .full _ _ 24
    (by simp [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length]) (by simp [Carbon.Pure.leBytes64_length])]
theorem merge_blk2_32_at (p32 p48 p56 : BitVec 64) (hp48 : p48 = p32 + 16#64) (hp56 : p56 = p32 + 24#64) (bw : BitVec 64) :
    (ptsTo p32 .full (leBytes128 0#128) ∗ ptsTo p48 .full (leBytes64 0#64) ∗ ptsTo p56 .full (leBytes64 bw)) =
    ptsTo p32 .full (leBytes128 0#128 ++ leBytes128 (bw ++ 0#64)) := by
  rw [hp48, hp56, Carbon.Pure.leBytes128_append, ← List.append_assoc, ← sepConj_assoc,
      ptsTo_merge_at p32 .full _ _ 16 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes64_length]),
      ptsTo_merge_at p32 .full _ _ 24 (by simp [Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length]) (by simp [Carbon.Pure.leBytes64_length])]
theorem blkIn_qpair_eq (pref56 : List (BitVec 8)) (bw : BitVec 64) (tot : Nat)
    (hpref56 : pref56.length = 56) (hbw : leBytes64 bw = toBEBytes 8 (BitVec.ofNat 64 (8 * tot))) :
    (leBytes128 (word128OfBytesLE pref56 0) ++ leBytes128 (word128OfBytesLE pref56 16)) ++
      (leBytes128 (word128OfBytesLE pref56 32) ++ leBytes128 (bw ++ word64OfBytesLE pref56 48)) =
    pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * tot)) := by
  rw [Carbon.Pure.leBytes128_append, hbw, ← List.append_assoc, ← List.append_assoc, ← bytes56_chunks pref56 hpref56]
theorem blk2_qpair_eq (bw : BitVec 64) (tot : Nat) (hbw : leBytes64 bw = toBEBytes 8 (BitVec.ofNat 64 (8 * tot))) :
    (leBytes128 0#128 ++ leBytes128 0#128) ++ (leBytes128 0#128 ++ leBytes128 (bw ++ 0#64)) =
    List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * tot)) := by
  rw [Carbon.Pure.leBytes128_append, hbw, show (leBytes128 0#128 : List (BitVec 8)) = List.replicate 16 0#8 by decide,
      show (leBytes64 0#64 : List (BitVec 8)) = List.replicate 8 0#8 by decide]; simp

/-! ## 3. `Hmac<Sha256>` Specifications & `finalize_fixed` Machine Proof -/

@[expose] def hmacNewFromSliceSpecGen (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (compressStackNeed : Nat) : AbiSpec where
  stackNeed := 544 + compressStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧ outPtr.toNat % 4 = 0 ∧
      outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 61⌝ ∗
    ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv
  post := fun _ _ =>
    ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv
@[expose] def hmacNewFromSliceSpec (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) : AbiSpec where
  stackNeed := 4640
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧ outPtr.toNat % 4 = 0 ∧
      outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60⌝ ∗
    ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv
  post := fun _ _ =>
    ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv
theorem hmacNewFromSliceSpec_frameX16 (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) :
    (hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem hmacNewFromSliceSpec_frameX30 (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) :
    (hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[expose] def hmacFinalizeFixedSpecGen (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8))
    (compressStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + compressStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ 1 + streamed.length / 64 < 2 ^ 55⌝ ∗
    ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv
  post := fun _ _ => ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv
@[expose] def hmacFinalizeFixedSpec (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) : AbiSpec where
  stackNeed := 4240
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ streamed.length < 2 ^ 59⌝ ∗
    ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv
  post := fun _ _ => ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv
theorem hmacFinalizeFixedSpec_frameX16 (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) :
    (hmacFinalizeFixedSpec F shaInv outPtr selfPtr key streamed).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem hmacFinalizeFixedSpec_frameX30 (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) :
    (hmacFinalizeFixedSpec F shaInv outPtr selfPtr key streamed).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
theorem hmac_finalize_fixed_atom_ok_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (outPtr selfPtr : BitVec 64)
    (key streamed : List (BitVec 8)) (compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hmacFinalizeFixedAtom pl)
    (v48 : pl.veneerAt hmacFinalizeFixedAtom.id 0x48 = none)
    (v70 : pl.veneerAt hmacFinalizeFixedAtom.id 0x70 = none)
    (vb0 : pl.veneerAt hmacFinalizeFixedAtom.id 0xb0 = none)
    (v100 : pl.veneerAt hmacFinalizeFixedAtom.id 0x100 = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx
      (hmacFinalizeFixedSpecGen F shaInv outPtr selfPtr key streamed compressStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; have hsp_lt := rb.sp.isLt; have hsimd := simd8_init rb
  dsimp only [hmacFinalizeFixedSpecGen, HmacSha256Own]
  sym_open_inv HmacSha256At as ⟨bufPad, hx0, hx1, hout32, hstreamMax, hselfAl, hself144, hpadLen⟩
  subst hx0 hx1; sep_rw [hmacBytes_split F rb.x1 .full key streamed bufPad hself144 hpadLen]
  set nblk := streamed.length / 64; set pos := streamed.length % 64; set rem := streamed.drop (64 * nblk)
  set ipadSt := (chunks64 (streamed.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hzxPos : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by interval_cases pos <;> decide
  sym_stack_alloc 144; have h144_sp : 144 ≤ rb.sp.toNat := by omega
  let sp := rb.sp - 144#64
  have hsp_nat : sp.toNat = rb.sp.toNat - 144 := by rw [BitVec.toNat_sub_of_le h144_sp]; rfl
  stack_frame split (rb.sp - 144#64) [64, 16, 8, 8, 16, 16, 16]; sym_block to 0x44
  have hdemotePad : (ptsTo (rb.x1 + BitVec.ofNat 64 pos) .full bufPad ∗ ptsToU8 (rb.x1 + 63#64) .full (BitVec.ofNat 8 pos)) ⊢
      |==> (ptsToUninit (rb.x1 + BitVec.ofNat 64 pos) 1 ∗ ptsToUninit (rb.x1 + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
    unfold ptsToU8
    have ha : (rb.x1 + BitVec.ofNat 64 pos) + BitVec.ofNat 64 bufPad.length = rb.x1 + 63#64 := by
      rw [hpadLen, BitVec.add_assoc, ← BitVec.ofNat_add, show pos + (63 - pos) = 63 by omega]
    rw [← ha, ← ptsTo_append (by rw [hpadLen, List.length_singleton]; omega)]
    refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
    rw [List.length_append, hpadLen, List.length_singleton, show (63 - pos) + 1 = 1 + (63 - pos) by omega,
        ← Carbon.atomAddr_add_off_add rb.x1 pos 1, ← Carbon.ptsToUninit_merge_step (by omega)]
  refine reaches_bupd_frame hdemotePad (by sep_perm) ?_; rw [eor63_of_lt64 hpos64, hzxPos]; sym_step
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  conv => enter [3]; rw [← htoNat63]
  sym_call hmemset; have hsimd := simd_ch hcs hsimd
  have hzero8 : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := rfl
  have h80 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 := rfl
  simp only [htoNat63, hzero8, h80]
  have hmergePad : (ptsTo rb.x1 .full rem ∗ ptsTo (rb.x1 + BitVec.ofNat 64 pos) .full [0x80#8] ∗
        ptsTo (rb.x1 + BitVec.ofNat 64 (pos + 1)) .full (List.replicate (63 - pos) 0#8)) =
      ptsTo rb.x1 .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
    rw [List.append_assoc, ptsTo_append (by simp [hremLen]; omega), hremLen, ptsTo_append (by simp; omega),
        List.length_singleton, Carbon.atomAddr_add_off_add]
  sep_rw [hmergePad]
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + streamed.length))) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8, show 64 * (1 + nblk) + pos = 64 + streamed.length by omega]
  set innerSt := sha256FinalizeState F (64 + streamed.length) rem ipadSt
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  have houter64 : outerBlk.length = 64 := by
    have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length]
    simp [outerBlk, hi32]
  set outerSt := F opadSt outerBlk
  let rKeepB4 : SepProp := ptsToUninit rb.x0 32 ∗ ptsToU64 (rb.x1 + 96#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
    ptsTo (sp + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (sp + 80#64) .full (leBytes64 rb.x25) ∗
    ptsToUninit (sp + 88#64) 8 ∗ ptsTo (sp + 96#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp + 112#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (sp + 128#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let bB4 : SepProp := ∃ₛ rb4 : MachineRegs,
      ⌜rb4.sp = sp ∧ rb4.x19 = rb.x0 ∧ rb4.x20 = rb.x1 ∧ rb4.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) ∧
        rb4.x26 = rb.x26 ∧ rb4.x27 = rb.x27 ∧ rb4.x28 = rb.x28 ∧ Simd8Eq rb4 rb⌝ ∗
      ctx ∗ regsOwn rb4 ∗ StackBelow sp compressStackNeed ∗ ptsToUninit sp 64 ∗ ptsToUninit rb.x1 64 ∗
      ptsTo (rb.x1 + 64#64) .full (shaStateBytes innerSt) ∗ ptsTo (rb.x1 + 104#64) .full (shaStateBytes opadSt) ∗
      ptsToU64 (rb.x1 + 136#64) .full 1#64 ∗ shaInv
  stack_frame split (rb.sp - 144#64) [32, 32]
  refine bind_reaches_frame' (pl.atomAddr hmacFinalizeFixedAtom.id + 0xb4#64) rKeepB4 bB4 (by dsimp only [rKeepB4, sp]; sep_perm) ?_ ?_
  · sym_step; sym_branch hbr
    · have h56 : pos < 56 := by revert hbr; interval_cases pos <;> decide
      set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
      have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
      refine reaches_bupd_frame (split_pref56_at rb.x1 (rb.x1 + 32#64) (rb.x1 + 56#64) rem pref56 pos rfl rfl hremLen h56 rfl) (by sep_perm) ?_
      sym_block to 0xa8; sep_rw [merge_blkIn32_at (rb.x1 + 32#64) (rb.x1 + 56#64) pref56 (by rw [Carbon.atomAddr_add_off_add])]
      sym_block to 0xb0; sep_rw [merge_ptsTo_qpair2 sp, merge_ptsTo_qpair2 rb.x1]
      set blkIn := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + streamed.length)))
      have hblkIn64 : blkIn.length = 64 := by simp [blkIn, hpref56]
      rw [blkIn_qpair_eq pref56 _ (64 + streamed.length) hpref56 hbitlen]
      sym_call (hsha256 (rb.x1 + 64#64) sp .full ipadSt 1 blkIn); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blkIn hblkIn64, List.foldl_cons, List.foldl_nil,
          show F ipadSt blkIn = innerSt by unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blkIn, pref56]]
      refine reaches_bupd_frame (ptsTo_demote_eq sp blkIn hblkIn64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq rb.x1 blkIn hblkIn64) (by sep_perm) ?_
      dsimp only [bB4, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
    · have h56 : ¬(pos < 56) := by revert hbr; interval_cases pos <;> decide
      set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
      have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
      rw [bytes64_chunks4 blk1 hblk1_64]; sym_block to 0x70; sep_rw [merge_ptsTo_qpair2 sp]
      rw [show (leBytes128 (word128OfBytesLE blk1 0) ++ leBytes128 (word128OfBytesLE blk1 16)) ++
            (leBytes128 (word128OfBytesLE blk1 32) ++ leBytes128 (word128OfBytesLE blk1 48)) =
            blk1 by rw [← List.append_assoc, ← bytes64_chunks4 blk1 hblk1_64], ← bytes64_chunks4 blk1 hblk1_64]
      sym_call (hsha256 (rb.x1 + 64#64) sp .full ipadSt 1 blk1); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
      refine reaches_bupd_frame (ptsTo_demote_eq sp blk1 hblk1_64) (by sep_perm) ?_
      dsimp only [sp]; stack_frame split (rb.sp - 144#64) [32, 32]
      refine reaches_bupd_frame (ptsTo_demote_eq rb.x1 blk1 hblk1_64) (by sep_perm) ?_
      stack_frame split rb.x1 [16, 32, 8, 8]; sym_block to 0x88
      have hreshuf48 : (ptsTo rb.x1 .full (leBytes128 0#128) ∗ ptsTo (rb.x1 + 16#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) =
          (ptsTo rb.x1 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ ptsTo (rb.x1 + 32#64) .full (leBytes128 0#128)) := by
        rw [ptsTo_merge_at rb.x1 .full _ _ 16 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length]),
            ← List.append_assoc, ← ptsTo_merge_at rb.x1 .full _ _ 32 (by simp [Carbon.Pure.leBytes128_length]) (by simp [Carbon.Pure.leBytes128_length])]
      sep_rw [hreshuf48]; sym_block to 0xa8
      sep_rw [merge_blk2_32_at (rb.x1 + 32#64) (rb.x1 + 48#64) (rb.x1 + 56#64) (by rw [Carbon.atomAddr_add_off_add]) (by rw [Carbon.atomAddr_add_off_add])]
      sym_block to 0xb0; sep_rw [merge_ptsTo_qpair2 sp, merge_ptsTo_qpair2 rb.x1]
      set blk2 := List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + streamed.length)))
      have hblk2_64 : blk2.length = 64 := by simp [blk2]
      rw [blk2_qpair_eq _ (64 + streamed.length) hbitlen]
      sym_call (hsha256 (rb.x1 + 64#64) sp .full (F ipadSt blk1) 1 blk2); have hsimd := simd_ch hcs hsimd
      rw [chunks64_exact_one blk2 hblk2_64, List.foldl_cons, List.foldl_nil,
          show F (F ipadSt blk1) blk2 = innerSt by unfold innerSt sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1, blk2]]
      refine reaches_bupd_frame (ptsTo_demote_eq sp blk2 hblk2_64) (by sep_perm) ?_
      refine reaches_bupd_frame (ptsTo_demote_eq rb.x1 blk2 hblk2_64) (by sep_perm) ?_
      dsimp only [bB4, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
  · dsimp only [bB4, rKeepB4, sp]
    refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun rb4 => ?_
    refine reaches_pure_left2 fun ⟨hb4_sp, hb4_19, hb4_20, hb4_22, hx26, hx27, hx28, hsimd4⟩ => ?_
    have hsp16_b4 : rb4.sp.toNat % 16 = 0 := by rw [hb4_sp, hsp_nat]; omega
    stack_frame split (rb.sp - 144#64) [32, 32]; stack_frame split rb.x1 [32, 1, 8, 8, 15]
    rw [bytes32_chunks2 (shaStateBytes innerSt) (shaStateBytes_length innerSt)]; sym_block to 0xe8
    refine reaches_bupd_frame (split_byte48_zero8 rb.x1 (rb.x1 + 41#64) (rb.x1 + 48#64) (rb.x1 + 49#64) rfl rfl rfl) (by sep_perm) ?_
    sym_block to 0xf0; norm_rev32
    rw [rev64_768_eq, hb4_22, hb4_sp, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 from rfl]
    sep_rw [merge_outerBlk_64 rb.x1 (rb.x1 + 32#64) (rb.x1 + 33#64) (rb.x1 + 41#64) (rb.x1 + 48#64)
      (innerSt.toList.flatMap (toBEBytes 4)) rfl rfl rfl rfl (by rw [← shaStateBytes_rev32_pair_eq]; simp [Carbon.Pure.leBytes128_length])]
    rw [show innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64 = outerBlk from rfl, bytes64_chunks4 outerBlk houter64]
    sym_block to 0x100; sep_rw [merge_ptsTo_qpair2 sp]
    rw [show (leBytes128 (word128OfBytesLE outerBlk 0) ++ leBytes128 (word128OfBytesLE outerBlk 16)) ++
          (leBytes128 (word128OfBytesLE outerBlk 32) ++ leBytes128 (word128OfBytesLE outerBlk 48)) =
          outerBlk by rw [← List.append_assoc, ← bytes64_chunks4 outerBlk houter64], ← bytes64_chunks4 outerBlk houter64]
    sym_call (hsha256 (rb.x1 + 104#64) sp .full opadSt 1 outerBlk); have hsimd4 := simd_ch hcs hsimd4
    rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil, bytes32_chunks2 (shaStateBytes outerSt) (shaStateBytes_length outerSt)]
    refine reaches_bupd_frame (ptsTo_demote_eq sp outerBlk houter64) (by sep_perm) ?_
    dsimp only [sp]; stack_frame split (rb.sp - 144#64) [32, 32]
    refine reaches_bupd_frame (ptsTo_demote_eq rb.x1 outerBlk houter64) (by sep_perm) ?_
    stack_frame split rb.x1 [63, 1]; sym_block to 0x124
    refine reaches_bupd_frame (demote_63_plus_zero1 rb.x1 (rb.x1 + 63#64) rfl) (by sep_perm) ?_
    stack_frame split rb.x1 [16, 16, 16, 16]; sym_block; norm_rev32; rw [hmacFinalize_eq_hmacWith]
    stack_frame join rb.x1; stack_frame join (rb.sp - 144#64); sym_stack_free
    try rw [Nat.add_comm compressStackNeed 144]
    refine reachesAt_reg ?_ (by sep_frame); exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl hx26 hx27 hx28 rfl hsimd4

theorem hmac_finalize_fixed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacFinalizeFixedAtom.id) ctx (hmacFinalizeFixedSpec F shaInv outPtr selfPtr key streamed) := by
  have hgen := hmac_finalize_fixed_atom_ok_gen F shaInv outPtr selfPtr key streamed 4096
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    (hven _ 0x48) (hven _ 0x70) (hven _ 0xb0) (hven _ 0x100) hsha256 hmemset
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hgen rb 4240 hsp (Nat.le_refl _))
  dsimp only [hmacFinalizeFixedSpec, hmacFinalizeFixedSpecGen]
  sep_frame
  exact ⟨hpure.1, hpure.2.1, by omega, by omega⟩

end LibsignalBinary.Proofs.Protocol.CryptoHmacInit
