/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import GeneratedLean.ProtocolAtoms

/-!
# `<Hmac<Sha256> as KeyInit>::new_from_slice` Proof (`Protocol.CryptoHmacKeyInit`)

Shared chunk/reassembly helpers and `0-sorry` machine proof of `KeyInit::new_from_slice` over an
abstract compression function `F : ShaCompress` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded StackBelow bupd_mono pers_dup regsOwn
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (cst32_off100Atom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacNewFromSliceAtom hmacKeyPadded
  hmacIpadBlock hmacOpadBlock shaStateBytes_length sha256With_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length hmacSha256Bytes HmacSha256Own hmacNewFromSliceSpec
  hmacNewFromSliceSpecGen hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  toBEBytes_8_length chunks64_of_length_lt chunks64_exact_one sha256FinalizeState
  sha256Streaming_eq_sha256With leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq eor63_of_lt64
  bv_lsr6_eq_lt61 bv_and_mod64_eq_any bv_and_align64_eq_lt61 drop_step16 bytes32_chunks2
  bytes64_chunks4 roData_sha256IV_ptsTo hmacOwn_intro reaches_bupd_frame ptsTo_demote_eq
  ptsTo_merge_at merge_ptsTo_qpair2 demote_63_plus_zero1 reaches_materialize_frame
  reaches_pure_left2 reaches_spec_pure4 bind_reaches_frame' reachesAt_reg Simd8Eq simd8_init
  simd_ch csp_of_keep split_pref56_at merge_blkIn32_at merge_blk2_32_at blkIn_qpair_eq blk2_qpair_eq)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30 sha256CompressBlocksCallSpec_frameX16
  sha256CompressBlocksCallSpec_frameX30 hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  shaStateBytes_length sha256With_length hmacKeyPadded_length hmacIpadBlock_length
  hmacOpadBlock_length toBEBytes_8_length

/-! ## 1. Shared Chunk, XOR, & Reassembly Helpers -/

theorem bytes40_chunks (bs : List (BitVec 8)) (h : bs.length = 40) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++ leBytes64 (word64OfBytesLE bs 32) := by
  have h32 : bs.drop 32 = leBytes64 (word64OfBytesLE bs 32) ++ bs.drop 40 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), h32]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 40), List.append_assoc]

theorem bytes48_chunks3 (bs : List (BitVec 8)) (h : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 48), List.append_assoc]

private theorem bytes96_chunks6 (bs : List (BitVec 8)) (h : bs.length = 96) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32) ++
      leBytes128 (word128OfBytesLE bs 48) ++ leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 96), List.append_assoc]

theorem tail40_word128_eq (tail40 : List (BitVec 8)) (w : BitVec 64) (h40 : tail40.length = 40) :
    let tail48 := tail40 ++ leBytes64 w
    word128OfBytesLE tail40 0 = word128OfBytesLE tail48 0 ∧ word128OfBytesLE tail40 16 = word128OfBytesLE tail48 16 ∧
      leBytes64 (word64OfBytesLE tail40 32) ++ leBytes64 w = leBytes128 (word128OfBytesLE tail48 32) := by
  dsimp only; have h0 : word128OfBytesLE (tail40 ++ leBytes64 w) 0 = word128OfBytesLE tail40 0 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (tail40 ++ leBytes64 w) 0), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h40, AtomSep.Pure.leBytes64_length]),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE tail40 0), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    simp [List.take_append_of_le_length (by omega : 16 ≤ tail40.length)]
  have h16 : word128OfBytesLE (tail40 ++ leBytes64 w) 16 = word128OfBytesLE tail40 16 := by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE (tail40 ++ leBytes64 w) 16), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h40, AtomSep.Pure.leBytes64_length]),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE tail40 16), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h40])]
  have h32 : leBytes64 (word64OfBytesLE tail40 32) ++ leBytes64 w = leBytes128 (word128OfBytesLE (tail40 ++ leBytes64 w) 32) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h40, AtomSep.Pure.leBytes64_length]),
        List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp [h40]), List.take_of_length_le (by simp [h40, AtomSep.Pure.leBytes64_length])]
  exact ⟨h0.symm, h16.symm, h32⟩

private theorem sha256HashKey_eq_sha256With (F : ShaCompress) (key : List (BitVec 8)) :
    (sha256FinalizeState F key.length (key.drop (64 * (key.length / 64)))
      ((chunks64 (key.take (64 * (key.length / 64)))).foldl F sha256IV)).toList.flatMap (toBEBytes 4) = sha256With F key := by
  have htake : (key.take (64 * (key.length / 64))).length = 64 * (key.length / 64) := List.length_take_of_le (Nat.mul_div_le key.length 64)
  have hs := sha256Streaming_eq_sha256With F (key.take (64 * (key.length / 64))) (key.drop (64 * (key.length / 64)))
    (by rw [htake]; omega) (by rw [List.length_drop]; omega)
  rwa [show (key.take (64 * (key.length / 64))).length + (key.drop (64 * (key.length / 64))).length = key.length by
    rw [htake, List.length_drop]; omega, List.take_append_drop] at hs

private theorem extractLsb'_xor {w : Nat} (v c : BitVec w) (s len : Nat) :
    (v ^^^ c).extractLsb' s len = v.extractLsb' s len ^^^ c.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
private theorem leBytes64_xor_const64 (v c : BitVec 64) (b : BitVec 8)
    (h0 : c.extractLsb' 0 8 = b := by decide) (h1 : c.extractLsb' 8 8 = b := by decide)
    (h2 : c.extractLsb' 16 8 = b := by decide) (h3 : c.extractLsb' 24 8 = b := by decide)
    (h4 : c.extractLsb' 32 8 = b := by decide) (h5 : c.extractLsb' 40 8 = b := by decide)
    (h6 : c.extractLsb' 48 8 = b := by decide) (h7 : c.extractLsb' 56 8 = b := by decide) :
    leBytes64 (v ^^^ c) = (leBytes64 v).map (· ^^^ b) := by
  unfold leBytes64; simp only [extractLsb'_xor, h0, h1, h2, h3, h4, h5, h6, h7, List.map_cons, List.map_nil]
private theorem leBytes128_xor_const128 (v c : BitVec 128) (b : BitVec 8)
    (hlo : ∀ j < 8, (c.extractLsb' 0 64).extractLsb' (8 * j) 8 = b := by decide)
    (hhi : ∀ j < 8, (c.extractLsb' 64 64).extractLsb' (8 * j) 8 = b := by decide) :
    leBytes128 (v ^^^ c) = (leBytes128 v).map (· ^^^ b) := by
  rw [AtomSep.Pure.leBytes128_eq_append_leBytes64, AtomSep.Pure.leBytes128_eq_append_leBytes64, extractLsb'_xor, extractLsb'_xor,
      List.map_append, leBytes64_xor_const64 _ _ b (hlo 0 (by omega)) (hlo 1 (by omega)) (hlo 2 (by omega)) (hlo 3 (by omega))
        (hlo 4 (by omega)) (hlo 5 (by omega)) (hlo 6 (by omega)) (hlo 7 (by omega)),
      leBytes64_xor_const64 _ _ b (hhi 0 (by omega)) (hhi 1 (by omega)) (hhi 2 (by omega)) (hhi 3 (by omega))
        (hhi 4 (by omega)) (hhi 5 (by omega)) (hhi 6 (by omega)) (hhi 7 (by omega))]
private theorem xor36_xor6a_map (xs : List (BitVec 8)) : (xs.map (· ^^^ 0x36#8)).map (· ^^^ 0x6a#8) = xs.map (· ^^^ 0x5c#8) := by
  rw [List.map_map]; congr 1; funext b; rw [Function.comp_apply, BitVec.xor_assoc, show (0x36#8 ^^^ 0x6a#8) = 0x5c#8 by decide]
private theorem chunk48_b96_eq (b63 st32 : List (BitVec 8)) (p : BitVec 8) (hb : b63.length = 63) (hst : st32.length = 32) :
    leBytes128 (word128OfBytesLE ((b63 ++ [p]) ++ st32) 48) = b63.drop 48 ++ [p] := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hb, hst]), List.drop_append_of_le_length (by simp [hb]),
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hb]), List.take_of_length_le (by simp [hb])]

theorem ptsTo_split_64mul (ptr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8)) (h : xs.length ≤ 2 ^ 64) :
    ptsTo ptr dq xs = (ptsTo ptr dq (xs.take (64 * (xs.length / 64))) ∗
      ptsTo (ptr + BitVec.ofNat 64 (64 * (xs.length / 64))) dq (xs.drop (64 * (xs.length / 64)))) := by
  conv_lhs => rw [← List.take_append_drop (64 * (xs.length / 64)) xs,
    ptsTo_append (by rw [List.length_take_of_le (Nat.mul_div_le _ _), List.length_drop]; omega),
    List.length_take_of_le (Nat.mul_div_le _ _)]

theorem demote_pad1_at (base : BitVec 64) (pad : List (BitVec 8)) (pos : Nat)
    (hpos64 : pos < 64) (hpad : pad.length = 63 - pos) (hnw : base.toNat + 64 ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 pos) 1 ∗ ptsToUninit (base + BitVec.ofNat 64 (pos + 1)) (63 - pos)) := by
  refine Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq ?_))
  have hpos : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [List.length_append, hpad, List.length_singleton, show (63 - pos) + 1 = 1 + (63 - pos) by omega,
      ← AtomSep.atomAddr_add_off_add base pos 1, ← AtomSep.ptsToUninit_merge_step (by omega)]

theorem merge_rem_pad80_at (base aPos aPos1 : BitVec 64) (rem : List (BitVec 8)) (pos : Nat)
    (haPos : aPos = base + BitVec.ofNat 64 pos) (haPos1 : aPos1 = base + BitVec.ofNat 64 (pos + 1))
    (hrem : rem.length = pos) (hpos : pos < 64) :
    (ptsTo base .full rem ∗ ptsTo aPos .full [0x80#8] ∗ ptsTo aPos1 .full (List.replicate (63 - pos) 0#8)) =
      ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) := by
  rw [haPos, haPos1, List.append_assoc, ptsTo_append (by simp [hrem]; omega), hrem,
      ptsTo_append (by simp; omega), List.length_singleton, AtomSep.atomAddr_add_off_add base pos 1]

theorem merge_ptsTo_qpair2_at (base a32 : BitVec 64) (ha : a32 = base + 32#64) (u0 u1 u2 u3 : BitVec 128) :
    (ptsTo base .full (leBytes128 u0 ++ leBytes128 u1) ∗ ptsTo a32 .full (leBytes128 u2 ++ leBytes128 u3)) =
      ptsTo base .full ((leBytes128 u0 ++ leBytes128 u1) ++ (leBytes128 u2 ++ leBytes128 u3)) := by
  rw [ha]; exact merge_ptsTo_qpair2 base u0 u1 u2 u3

theorem reasm_prefix96_at (p0 p48 p63 p64 : BitVec 64) (rem pad stBytes bs : List (BitVec 8)) (pos : Nat)
    (hp48 : p48 = p0 + 48#64) (hp63 : p63 = p0 + 63#64) (hp64 : p64 = p0 + 64#64)
    (hpos : pos < 64) (hrem : rem.length = pos) (hpad : pad.length = 63 - pos) (hst : stBytes.length = 32)
    (htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ stBytes) (hbs96 : 96 ≤ bs.length) (hbsLt : bs.length ≤ 2 ^ 64) :
    (ptsTo p0 .full ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo p48 .full ((rem ++ pad).drop 48) ∗ ptsToU8 p63 .full (BitVec.ofNat 8 pos) ∗
      ptsTo p64 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))) =
    (ptsTo p0 .full rem ∗ ptsTo (p0 + BitVec.ofNat 64 pos) .full (pad ++ [BitVec.ofNat 8 pos]) ∗ ptsTo p64 .full stBytes) := by
  unfold ptsToU8
  set b63 := rem ++ pad; have hb63 : b63.length = 63 := by simp [b63, hrem, hpad]; omega
  set h96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ stBytes; have hh96 : h96.length = 96 := by simp [h96, hb63, hst]
  have hwk : ∀ k, k + 16 ≤ 96 → word128OfBytesLE bs k = word128OfBytesLE h96 k := fun k hk => by
    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs k), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE h96 k), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        ← List.take_append_drop 96 bs, List.drop_append_of_le_length (by rw [List.length_take_of_le hbs96]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, List.length_take_of_le hbs96]; omega), htake96]
  rw [hp48, hp63, hp64, ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 48 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [hb63]),
      ← sepConj_assoc, ptsTo_merge_at p0 .full _ _ 63 (by simp [AtomSep.Pure.leBytes128_length, hb63]) (by simp),
      ptsTo_merge_at p0 .full _ _ 64 (by simp [AtomSep.Pure.leBytes128_length, hb63]) (by simp [AtomSep.Pure.leBytes128_length])]
  have heq : ((((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      leBytes128 (word128OfBytesLE bs 32)) ++ b63.drop 48) ++ [BitVec.ofNat 8 pos]) ++
      (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) = h96 := by
    have hc48 : b63.drop 48 ++ [BitVec.ofNat 8 pos] = leBytes128 (word128OfBytesLE h96 48) :=
      (chunk48_b96_eq b63 stBytes (BitVec.ofNat 8 pos) hb63 hst).symm
    rw [List.append_assoc (((leBytes128 _ ++ _) ++ _)), hc48,
        hwk 0 (by omega), hwk 16 (by omega), hwk 32 (by omega), hwk 64 (by omega), hwk 80 (by omega)]
    conv_rhs => rw [bytes96_chunks6 h96 hh96]
    simp only [List.append_assoc]
  rw [heq]; dsimp only [h96, b63]
  rw [List.append_assoc rem pad, List.append_assoc rem, ptsTo_append (by simp [hrem, hpad, hst]; omega), hrem,
      ptsTo_append (by simp [hpad, hst]; omega), show (pad ++ [BitVec.ofNat 8 pos]).length = 64 - pos by simp [hpad]; omega,
      BitVec.add_assoc p0, ← BitVec.ofNat_add, show pos + (64 - pos) = 64 by omega]

private theorem split_out152 (p : BitVec 64) (_h : p.toNat + 152 ≤ 2 ^ 64) :
    ptsToUninit p 152 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 63 ∗ ptsToUninit (p + 71#64) 1 ∗ ptsToUninit (p + 72#64) 16 ∗
        ptsToUninit (p + 88#64) 16 ∗ ptsToUninit (p + 104#64) 16 ∗ ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 16) := by
  rw [@ptsToUninit_add p 8 144 (by decide), @ptsToUninit_add (p + 8#64) 63 81 (by decide), AtomSep.atomAddr_add_off_add p 8 63,
      @ptsToUninit_add (p + 71#64) 1 80 (by decide), AtomSep.atomAddr_add_off_add p 71 1,
      @ptsToUninit_add (p + 72#64) 16 64 (by decide), AtomSep.atomAddr_add_off_add p 72 16,
      @ptsToUninit_add (p + 88#64) 16 48 (by decide), AtomSep.atomAddr_add_off_add p 88 16,
      @ptsToUninit_add (p + 104#64) 16 32 (by decide), AtomSep.atomAddr_add_off_add p 104 16,
      @ptsToUninit_add (p + 120#64) 16 16 (by decide), AtomSep.atomAddr_add_off_add p 120 16]

private theorem fp_sub_eq_sp_add (fp d k : BitVec 64) (h : (-464#64 : BitVec 64) + k = -d := by decide) :
    fp - d = (fp - 464#64) + k := by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, h]

private theorem sp_sub_add_facts {sp0 : BitVec 64} (hsp : sp0.toNat % 16 = 0)
    (h80 : 80 ≤ sp0.toNat) (h464 : 464 ≤ (sp0 - 80#64).toNat) :
    let fp := sp0 - 80#64; let sp := fp - 464#64
    sp.toNat = sp0.toNat - 544 ∧ sp.toNat % 16 = 0 ∧
      ∀ k, k ≤ 544 → (sp + BitVec.ofNat 64 k).toNat = sp0.toNat - 544 + k ∧ (k % 4 = 0 → (sp + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  have hlt := sp0.isLt
  have hfp : (sp0 - 80#64).toNat = sp0.toNat - 80 := by rw [BitVec.toNat_sub_of_le h80]; rfl
  have hsp_eq : ((sp0 - 80#64) - 464#64).toNat = sp0.toNat - 544 := by
    rw [BitVec.toNat_sub_of_le h464, hfp]; change (sp0.toNat - 80) - 464 = sp0.toNat - 544; omega
  refine ⟨hsp_eq, by omega, fun k hk => ?_⟩
  have hadd : (((sp0 - 80#64) - 464#64) + BitVec.ofNat 64 k).toNat = sp0.toNat - 544 + k := by
    rw [BitVec.toNat_add, hsp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

theorem pos_zx64_eq {pos : Nat} (h : pos < 64) : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 256)]
theorem pos_tr8_eq (pos : Nat) : BitVec.truncate 8 (BitVec.ofNat 64 pos) = BitVec.ofNat 8 pos := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

private theorem intro_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ regsOwn r ∗ R) (hk : ∀ r0 : MachineRegs, r0 = r → Reaches onExit pc (regsOwn r ∗ R) post) : Reaches onExit pc P post := Reaches.mono_pre hsplit (hk r rfl)

/-! ## 2. `<Hmac<Sha256> as KeyInit>::new_from_slice` (`0-sorry`) -/

set_option maxHeartbeats 400000 in
private theorem hmac_new_from_188_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp) (dqKey : Dfrac)
    (key : List (BitVec 8)) (compressStackNeed : Nat) (rb r188 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl)
    (v1dc : pl.veneerAt hmacNewFromSliceAtom.id 0x1dc = none)
    (v21c : pl.veneerAt hmacNewFromSliceAtom.id 0x21c = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hsp : rb.sp.toNat % 16 = 0) (houtAl : rb.x0.toNat % 4 = 0) (hout152 : rb.x0.toNat + 152 ≤ 2 ^ 64)
    (h80 : 80 ≤ rb.sp.toNat) (h464 : 464 ≤ (rb.sp - 80#64).toNat)
    (h188_sp : r188.sp = (rb.sp - 80#64) - 464#64) (h188_fp : r188.x29 = rb.sp - 80#64)
    (h188_19 : r188.x19 = rb.x0) (h188_22 : r188.x22 = pl.atomAddr cst32_off100Atom.id)
    (hx25 : r188.x25 = rb.x25) (hx26 : r188.x26 = rb.x26) (hx27 : r188.x27 = rb.x27) (hsimd0 : Simd8Eq r188 rb) :
    Reaches onExit (pl.atomAddr hmacNewFromSliceAtom.id + 0x188#64)
      ((ctx ∗ regsOwn r188 ∗ StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 112#64) .full (hmacKeyPadded F key) ∗ ptsToUninit (((rb.sp - 80#64) - 464#64) + 176#64) 288 ∗ ptsTo rb.x1 dqKey key ∗ shaInv) ∗
       (ptsToUninit ((rb.sp - 80#64) - 464#64) 112 ∗ ptsToUninit rb.x0 152 ∗ ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 80#64) + 16#64) .full (leBytes64 rb.x28) ∗ ptsToUninit ((rb.sp - 80#64) + 24#64) 8 ∗
        ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗ ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (544 + compressStackNeed) ∗
        ptsToU64 rb.x0 .full 0#64 ∗ HmacSha256Own F (rb.x0 + 8#64) key [] ∗ ptsTo rb.x1 dqKey key ∗ shaInv) := by
  have hcode' : ctx ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ⊢
      CodeAtomLoaded hmacNewFromSliceAtom pl := Entails.trans (sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hsp_lt := rb.sp.isLt; obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_sub_add_facts hsp h80 h464
  let fp := rb.sp - 80#64; let sp := fp - 464#64
  have hipad64 := hmacIpadBlock_length F key; have hopad64 := hmacOpadBlock_length F key
  have h176_n : (sp + 176#64).toNat = rb.sp.toNat - 544 + 176 := (hsp_k 176 (by decide)).1
  have h176_n' : (((rb.sp - 80#64) - 464#64) + 176#64).toNat = rb.sp.toNat - 544 + 176 := h176_n
  have h176_a : (sp + 176#64).toNat % 4 = 0 := (hsp_k 176 (by decide)).2 (by decide)
  have h176_a' : (((rb.sp - 80#64) - 464#64) + 176#64).toNat % 4 = 0 := h176_a
  have h288_n : (sp + 288#64).toNat = rb.sp.toNat - 544 + 288 := (hsp_k 288 (by decide)).1
  have h288_n' : (((rb.sp - 80#64) - 464#64) + 288#64).toNat = rb.sp.toNat - 544 + 288 := h288_n
  have h288_a : (sp + 288#64).toNat % 4 = 0 := (hsp_k 288 (by decide)).2 (by decide)
  have h288_a' : (((rb.sp - 80#64) - 464#64) + 288#64).toNat % 4 = 0 := h288_a
  have h400_n : (sp + 400#64).toNat = rb.sp.toNat - 544 + 400 := (hsp_k 400 (by decide)).1
  have h400_n' : (((rb.sp - 80#64) - 464#64) + 400#64).toNat = rb.sp.toNat - 544 + 400 := h400_n
  have h400_a : (sp + 400#64).toNat % 4 = 0 := (hsp_k 400 (by decide)).2 (by decide)
  have h400_a' : (((rb.sp - 80#64) - 464#64) + 400#64).toNat % 4 = 0 := h400_a
  have hsp16_188 : r188.sp.toNat % 16 = 0 := by rw [h188_sp]; exact hsp16
  stack_frame split ((rb.sp - 80#64) - 464#64) [32, 32, 8, 16, 16, 8]; stack_frame split (((rb.sp - 80#64) - 464#64) + 176#64) [112, 176]
  stack_frame split (((rb.sp - 80#64) - 464#64) + 176#64) [32, 8, 72]; stack_frame split (((rb.sp - 80#64) - 464#64) + 288#64) [32, 32, 48, 32, 8, 24]
  sep_rw [split_out152 rb.x0 hout152]; rw [bytes64_chunks4 (hmacKeyPadded F key) (hmacKeyPadded_length F key), bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)]
  sym_block to 0x1dc; sep_rw [merge_ptsTo_qpair2 (sp + 288#64)]
  have hipadEq : (leBytes128 (word128OfBytesLE (hmacKeyPadded F key) 0 ^^^ 0x36363636363636363636363636363636#128) ++
        leBytes128 (word128OfBytesLE (hmacKeyPadded F key) 16 ^^^ 0x36363636363636363636363636363636#128)) ++
      (leBytes128 (word128OfBytesLE (hmacKeyPadded F key) 32 ^^^ 0x36363636363636363636363636363636#128) ++
        leBytes128 (word128OfBytesLE (hmacKeyPadded F key) 48 ^^^ 0x36363636363636363636363636363636#128)) = hmacIpadBlock F key := by
    rw [leBytes128_xor_const128 _ _ 0x36#8, leBytes128_xor_const128 _ _ 0x36#8, leBytes128_xor_const128 _ _ 0x36#8,
        leBytes128_xor_const128 _ _ 0x36#8, ← List.map_append, ← List.map_append, ← List.map_append, ← List.append_assoc,
        ← bytes64_chunks4 (hmacKeyPadded F key) (hmacKeyPadded_length F key), hmacIpadBlock]
  rw [hipadEq, ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV),
      h188_fp, h188_sp, fp_sub_eq_sp_add fp 0x40#64 400#64, fp_sub_eq_sp_add fp 0xb0#64 288#64]
  sym_call (hsha256 (sp + 400#64) (sp + 288#64) .full sha256IV 1 (hmacIpadBlock F key)); have hsimd1 := simd_ch hcs hsimd0
  set ipadSt := F sha256IV (hmacIpadBlock F key)
  rw [chunks64_exact_one _ (hmacIpadBlock_length F key), List.foldl_cons, List.foldl_nil]
  have hsplitIpad : ptsTo (sp + 288#64) .full (hmacIpadBlock F key) =
      (ptsTo (sp + 288#64) .full (leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 0) ++ leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 16)) ∗
        ptsTo (sp + 320#64) .full (leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 32) ++ leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 48))) := by
    conv_lhs => rw [bytes64_chunks4 (hmacIpadBlock F key) (hmacIpadBlock_length F key)]
    rw [List.append_assoc _ (leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 32)),
        ← merge_ptsTo_qpair2 (sp + 288#64), AtomSep.atomAddr_add_off_add sp 288 32]
  sep_rw [hsplitIpad]; dsimp only [fp, sp]; sym_block to 0x21c; sep_rw [merge_ptsTo_qpair2 (sp + 288#64)]
  have hopadEq : (leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 0 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128) ++
        leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 16 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)) ++
      (leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 32 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128) ++
        leBytes128 (word128OfBytesLE (hmacIpadBlock F key) 48 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)) = hmacOpadBlock F key := by
    rw [leBytes128_xor_const128 _ _ 0x6a#8, leBytes128_xor_const128 _ _ 0x6a#8, leBytes128_xor_const128 _ _ 0x6a#8,
        leBytes128_xor_const128 _ _ 0x6a#8, ← List.map_append, ← List.map_append, ← List.map_append, ← List.append_assoc,
        ← bytes64_chunks4 (hmacIpadBlock F key) (hmacIpadBlock_length F key), hmacIpadBlock, xor36_xor6a_map, hmacOpadBlock]
  rw [hopadEq, ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV), fp_sub_eq_sp_add fp 0xb0#64 288#64]
  sym_call (hsha256 (sp + 176#64) (sp + 288#64) .full sha256IV 1 (hmacOpadBlock F key)); have hsimd2 := simd_ch hcs hsimd1
  set opadSt := F sha256IV (hmacOpadBlock F key)
  rw [chunks64_exact_one _ (hmacOpadBlock_length F key), List.foldl_cons, List.foldl_nil,
      bytes32_chunks2 (shaStateBytes opadSt) (shaStateBytes_length opadSt),
      bytes32_chunks2 (shaStateBytes ipadSt) (shaStateBytes_length ipadSt), h188_19]
  dsimp only [fp, sp]; sym_block to 0x23c; set tail40 := leBytes64 1#64 ++ shaStateBytes opadSt
  have htail40 : tail40.length = 40 := by simp [tail40, AtomSep.Pure.leBytes64_length]
  have hmerge40 : (ptsTo (sp + 64#64) .full (leBytes64 1#64) ∗
        ptsTo (sp + 72#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes opadSt) 0)) ∗
        ptsTo (sp + 88#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes opadSt) 16))) = ptsTo (sp + 64#64) .full tail40 := by
    rw [show sp + 88#64 = (sp + 72#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 72#64) .full _ _ 16 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
        ← bytes32_chunks2 (shaStateBytes opadSt) (shaStateBytes_length opadSt),
        show sp + 72#64 = (sp + 64#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 64#64) .full _ _ 8 (by simp [AtomSep.Pure.leBytes64_length]) (by simp)]
  dsimp only [fp, sp] at hmerge40; sep_rw [hmerge40]; rw [bytes40_chunks tail40 htail40]; sym_block to 0x254
  set tail48 := tail40 ++ leBytes64 1#64
  have htail48 : tail48.length = 48 := by simp [tail48, htail40, AtomSep.Pure.leBytes64_length]
  obtain ⟨ht0, ht16, _⟩ := tail40_word128_eq tail40 1#64 htail40
  have hmerge48 : (ptsTo (sp + 64#64) .full tail40 ∗ ptsTo (sp + 104#64) .full (leBytes64 1#64)) = ptsTo (sp + 64#64) .full tail48 := by
    rw [show sp + 104#64 = (sp + 64#64) + 40#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 64#64) .full tail40 _ 40 htail40 (by simp [AtomSep.Pure.leBytes64_length])]
  dsimp only [fp, sp] at hmerge48; rw [← bytes40_chunks tail40 htail40]; sep_rw [hmerge48]
  rw [bytes48_chunks3 tail48 htail48, ht0, ht16]; sym_block to 0x268
  refine reaches_materialize_frame (rb.x0 + 8#64) 63 (by sep_perm) fun bufPad hbufPad => ?_
  have hmergeOut : (ptsTo (rb.x0 + 8#64) .full bufPad ∗ ptsTo (rb.x0 + 71#64) .full [0#8] ∗
        ptsTo (rb.x0 + 72#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes ipadSt) 0)) ∗
        ptsTo (rb.x0 + 88#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes ipadSt) 16)) ∗
        ptsTo (rb.x0 + 104#64) .full (leBytes128 (word128OfBytesLE tail48 0)) ∗
        ptsTo (rb.x0 + 120#64) .full (leBytes128 (word128OfBytesLE tail48 16)) ∗
        ptsTo (rb.x0 + 136#64) .full (leBytes128 (word128OfBytesLE tail48 32))) =
      ptsTo (rb.x0 + 8#64) .full (hmacSha256Bytes F key [] bufPad) := by
    rw [← sepConj_assoc, show rb.x0 + 71#64 = (rb.x0 + 8#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full bufPad [0#8] 63 hbufPad (by simp),
        ← sepConj_assoc, show rb.x0 + 72#64 = (rb.x0 + 8#64) + 64#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full _ _ 64 (by simp [hbufPad]) (by simp [AtomSep.Pure.leBytes128_length]),
        ← sepConj_assoc, show rb.x0 + 88#64 = (rb.x0 + 8#64) + 80#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full _ _ 80 (by simp [hbufPad, AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
        ← sepConj_assoc, show rb.x0 + 104#64 = (rb.x0 + 8#64) + 96#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full _ _ 96 (by simp [hbufPad, AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
        ← sepConj_assoc, show rb.x0 + 120#64 = (rb.x0 + 8#64) + 112#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full _ _ 112 (by simp [hbufPad, AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
        show rb.x0 + 136#64 = (rb.x0 + 8#64) + 128#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (rb.x0 + 8#64) .full _ _ 128 (by simp [hbufPad, AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])]
    congr 1; simp only [List.append_assoc]
    rw [← List.append_assoc (leBytes128 (word128OfBytesLE (shaStateBytes ipadSt) 0)),
        ← bytes32_chunks2 (shaStateBytes ipadSt) (shaStateBytes_length ipadSt),
        ← List.append_assoc (leBytes128 (word128OfBytesLE tail48 0)), ← bytes48_chunks3 tail48 htail48]
    unfold hmacSha256Bytes; simp [chunks64_of_length_lt, tail48, tail40, ipadSt, opadSt, List.append_assoc]
  sep_rw [hmergeOut]
  have hout8_n : (rb.x0 + 8#64).toNat = rb.x0.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  refine reaches_bupd_frame (hmacOwn_intro F (rb.x0 + 8#64) key [] bufPad (by omega) (by omega) hbufPad) (by sep_perm) ?_
  sym_step; stack_frame join ((rb.sp - 80#64) - 464#64); sym_stack_free
  sym_block to 0x280; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_step
  rw [show compressStackNeed + 464 + 80 = 544 + compressStackNeed by omega]
  refine reachesAt_reg ?_ (by unfold ptsToU64; sep_frame)
  exact csp_of_keep rfl rfl rfl rfl rfl rfl rfl hx25 hx26 hx27 rfl rfl hsimd2

private theorem bind_reaches_entails {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64} {P A R B : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ A ∗ R) (h1 : Reaches onExit pc A (fun pc' => ⌜pc' = midPc⌝ ∗ B)) (h2 : Reaches onExit midPc (B ∗ R) post) :
    Reaches onExit pc P post := Reaches.mono_pre hsplit ((AtomSep.ReachesAt.frame R h1).to_reaches h2)

set_option maxHeartbeats 400000 in
private theorem hmac_new_from_140_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (key blk : List (BitVec 8)) (stIn : ShaState)
    (compressStackNeed : Nat) (rb r140 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl) (v140 : pl.veneerAt hmacNewFromSliceAtom.id 0x140 = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hsp : rb.sp.toNat % 16 = 0) (h80 : 80 ≤ rb.sp.toNat) (h464 : 464 ≤ (rb.sp - 80#64).toNat) (hgt64 : 64 < key.length) (hblk64 : blk.length = 64)
    (hkeySt : F stIn blk = sha256FinalizeState F key.length (key.drop (64 * (key.length / 64))) ((chunks64 (key.take (64 * (key.length / 64)))).foldl F sha256IV))
    (hr_sp : r140.sp = (rb.sp - 80#64) - 464#64) (hr_fp : r140.x29 = rb.sp - 80#64) (hr_x0 : r140.x0 = ((rb.sp - 80#64) - 464#64) + 352#64)
    (hr_x1 : r140.x1 = ((rb.sp - 80#64) - 464#64) + 400#64) (hr_x2 : r140.x2 = 1#64) (hr_19 : r140.x19 = rb.x0)
    (hr_22 : r140.x22 = pl.atomAddr cst32_off100Atom.id) (hr_25 : r140.x25 = rb.x25) (hr_26 : r140.x26 = rb.x26) (hr_27 : r140.x27 = rb.x27) (hsimd : Simd8Eq r140 rb) :
    Reaches onExit (pl.atomAddr hmacNewFromSliceAtom.id + 0x140#64)
      (ctx ∗ regsOwn r140 ∗ StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed ∗ ptsTo (((rb.sp - 80#64) - 464#64) + 112#64) .full (List.replicate 32 0#8) ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 144#64) .full (List.replicate 32 0#8) ∗ ptsTo (((rb.sp - 80#64) - 464#64) + 288#64) .full blk ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 352#64) .full (shaStateBytes stIn) ∗ ptsTo (((rb.sp - 80#64) - 464#64) + 400#64) .full blk ∗ shaInv)
      (fun pc' => ⌜pc' = pl.atomAddr hmacNewFromSliceAtom.id + 0x188#64⌝ ∗ ∃ₛ r188 : MachineRegs,
        ⌜r188.sp = (rb.sp - 80#64) - 464#64 ∧ r188.x29 = rb.sp - 80#64 ∧ r188.x19 = rb.x0 ∧ r188.x22 = pl.atomAddr cst32_off100Atom.id ∧
          r188.x25 = rb.x25 ∧ r188.x26 = rb.x26 ∧ r188.x27 = rb.x27 ∧ Simd8Eq r188 rb⌝ ∗ ctx ∗ regsOwn r188 ∗ StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 112#64) .full (hmacKeyPadded F key) ∗ ptsToUninit (((rb.sp - 80#64) - 464#64) + 288#64) 96 ∗ ptsToUninit (((rb.sp - 80#64) - 464#64) + 400#64) 64 ∗ shaInv) := by
  have hsp_lt := rb.sp.isLt; obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_sub_add_facts hsp h80 h464
  let sp := (rb.sp - 80#64) - 464#64; have hsp16_r : r140.sp.toNat % 16 = 0 := by rw [hr_sp]; exact hsp16
  have h112_n : (sp + 112#64).toNat = rb.sp.toNat - 544 + 112 := (hsp_k 112 (by decide)).1; have h288_n : (sp + 288#64).toNat = rb.sp.toNat - 544 + 288 := (hsp_k 288 (by decide)).1
  have h352_n : (sp + 352#64).toNat = rb.sp.toNat - 544 + 352 := (hsp_k 352 (by decide)).1; have h352_n' : (((rb.sp - 80#64) - 464#64) + 352#64).toNat = rb.sp.toNat - 544 + 352 := h352_n
  have h352_a : (sp + 352#64).toNat % 4 = 0 := (hsp_k 352 (by decide)).2 (by decide); have h352_a' : (((rb.sp - 80#64) - 464#64) + 352#64).toNat % 4 = 0 := h352_a
  have h400_n : (sp + 400#64).toNat = rb.sp.toNat - 544 + 400 := (hsp_k 400 (by decide)).1; have h400_a : (sp + 400#64).toNat % 4 = 0 := (hsp_k 400 (by decide)).2 (by decide)
  have h400_n' : (((rb.sp - 80#64) - 464#64) + 400#64).toNat = rb.sp.toNat - 544 + 400 := h400_n; have h400_a' : (((rb.sp - 80#64) - 464#64) + 400#64).toNat % 4 = 0 := h400_a
  set keySt := sha256FinalizeState F key.length (key.drop (64 * (key.length / 64))) ((chunks64 (key.take (64 * (key.length / 64)))).foldl F sha256IV)
  sep_rw [show StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed = StackBelow r140.sp compressStackNeed by rw [hr_sp]]; sym_call (hsha256 (sp + 352#64) (sp + 400#64) .full stIn 1 blk); have hsimd := simd_ch hcs hsimd
  sep_rw [show StackBelow r140.sp compressStackNeed = StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed by rw [hr_sp]]; rw [chunks64_exact_one blk hblk64, List.foldl_cons, List.foldl_nil, hkeySt]; dsimp only [sp]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 400#64) blk hblk64) (by sep_perm) ?_; stack_frame split ((rb.sp - 80#64 - 464#64) + 400#64) [32, 32]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 288#64) blk hblk64) (by sep_perm) ?_
  stack_frame split ((rb.sp - 80#64 - 464#64) + 288#64) [63, 1]; rw [bytes32_chunks2 (shaStateBytes keySt) (shaStateBytes_length keySt)]; sym_block to 0x168
  have hd63 := demote_63_plus_zero1 (sp + 288#64) (sp + 351#64) (by rw [AtomSep.atomAddr_add_off_add])
  dsimp only [sp] at hd63; refine reaches_bupd_frame hd63 (by sep_perm) ?_; stack_frame split ((rb.sp - 80#64 - 464#64) + 288#64) [16, 16, 16, 16]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 112#64) (List.replicate 32 0#8) rfl) (by sep_perm) ?_
  sym_block to 0x188; norm_rev32; rw [sha256HashKey_eq_sha256With F key]
  have hk0 : (ptsTo (sp + 112#64) .full (sha256With F key) ∗ ptsTo (sp + 144#64) .full (List.replicate 32 0#8)) = ptsTo (sp + 112#64) .full (hmacKeyPadded F key) := by
    unfold hmacKeyPadded; simp only [hgt64, ↓reduceIte, sha256With_length]; rw [show sp + 144#64 = (sp + 112#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact ptsTo_merge_at (sp + 112#64) .full _ _ 32 (sha256With_length F key) (by simp)
  dsimp only [sp] at hk0; sep_rw [hk0]; stack_frame join ((rb.sp - 80#64 - 464#64) + 288#64); stack_frame join ((rb.sp - 80#64 - 464#64) + 400#64)
  refine reachesAt_reg ?_ (by sep_frame); exact ⟨hr_sp, hr_fp, hr_19, hr_22, hr_25, hr_26, hr_27, hsimd⟩

set_option maxHeartbeats 400000 in
private theorem hmac_new_key_gt64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp) (dqKey : Dfrac)
    (key : List (BitVec 8)) (compressStackNeed : Nat) (rb r38 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl)
    (v74 : pl.veneerAt hmacNewFromSliceAtom.id 0x74 = none)
    (v88 : pl.veneerAt hmacNewFromSliceAtom.id 0x88 = none)
    (vd8 : pl.veneerAt hmacNewFromSliceAtom.id 0xd8 = none)
    (v100 : pl.veneerAt hmacNewFromSliceAtom.id 0x100 = none)
    (v140 : pl.veneerAt hmacNewFromSliceAtom.id 0x140 = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0) (h80 : 80 ≤ rb.sp.toNat) (h464 : 464 ≤ (rb.sp - 80#64).toNat)
    (hkeyNw : rb.x1.toNat + key.length ≤ 2 ^ 64) (hkeyMax : key.length < 2 ^ 61) (hgt64 : 64 < key.length)
    (hr_sp : r38.sp = (rb.sp - 80#64) - 464#64) (hr_fp : r38.x29 = rb.sp - 80#64)
    (hr_x1 : r38.x1 = rb.x1) (hr_x2 : r38.x2 = BitVec.ofNat 64 key.length) (hr_19 : r38.x19 = rb.x0)
    (hr_22 : r38.x22 = pl.atomAddr cst32_off100Atom.id) (hr_25 : r38.x25 = rb.x25)
    (hr_26 : r38.x26 = rb.x26) (hr_27 : r38.x27 = rb.x27) (hsimd : Simd8Eq r38 rb) :
    Reaches onExit (pl.atomAddr hmacNewFromSliceAtom.id + 0x48#64)
      (ctx ∗ regsOwn r38 ∗ StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 112#64) .full (List.replicate 64 0#8) ∗ ptsToUninit (((rb.sp - 80#64) - 464#64) + 176#64) 288 ∗ ptsTo rb.x1 dqKey key ∗ shaInv)
      (fun pc' => ⌜pc' = pl.atomAddr hmacNewFromSliceAtom.id + 0x188#64⌝ ∗ ∃ₛ r188 : MachineRegs,
        ⌜r188.sp = (rb.sp - 80#64) - 464#64 ∧ r188.x29 = rb.sp - 80#64 ∧ r188.x19 = rb.x0 ∧ r188.x22 = pl.atomAddr cst32_off100Atom.id ∧
          r188.x25 = rb.x25 ∧ r188.x26 = rb.x26 ∧ r188.x27 = rb.x27 ∧ Simd8Eq r188 rb⌝ ∗
        ctx ∗ regsOwn r188 ∗ StackBelow ((rb.sp - 80#64) - 464#64) compressStackNeed ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ∗
        ptsTo (((rb.sp - 80#64) - 464#64) + 112#64) .full (hmacKeyPadded F key) ∗ ptsToUninit (((rb.sp - 80#64) - 464#64) + 176#64) 288 ∗ ptsTo rb.x1 dqKey key ∗ shaInv) := by
  have hcode' : ctx ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ⊢
      CodeAtomLoaded hmacNewFromSliceAtom pl := Entails.trans (sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hsp_lt := rb.sp.isLt
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_sub_add_facts hsp h80 h464
  let fp := rb.sp - 80#64; let sp := fp - 464#64; have hsp16_r : r38.sp.toNat % 16 = 0 := by rw [hr_sp]; exact hsp16
  have h112_n : (sp + 112#64).toNat = rb.sp.toNat - 544 + 112 := (hsp_k 112 (by decide)).1
  have h176_n : (sp + 176#64).toNat = rb.sp.toNat - 544 + 176 := (hsp_k 176 (by decide)).1
  have h176_n' : ((rb.sp - 80#64 - 464#64) + 176#64).toNat = rb.sp.toNat - 544 + 176 := h176_n
  have h240_n : (sp + 240#64).toNat = rb.sp.toNat - 544 + 240 := (hsp_k 240 (by decide)).1
  have h240_n' : ((rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (176 + 64)).toNat = rb.sp.toNat - 544 + 240 := h240_n
  have h240_a : (sp + 240#64).toNat % 4 = 0 := (hsp_k 240 (by decide)).2 (by decide)
  have h240_a' : ((rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (176 + 64)).toNat % 4 = 0 := h240_a
  have h240_a'' : ((rb.sp - 80#64 - 464#64) + 240#64).toNat % 4 = 0 := h240_a
  have h288_n : (sp + 288#64).toNat = rb.sp.toNat - 544 + 288 := (hsp_k 288 (by decide)).1; have h288_a : (sp + 288#64).toNat % 4 = 0 := (hsp_k 288 (by decide)).2 (by decide)
  have h352_n : (sp + 352#64).toNat = rb.sp.toNat - 544 + 352 := (hsp_k 352 (by decide)).1
  have h352_n' : ((rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (288 + 64)).toNat = rb.sp.toNat - 544 + 352 := h352_n
  have h352_a : (sp + 352#64).toNat % 4 = 0 := (hsp_k 352 (by decide)).2 (by decide)
  have h352_a' : ((rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (288 + 64)).toNat % 4 = 0 := h352_a
  have h352_a'' : ((rb.sp - 80#64 - 464#64) + 352#64).toNat % 4 = 0 := h352_a
  have h400_n : (sp + 400#64).toNat = rb.sp.toNat - 544 + 400 := (hsp_k 400 (by decide)).1; have h400_a : (sp + 400#64).toNat % 4 = 0 := (hsp_k 400 (by decide)).2 (by decide)
  have h400_a' : ((rb.sp - 80#64 - 464#64) + 400#64).toNat % 4 = 0 := h400_a
  set nblk := key.length / 64; set pos := key.length % 64; set rem := key.drop (64 * nblk)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide); have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hzxPos : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := pos_zx64_eq hpos64
  stack_frame split (sp + 176#64) [63, 1, 32, 8, 8]; stack_frame split (sp + 288#64) [32, 16, 32, 16, 8, 8]; stack_frame split (sp + 400#64) [32, 32]
  sep_rw [ptsTo_split_64mul rb.x1 dqKey key (by omega)]; rw [bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)]
  sym_block to 0x74
  rw [hr_sp, hr_x1, hr_x2, bv_lsr6_eq_lt61 hkeyMax, bv_and_align64_eq_lt61 hkeyMax, bv_and_mod64_eq_any,
      ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV),
      show (rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (176 + 64) = sp + 240#64 from rfl]
  sym_call (hsha256 (sp + 240#64) rb.x1 dqKey sha256IV nblk (key.take (64 * nblk))); have hsimd := simd_ch hcs hsimd
  set stMid := (chunks64 (key.take (64 * nblk))).foldl F sha256IV
  have hsplit63 : ptsToUninit (sp + 176#64) 63 =
      (ptsToUninit (sp + 176#64) pos ∗ ptsToUninit ((sp + 176#64) + BitVec.ofNat 64 pos) (63 - pos)) := by
    conv_lhs => rw [show (63 : Nat) = pos + (63 - pos) by omega, @ptsToUninit_add (sp + 176#64) pos (63 - pos) (by omega)]
  sep_rw [hsplit63]; sym_block to 0x88
  have htoNatPos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
  have htoNatPos' : (BitVec.ofNat 64 (key.length % 64)).toNat = key.length % 64 := htoNatPos
  sep_rw [show ptsToUninit (sp + 176#64) pos = ptsToUninit (sp + 176#64) (BitVec.ofNat 64 pos).toNat by rw [htoNatPos]]
  sym_call (hmemcpy dqKey rem); have hsimd := simd_ch hcs hsimd
  rw [pos_tr8_eq (key.length % 64)]; dsimp only [fp, sp]; sep_rw [← ptsTo_split_64mul rb.x1 dqKey key (by omega)]
  refine reaches_materialize_frame (((rb.sp - 80#64) - 464#64 + 176#64) + BitVec.ofNat 64 pos) (63 - pos)
    (by sep_perm) fun pad63 hpad63 => ?_
  set b63 := rem ++ pad63; have hb63 : b63.length = 63 := by simp [b63, hremLen, hpad63]; omega
  set b96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes stMid; have hb96 : b96.length = 96 := by simp [b96, hb63]
  have hmerge96 : (ptsTo (sp + 176#64) .full rem ∗ ptsTo ((sp + 176#64) + BitVec.ofNat 64 pos) .full pad63 ∗
        ptsTo (sp + 239#64) .full [BitVec.ofNat 8 pos] ∗ ptsTo (sp + 240#64) .full (shaStateBytes stMid)) = ptsTo (sp + 176#64) .full b96 := by
    rw [← sepConj_assoc, ptsTo_merge_at (sp + 176#64) .full rem pad63 pos hremLen (by omega),
        show sp + 239#64 = (sp + 176#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add],
        ← sepConj_assoc, ptsTo_merge_at (sp + 176#64) .full b63 _ 63 hb63 (by simp),
        show sp + 240#64 = (sp + 176#64) + 64#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (sp + 176#64) .full _ _ 64 (by simp [hb63]) (by simp)]
  dsimp only [fp, sp] at hmerge96; sep_rw [hmerge96]; rw [bytes96_chunks6 b96 hb96]; sym_block to 0xac
  have hsplit336 : ptsTo (sp + 336#64) .full (leBytes128 (word128OfBytesLE b96 48) ++ leBytes128 (word128OfBytesLE b96 64)) =
      (ptsTo (sp + 336#64) .full (b63.drop 48) ∗ ptsToU8 (sp + 351#64) .full (BitVec.ofNat 8 pos) ∗
        ptsTo (sp + 352#64) .full (leBytes128 (word128OfBytesLE b96 64))) := by
    unfold ptsToU8; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
        show (leBytes128 (word128OfBytesLE b96 48)).length = 16 by simp [AtomSep.Pure.leBytes128_length],
        AtomSep.atomAddr_add_off_add sp 336 16, chunk48_b96_eq b63 (shaStateBytes stMid) (BitVec.ofNat 8 pos) hb63 (shaStateBytes_length _),
        ptsTo_append (by simp [hb63]), show (b63.drop 48).length = 15 by simp [hb63], AtomSep.atomAddr_add_off_add sp 336 15, sepConj_assoc]
  dsimp only [fp, sp] at hsplit336; sep_rw [hsplit336]; sym_block to 0xd4
  rw [← bytes96_chunks6 b96 hb96]
  refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 176#64) b96 hb96) (by sep_perm) ?_
  have hm48 : (ptsTo (sp + 288#64) .full (leBytes128 (word128OfBytesLE b96 0) ++ leBytes128 (word128OfBytesLE b96 16)) ∗
        ptsTo (sp + 320#64) .full (leBytes128 (word128OfBytesLE b96 32))) =
      ptsTo (sp + 288#64) .full ((leBytes128 (word128OfBytesLE b96 0) ++ leBytes128 (word128OfBytesLE b96 16)) ++
        leBytes128 (word128OfBytesLE b96 32)) := by
    rw [show sp + 320#64 = (sp + 288#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact ptsTo_merge_at (sp + 288#64) .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])
  have hm32 : (ptsTo (sp + 352#64) .full (leBytes128 (word128OfBytesLE b96 64)) ∗
        ptsTo (sp + 368#64) .full (leBytes128 (word128OfBytesLE b96 80))) =
      ptsTo (sp + 352#64) .full (leBytes128 (word128OfBytesLE b96 64) ++ leBytes128 (word128OfBytesLE b96 80)) := by
    rw [show sp + 368#64 = (sp + 352#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact ptsTo_merge_at (sp + 352#64) .full _ _ 16 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])
  have hr96 := reasm_prefix96_at (sp + 288#64) (sp + 336#64) (sp + 351#64) (sp + 352#64) rem pad63 (shaStateBytes stMid) b96 pos
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    hpos64 hremLen hpad63 (shaStateBytes_length _) (List.take_of_length_le (by omega)) (by omega) (by omega)
  dsimp only [fp, sp] at hm48 hm32 hr96; sep_rw [hm48, hm32, hr96]
  have hd288 := demote_pad1_at (sp + 288#64) pad63 pos hpos64 hpad63 (by omega)
  dsimp only [fp, sp] at hd288; refine reaches_bupd_frame hd288 (by sep_perm) ?_
  rw [hr_fp, eor63_of_lt64 hpos64, hzxPos, fp_sub_eq_sp_add fp 0xb0#64 288#64,
      AtomSep.atomAddr_add_off_add sp 288 pos, AtomSep.atomAddr_add_off_add sp 288 (pos + 1)]
  dsimp only [fp, sp]; sym_step
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  conv => enter [3]; rw [← htoNat63]
  have hnw_memset : (rb.sp - 80#64 - 464#64 + BitVec.ofNat 64 (288 + pos + 1)).toNat +
      (BitVec.ofNat 64 (BitVec.ofNat 64 (63 - pos)).toNat).toNat ≤ 18446744073709551616 := by
    have := (hsp_k (288 + pos + 1) (by omega)).1; rw [htoNat63, BitVec.toNat_ofNat]; omega
  sym_call hmemset; have hsimd := simd_ch hcs hsimd; have hzero8 : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := rfl
  have h80b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 := rfl
  simp only [htoNat63, hzero8, h80b]
  have hmp := merge_rem_pad80_at (sp + 288#64) (sp + BitVec.ofNat 64 (288 + pos)) (sp + BitVec.ofNat 64 (288 + pos + 1)) rem pos
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add, Nat.add_assoc]) hremLen hpos64
  dsimp only [fp, sp] at hmp; sep_rw [hmp]
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 nblk <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * key.length)) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8, show 64 * nblk + pos = key.length by omega]
  have hsplit112 : ptsTo (sp + 112#64) .full (List.replicate 64 0#8) =
      (ptsTo (sp + 112#64) .full (List.replicate 32 0#8) ∗ ptsTo (sp + 144#64) .full (List.replicate 32 0#8)) := by
    rw [show List.replicate 64 (0#8) = List.replicate 32 0#8 ++ List.replicate 32 0#8 from rfl, ptsTo_append (by simp), List.length_replicate, AtomSep.atomAddr_add_off_add]
  dsimp only [fp, sp] at hsplit112; sep_rw [hsplit112]; sym_step; sym_branch hbr56
  · have h56 : pos < 56 := by revert hbr56; interval_cases pos <;> decide
    set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8; have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
    have hsp56 := split_pref56_at (sp + 288#64) (sp + 320#64) (sp + 344#64) rem pref56 pos (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) hremLen h56 rfl
    dsimp only [fp, sp] at hsp56; refine reaches_bupd_frame hsp56 (by sep_perm) ?_; sym_block to 0x138
    have hm32i := merge_blkIn32_at (sp + 320#64) (sp + 344#64) pref56 (by rw [AtomSep.atomAddr_add_off_add])
    dsimp only [fp, sp] at hm32i; sep_rw [hm32i]; sym_block to 0x140
    sep_rw [merge_ptsTo_qpair2 ((rb.sp - 80#64 - 464#64) + 400#64), merge_ptsTo_qpair2_at ((rb.sp - 80#64 - 464#64) + 288#64) ((rb.sp - 80#64 - 464#64) + 320#64) (by rw [AtomSep.atomAddr_add_off_add])]
    set blkIn := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length)); have hblkIn64 : blkIn.length = 64 := by simp [blkIn, hpref56]
    rw [blkIn_qpair_eq pref56 _ key.length hpref56 hbitlen, fp_sub_eq_sp_add fp 0x40#64 400#64, show (rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (288 + 64) = ((rb.sp - 80#64) - 464#64) + 352#64 from rfl]
    dsimp only [fp, sp]; refine intro_cur_regs (by sep_cancel; exact Entails.rfl) fun r140 hr140 => ?_
    have h140 := hmac_new_from_140_ok F shaInv key blkIn stMid compressStackNeed rb r140 hcode v140 hsha256 hsp h80 h464 hgt64 hblkIn64
      (by change F stMid blkIn = sha256FinalizeState F key.length rem stMid; unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blkIn, pref56])
      (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl)
      (by subst hr140; exact hr_19) (by subst hr140; exact hr_22) (by subst hr140; exact hr_25) (by subst hr140; exact hr_26) (by subst hr140; exact hr_27) (by subst hr140; exact hsimd)
    subst hr140; refine bind_reaches_entails (by sep_cancel; exact Entails.rfl) h140 ?_
    refine Reaches.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) (Reaches.exists_left fun r188 => reaches_pure_left2 fun h188 => ?_)
    stack_frame join ((rb.sp - 80#64 - 464#64) + 176#64); exact reachesAt_reg h188 (by sep_frame)
  · have h56 : ¬(pos < 56) := by revert hbr56; interval_cases pos <;> decide
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8; have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
    rw [bytes64_chunks4 blk1 hblk1_64]; sym_block to 0x100; sep_rw [merge_ptsTo_qpair2 ((rb.sp - 80#64 - 464#64) + 400#64)]
    rw [show (leBytes128 (word128OfBytesLE blk1 0) ++ leBytes128 (word128OfBytesLE blk1 16)) ++ (leBytes128 (word128OfBytesLE blk1 32) ++ leBytes128 (word128OfBytesLE blk1 48)) =
          blk1 by rw [← List.append_assoc, ← bytes64_chunks4 blk1 hblk1_64],
        ← bytes64_chunks4 blk1 hblk1_64, fp_sub_eq_sp_add fp 0x40#64 400#64, show (rb.sp - 80#64 - 464#64) + 400#64 = sp + 400#64 from rfl, show (rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (288 + 64) = sp + 352#64 from rfl]
    sym_call (hsha256 (sp + 352#64) (sp + 400#64) .full stMid 1 blk1); have hsimd := simd_ch hcs hsimd
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]; dsimp only [fp, sp]
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 400#64) blk1 hblk1_64) (by sep_perm) ?_; stack_frame split ((rb.sp - 80#64 - 464#64) + 400#64) [32, 32]
    refine reaches_bupd_frame (ptsTo_demote_eq ((rb.sp - 80#64 - 464#64) + 288#64) blk1 hblk1_64) (by sep_perm) ?_
    stack_frame split ((rb.sp - 80#64 - 464#64) + 288#64) [32, 16, 8, 8]; sym_block to 0x138
    have hm32b := merge_blk2_32_at (sp + 320#64) (sp + 336#64) (sp + 344#64) (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    dsimp only [fp, sp] at hm32b; sep_rw [hm32b]; sym_block to 0x140
    sep_rw [merge_ptsTo_qpair2 ((rb.sp - 80#64 - 464#64) + 400#64), merge_ptsTo_qpair2_at ((rb.sp - 80#64 - 464#64) + 288#64) ((rb.sp - 80#64 - 464#64) + 320#64) (by rw [AtomSep.atomAddr_add_off_add])]
    set blk2 := List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length)); have hblk2_64 : blk2.length = 64 := by simp [blk2]
    rw [blk2_qpair_eq _ key.length hbitlen, fp_sub_eq_sp_add fp 0x40#64 400#64, show (rb.sp - 80#64 - 464#64) + BitVec.ofNat 64 (288 + 64) = ((rb.sp - 80#64) - 464#64) + 352#64 from rfl]
    dsimp only [fp, sp]; refine intro_cur_regs (by sep_cancel; exact Entails.rfl) fun r140 hr140 => ?_
    have h140 := hmac_new_from_140_ok F shaInv key blk2 (F stMid blk1) compressStackNeed rb r140 hcode v140 hsha256 hsp h80 h464 hgt64 hblk2_64
      (by change F (F stMid blk1) blk2 = sha256FinalizeState F key.length rem stMid; unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1, blk2])
      (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl) (by subst hr140; rfl)
      (by subst hr140; exact hr_19) (by subst hr140; exact hr_22) (by subst hr140; exact hr_25) (by subst hr140; exact hr_26) (by subst hr140; exact hr_27) (by subst hr140; exact hsimd)
    subst hr140; refine bind_reaches_entails (by sep_cancel; exact Entails.rfl) h140 ?_
    refine Reaches.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) (Reaches.exists_left fun r188 => reaches_pure_left2 fun h188 => ?_)
    stack_frame join ((rb.sp - 80#64 - 464#64) + 176#64); exact reachesAt_reg h188 (by sep_frame)

set_option maxHeartbeats 400000 in
theorem hmac_new_from_slice_atom_ok_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl)
    (hro_iv : ctx ⊢ RODataAtomLoaded cst32_off100Atom pl)
    (v40 : pl.veneerAt hmacNewFromSliceAtom.id 0x40 = none)
    (v74 : pl.veneerAt hmacNewFromSliceAtom.id 0x74 = none)
    (v88 : pl.veneerAt hmacNewFromSliceAtom.id 0x88 = none)
    (vd8 : pl.veneerAt hmacNewFromSliceAtom.id 0xd8 = none)
    (v100 : pl.veneerAt hmacNewFromSliceAtom.id 0x100 = none)
    (v140 : pl.veneerAt hmacNewFromSliceAtom.id 0x140 = none)
    (v1dc : pl.veneerAt hmacNewFromSliceAtom.id 0x1dc = none)
    (v21c : pl.veneerAt hmacNewFromSliceAtom.id 0x21c = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx (hmacNewFromSliceSpecGen F shaInv outPtr keyPtr dqKey key compressStackNeed) := by
  have hcode' : ctx ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ⊢
      CodeAtomLoaded hmacNewFromSliceAtom pl := Entails.trans (sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hro_pts : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro_iv (roData_sha256IV_ptsTo pl)))
  apply AbiCallOk.of_exact_stack; intro rb hsp; have hsp_lt := rb.sp.isLt; have hsimd := simd8_init rb
  refine Reaches.conseq (sepConj_mono hro_pts Entails.rfl) (fun _ => Entails.rfl) ?_
  rw [sepConj_assoc]; dsimp only [hmacNewFromSliceSpecGen]
  refine reaches_spec_pure4 fun ⟨hx0, hx1, hx2, houtAl, hout152, hkeyNw, hkeyMax⟩ => ?_
  subst hx0 hx1; sym_stack_alloc 80; have h80 : 80 ≤ rb.sp.toNat := by omega
  stack_frame split (rb.sp - 80#64) [16, 8, 8, 16, 16, 16]; sym_block to 0x18
  sym_stack_alloc 464; have h464 : 464 ≤ (rb.sp - 80#64).toNat := by omega
  rw [show 544 + compressStackNeed - 80 - 464 = compressStackNeed by omega]
  obtain ⟨hsp_nat, hsp16, hsp_k⟩ := sp_sub_add_facts hsp h80 h464
  let fp := rb.sp - 80#64; let sp := fp - 464#64
  have h112_n : (sp + 112#64).toNat = rb.sp.toNat - 544 + 112 := (hsp_k 112 (by decide)).1
  stack_frame split ((rb.sp - 80#64) - 464#64) [112, 32, 32, 288]; sym_block to 0x38; sep_rw [merge_ptsTo_qpair2 (sp + 112#64)]
  rw [show (leBytes128 0#128 ++ leBytes128 0#128) ++ (leBytes128 0#128 ++ leBytes128 0#128) = List.replicate 64 0#8 by decide]
  let rKeep : SepProp := ptsToUninit sp 112 ∗ ptsToUninit rb.x0 152 ∗
    ptsTo fp .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (fp + 16#64) .full (leBytes64 rb.x28) ∗
    ptsToUninit (fp + 24#64) 8 ∗ ptsTo (fp + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (fp + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (fp + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let b188 : SepProp := ∃ₛ r188 : MachineRegs,
      ⌜r188.sp = sp ∧ r188.x29 = fp ∧ r188.x19 = rb.x0 ∧ r188.x22 = pl.atomAddr cst32_off100Atom.id ∧
        r188.x25 = rb.x25 ∧ r188.x26 = rb.x26 ∧ r188.x27 = rb.x27 ∧ Simd8Eq r188 rb⌝ ∗ ctx ∗ regsOwn r188 ∗ StackBelow sp compressStackNeed ∗
      ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (shaStateBytes sha256IV) ∗
      ptsTo (sp + 112#64) .full (hmacKeyPadded F key) ∗ ptsToUninit (sp + 176#64) 288 ∗ ptsTo rb.x1 dqKey key ∗ shaInv
  refine bind_reaches_frame' (pl.atomAddr hmacNewFromSliceAtom.id + 0x188#64) rKeep b188
    (by dsimp only [rKeep, fp, sp]; sep_perm) ?_ ?_
  · sym_branch hbr
    · have hgt64 : 64 < key.length := by
        rw [decide_eq_true_iff, BitVec.le_def] at hbr
        simp only [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : key.length < 2 ^ 64)] at hbr; change 65 ≤ key.length at hbr; omega
      (try dsimp only [b188, fp, sp]); refine intro_cur_regs (by sep_cancel; exact Entails.rfl) fun r38 hr38 => ?_
      have hk := hmac_new_key_gt64_ok F shaInv dqKey key compressStackNeed rb r38 hcode v74 v88 vd8 v100 v140 hsha256 hmemcpy hmemset hsp h80 h464
        hkeyNw hkeyMax hgt64 (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; exact hx2)
        (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; rfl) (by subst hr38; exact hsimd)
      subst hr38; exact Reaches.conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.rfl) hk
    · have hle64 : key.length ≤ 64 := by
        rw [decide_eq_false_iff_not, BitVec.not_le, BitVec.lt_def] at hbr
        simp only [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : key.length < 2 ^ 64)] at hbr; change key.length < 65 at hbr; omega
      have hdemKeySlot : ptsTo (sp + 112#64) .full (List.replicate 64 0#8) ⊢
          |==> (ptsToUninit (sp + 112#64) key.length ∗ ptsTo ((sp + 112#64) + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) := by
        rw [show List.replicate 64 0#8 = List.replicate key.length 0#8 ++ List.replicate (64 - key.length) 0#8 by
              rw [← List.replicate_add, Nat.add_sub_cancel' hle64], ptsTo_append (by simp; omega), List.length_replicate]
        exact Entails.trans (sepConj_mono (ptsTo_demote_eq _ _ List.length_replicate) Entails.rfl) (AtomSep.bupd_frame_r _ _)
      refine reaches_bupd_frame hdemKeySlot (by sep_perm) ?_; sym_step
      have htoNatKey : (BitVec.ofNat 64 key.length).toNat = key.length := by simp [BitVec.toNat_ofNat]; omega
      have h112_n' : ((rb.sp - 80#64 - 464#64) + 112#64).toNat = rb.sp.toNat - 544 + 112 := h112_n
      rw [hx2]; sep_rw [show ptsToUninit (sp + 112#64) key.length = ptsToUninit (sp + 112#64) (BitVec.ofNat 64 key.length).toNat by rw [htoNatKey]]
      sym_call (hmemcpy dqKey key); have hsimd := simd_ch hcs hsimd; sym_step
      have hk0 : (ptsTo (sp + 112#64) .full key ∗ ptsTo ((sp + 112#64) + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) =
          ptsTo (sp + 112#64) .full (hmacKeyPadded F key) := by
        unfold hmacKeyPadded; simp only [show ¬(64 < key.length) by omega, ↓reduceIte]
        exact ptsTo_merge_at (sp + 112#64) .full key _ key.length rfl (by simp; omega)
      sep_rw [hk0]; dsimp only [b188, fp, sp]; refine reachesAt_reg ?_ (by sep_frame); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
  · dsimp only [b188, rKeep, fp, sp]
    refine Reaches.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
    refine Reaches.exists_left fun r188 => ?_
    refine reaches_pure_left2 fun ⟨h188_sp, h188_fp, h188_19, h188_22, hx25, hx26, hx27, hsimd0⟩ => ?_
    exact hmac_new_from_188_ok F shaInv dqKey key compressStackNeed rb r188 hcode v1dc v21c hsha256 hsp houtAl hout152
      h80 h464 h188_sp h188_fp h188_19 h188_22 hx25 hx26 hx27 hsimd0

theorem hmac_new_from_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacNewFromSliceAtom.id) ctx (hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key) := by
  have hgen := hmac_new_from_slice_atom_ok_gen F shaInv outPtr keyPtr dqKey key 4096
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    (hven _ 0x40) (hven _ 0x74) (hven _ 0x88) (hven _ 0xd8) (hven _ 0x100) (hven _ 0x140) (hven _ 0x1dc) (hven _ 0x21c)
    hsha256 hmemcpy hmemset
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre ?_ (hgen rb 4640 hsp (Nat.le_refl _))
  dsimp only [hmacNewFromSliceSpec, hmacNewFromSliceSpecGen]
  sep_frame
  rcases hpure with ⟨hx0, hx1, hx2, houtAl, hout152, hkeyNw, hkeyMax⟩
  exact ⟨hx0, hx1, hx2, houtAl, by omega, hkeyNw, by omega⟩

end LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit
