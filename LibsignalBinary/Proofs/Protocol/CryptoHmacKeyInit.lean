/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5HmacNewFromSliceDecomp

/-!
# `<Hmac<Sha256> as KeyInit>::new_from_slice` Proof (`Protocol.CryptoHmacKeyInit`)

Shared chunk/reassembly helpers and `0-sorry` ProofLib V5 machine proof of `KeyInit::new_from_slice`
over an abstract compression function `F : ShaCompress` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiCallOk Reaches
  CodeAtomLoaded RODataAtomLoaded bupd_mono
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (cst32_off100Atom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacNewFromSliceAtom hmacKeyPadded
  hmacIpadBlock hmacOpadBlock shaStateBytes_length sha256With_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length hmacSha256Bytes HmacSha256Own hmacNewFromSliceSpec
  hmacNewFromSliceSpecGen toBEBytes_8_length chunks64_of_length_lt chunks64_exact_one
  sha256FinalizeState sha256Streaming_eq_sha256With leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq
  eor63_of_lt64 bv_lsr6_eq_lt61 bv_and_mod64_eq_any bv_and_align64_eq_lt61 drop_step16
  bytes32_chunks2 bytes64_chunks4 simdRev32_128 shaStateBytes_rev32_pair_eq roData_sha256IV_ptsTo
  hmacOwn_intro ptsTo_demote_eq ptsTo_merge_at merge_ptsTo_qpair2 blkIn_qpair_eq)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5HmacNewFromSliceDecomp (hmacNewFromSlice_cc
  hmacNewFromSlice_ccTable hmacNewFromSlice_hints hmacNewFromSlice_l2 hmacNewFromSlice_lowerSoundWith)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit

attribute [local simp] shaStateBytes_length sha256With_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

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
private theorem xor_chunks4_eq (bs : List (BitVec 8)) (h : bs.length = 64) (c : BitVec 128) (b : BitVec 8)
    (hlo : ∀ j < 8, (c.extractLsb' 0 64).extractLsb' (8 * j) 8 = b := by decide)
    (hhi : ∀ j < 8, (c.extractLsb' 64 64).extractLsb' (8 * j) 8 = b := by decide) :
    (leBytes128 (word128OfBytesLE bs 0 ^^^ c) ++ leBytes128 (word128OfBytesLE bs 16 ^^^ c)) ++
      (leBytes128 (word128OfBytesLE bs 32 ^^^ c) ++ leBytes128 (word128OfBytesLE bs 48 ^^^ c)) = bs.map (· ^^^ b) := by
  rw [leBytes128_xor_const128 _ _ b hlo hhi, leBytes128_xor_const128 _ _ b hlo hhi,
      leBytes128_xor_const128 _ _ b hlo hhi, leBytes128_xor_const128 _ _ b hlo hhi,
      ← List.map_append, ← List.map_append, ← List.map_append, ← List.append_assoc, ← bytes64_chunks4 bs h]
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

theorem pos_zx64_eq {pos : Nat} (h : pos < 64) : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 256)]
theorem pos_tr8_eq (pos : Nat) : BitVec.truncate 8 (BitVec.ofNat 64 pos) = BitVec.ofNat 8 pos := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

/-! ## 2. ProofLib V5 Helpers, External Contracts, & Linking -/

private theorem bvBswap_w64_eq_rev64 (v : BitVec 64) : bvBswap .w64 v = rev64 v := by bv_solve

private theorem arm64RawSimdEval_rev32_16b (vn : BitVec 128) :
    arm64RawSimdEval 1408 [.v128 vn] = some [.v128 (simdRev32_128 vn)] := by
  have hval : evalSimdTwoRegMiscVal true true 0#2 0#5 0#128 vn = some (simdRev32_128 vn) := by
    unfold evalSimdTwoRegMiscVal
    simp only [Bool.not_true, Bool.false_and, Bool.true_and, beq_self_eq_true, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.shiftLeft_zero, Nat.reduceDiv, Nat.reduceLT, decide_true, Bool.false_eq_true, ↓reduceIte]
    apply congrArg some
    rw [show (1#64 <<< 8 - 1#64 : BitVec 64) = 255#64 by decide, show (4 : Nat) - 1 = 3 by decide]; norm_rev32
  have hraw : arm64RawSimdEval 1408 [.v128 vn] =
      (evalSimdTwoRegMiscVal true true 0#2 0#5 0#128 vn).map (fun v => [Val.v128 v]) := rfl
  rw [hraw, hval]; rfl

private theorem ab0_facts {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks ab)
    (hBound : (ab 0).toNat + 464 ≤ 2 ^ 64) :
    (ab 0).toNat % 16 = 0 ∧
      ∀ k, k < 464 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨sp0, hsp16, rfl⟩ := hab
  have h16 : (frameChunksAb sp0 hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks 0).toNat % 16 = 0 := by
    change (sp0 + ProofLib.V4.L1.intToBv64 (-544)).toNat % 16 = 0
    rw [BitVec.toNat_add, show (ProofLib.V4.L1.intToBv64 (-544)).toNat = 2 ^ 64 - 544 by decide +kernel]; omega
  refine ⟨h16, fun k hk => ?_⟩
  have hadd : (frameChunksAb sp0 hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks 0 + BitVec.ofNat 64 k).toNat =
      (frameChunksAb sp0 hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

private theorem hmac_veneers_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (v40 : pl.veneerAt hmacNewFromSliceAtom.id 0x40 = none) (v74 : pl.veneerAt hmacNewFromSliceAtom.id 0x74 = none)
    (v88 : pl.veneerAt hmacNewFromSliceAtom.id 0x88 = none) (vd8 : pl.veneerAt hmacNewFromSliceAtom.id 0xd8 = none)
    (v100 : pl.veneerAt hmacNewFromSliceAtom.id 0x100 = none) (v140 : pl.veneerAt hmacNewFromSliceAtom.id 0x140 = none)
    (v1dc : pl.veneerAt hmacNewFromSliceAtom.id 0x1dc = none) (v21c : pl.veneerAt hmacNewFromSliceAtom.id 0x21c = none) :
    ctx ⊢ AtomVeneersLoaded hmacNewFromSliceAtom pl := by
  have hcov : ∀ r ∈ hmacNewFromSliceAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ [0x40, 0x74, 0x88, 0xd8, 0x100, 0x140, 0x1dc, 0x21c] := by decide +kernel
  refine Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
  have hm := hcov r hr hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h <;> rw [h] <;> assumption

private structure Sha256CallArg where
  stPtr : BitVec 64
  blkPtr : BitVec 64
  dqBlk : Dfrac
  st : ShaState
  n : Nat
  bs : List (BitVec 8)

private def hmacSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst32_off100Atom.id | 1 => pl.symAddr "memcpy"
  | 2 => pl.symAddr sha256CompressSym | 3 => pl.symAddr "memset"
  | 4 => pl.atomAddr hmacNewFromSliceAtom.id | _ => 0#64

private def hmacStackOf (compressStackNeed : Nat) : SymId → Nat
  | 2 => compressStackNeed | 4 => 544 + compressStackNeed | _ => 0

private def memcpyV5Pre (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜p.2.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src p.1 p.2
  | _ => ⌜False⌝
private def memcpyV5Post (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [rv] => ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜rv = dst⌝ | _, _ => ⌜False⌝

private def sha256V5Pre (shaInv : SepProp) (a : Sha256CallArg) : List (BitVec 64) → SepProp
  | [x0, x1, x2] => ⌜x0 = a.stPtr ∧ x1 = a.blkPtr ∧ x2 = BitVec.ofNat 64 a.n ∧ 1 ≤ a.n ∧ a.n < 2 ^ 58 ∧
      a.bs.length = 64 * a.n ∧ a.stPtr.toNat % 4 = 0 ∧ a.stPtr.toNat + 32 ≤ 2 ^ 64 ∧ a.blkPtr.toNat + a.bs.length ≤ 2 ^ 64⌝ ∗
      shaInv ∗ ptsTo a.stPtr .full (shaStateBytes a.st) ∗ ptsTo a.blkPtr a.dqBlk a.bs
  | _ => ⌜False⌝
private def sha256V5Post (F : ShaCompress) (shaInv : SepProp) (a : Sha256CallArg) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, _], [_] => shaInv ∗ ptsTo a.stPtr .full (shaStateBytes ((chunks64 a.bs).foldl F a.st)) ∗ ptsTo a.blkPtr a.dqBlk a.bs
  | _, _ => ⌜False⌝

private def memsetV5Pre : List (BitVec 64) → SepProp
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat | _ => ⌜False⌝
private def memsetV5Post : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, c, n], [rv] => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝ | _, _ => ⌜False⌝

private def hmacExt (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (hmacSymAddr pl) hmacNewFromSlice_ccTable
  let e1 := e0.withCallFam 1 1 (fun p : Dfrac × List (BitVec 8) => mkV4GprSpec 1 3 1 (memcpyV5Pre p) (memcpyV5Post p))
  let e2 := e1.withCallFam 2 1 (fun a : Sha256CallArg => mkV4GprSpec 1 3 1 (sha256V5Pre shaInv a) (sha256V5Post F shaInv a))
  e2.withCall 3 1 (mkV4GprSpec 1 3 1 memsetV5Pre memsetV5Post)

private def hmacProg : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := hmacNewFromSlice_l2, cc := 0,
      abPred := FrameChunksAbLayout hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks }

private theorem hmacExt_memcpy (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (hmacExt pl F shaInv).calls 1 1 (mkV4GprSpec 1 3 1 (memcpyV5Pre (dq, srcBs)) (memcpyV5Post (dq, srcBs))) := by
  dsimp only [hmacExt]
  exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 1 _ (dq, srcBs)))

private theorem hmacExt_sha256 (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) (a : Sha256CallArg) :
    (hmacExt pl F shaInv).calls 2 1 (mkV4GprSpec 1 3 1 (sha256V5Pre shaInv a) (sha256V5Post F shaInv a)) := by
  dsimp only [hmacExt]
  exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 2 1 _ a)

private theorem hmacExt_memset (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) :
    (hmacExt pl F shaInv).calls 3 1 (mkV4GprSpec 1 3 1 memsetV5Pre memsetV5Post) := by
  dsimp only [hmacExt]; exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 3 1 _

private theorem hmacProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp) (compressStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded hmacNewFromSliceAtom pl) (hven : ctx ⊢ AtomVeneersLoaded hmacNewFromSliceAtom pl)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F compressStackNeed shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx hmacProg (hmacExt pl F shaInv) (hmacStackOf compressStackNeed) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (hmacExt pl F shaInv) (hmacStackOf compressStackNeed) .sysv := by
    dsimp only [hmacExt]
    have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
      (hmacSymAddr pl) hmacNewFromSlice_ccTable (hmacStackOf compressStackNeed)
    have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 1)
      (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2) (preFn := memcpyV5Pre) (postFn := memcpyV5Post)
      h0 rfl (fun _ => Nat.le_refl 0) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) (fun p => hmemcpy p.1 p.2)
    have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 1) (nArgs := 3) (nRets := 1)
      (abiSpec := fun a : Sha256CallArg => sha256CompressBlocksCallSpec F compressStackNeed shaInv a.stPtr a.blkPtr a.dqBlk a.st a.n a.bs)
      (preFn := sha256V5Pre shaInv) (postFn := sha256V5Post F shaInv) h1 rfl (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) (fun a => hsha256 a.stPtr a.blkPtr a.dqBlk a.st a.n a.bs)
    exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 3) (ccId := 1) (nArgs := 3) (nRets := 1)
      (abiSpec := memsetUninitSpec) (preFn := memsetV5Pre) (postFn := memsetV5Post) h2 rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemset
  refine (arm64ProgLinked_empty hExt).add (cc := hmacNewFromSlice_cc) (by dsimp only [hmacExt]; rfl)
    fun envCtx hSym _ _ hEnvCalls => ?_
  refine hmacNewFromSlice_lowerSoundWith onExit pl ctx envCtx compressStackNeed
    (fun d => hmacStackOf compressStackNeed d.sym) hcode hven ?_ ?_ ?_
  · intro d hd; simp only [hmacNewFromSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
  · intro desc calleeCc sig spec hd hCc hSig hCall
    simp only [hmacNewFromSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      (refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_sym_zero]; exact hEnvCalls _ 1 calleeCc sig spec hCc hSig hCall)
  · intro desc hd; simp only [hmacNewFromSlice_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl; rw [hSym]; simp only [LinkPlacement.resolveTarget_atom_zero]; rfl

/-! ## 3. `<Hmac<Sha256> as KeyInit>::new_from_slice` V5 Block Proofs -/

private def hmacOutUninit (outPtr : BitVec 64) (bufPad : List (BitVec 8)) : SepProp :=
  ptsToUninit outPtr 8 ∗ ptsTo (outPtr + 8#64) .full bufPad ∗ ptsToUninit (outPtr + 71#64) 1 ∗
  ptsToUninit (outPtr + 72#64) 16 ∗ ptsToUninit (outPtr + 88#64) 16 ∗ ptsToUninit (outPtr + 104#64) 16 ∗
  ptsToUninit (outPtr + 120#64) 16 ∗ ptsToUninit (outPtr + 136#64) 16

private def hmacPost (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64)
    (dqKey : Dfrac) (key : List (BitVec 8)) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic hmacNewFromSlice_l2.allocas ab ∗
    matchGprList 1 rets (fun _ =>
      ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv))

private abbrev hmacBlockCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (key : List (BitVec 8)) (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := hmacProg; ext := hmacExt pl F shaInv; cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o; fn := hmacNewFromSlice_l2; ab := ab
  post := hmacPost F shaInv outPtr keyPtr dqKey key ab

private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (u : BitVec 128) : ptsTo p .full (Val.encodeLE .w128 (.v128 u)) = ptsToU128 p .full u := rfl
private theorem ptsTo_encodeLE_w64 (p : BitVec 64) (v : BitVec 64) : ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl
private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (b : BitVec 8) : ptsTo p .full (Val.encodeLE .w8 (.int .w8 b)) = ptsToU8 p .full b := rfl
private theorem ptsTo_leBytes64_eq_u64 (p : BitVec 64) (v : BitVec 64) : ptsTo p .full (leBytes64 v) = ptsToU64 p .full v := rfl

private theorem ptsTo_split_u128 (p : BitVec 64) (dq : Dfrac) (u : BitVec 128) (bs : List (BitVec 8))
    (h : bs.length + 16 ≤ 2 ^ 64) :
    ptsTo p dq (leBytes128 u ++ bs) = (ptsToU128 p dq u ∗ ptsTo (p + 16#64) dq bs) := by
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]; omega), AtomSep.Pure.leBytes128_length]; rfl

private theorem ptsTo_split2_16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  conv_lhs => rw [bytes32_chunks2 bs h]
  rw [ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length])]; rfl

private theorem ptsTo_split4_16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 64) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
      ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗ ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48)) := by
  conv_lhs => rw [bytes64_chunks4 bs h]
  simp only [List.append_assoc]
  rw [ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]),
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 16 16,
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 32 16]; rfl

private theorem ptsTo_split56 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 56) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗ ptsToU64 (p + 48#64) .full (word64OfBytesLE bs 48)) := by
  conv_lhs => rw [LibsignalBinary.Proofs.Protocol.CryptoHmacInit.bytes56_chunks bs h]
  simp only [List.append_assoc]
  rw [ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]),
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]),
      AtomSep.atomAddr_add_off_add p 16 16,
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.atomAddr_add_off_add p 32 16]; rfl

private theorem ptsTo_split6_16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 96) :
    ptsTo p dq bs = (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
      ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗ ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
      ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗ ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80)) := by
  conv_lhs => rw [bytes96_chunks6 bs h]
  simp only [List.append_assoc]
  rw [ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]),
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 16 16,
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 32 16,
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 48 16,
      ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.atomAddr_add_off_add p 64 16]; rfl

private theorem ptsTo_merge2_u128 (p : BitVec 64) (u0 u1 : BitVec 128) :
    (ptsToU128 p .full u0 ∗ ptsToU128 (p + 16#64) .full u1) = ptsTo p .full (leBytes128 u0 ++ leBytes128 u1) :=
  ptsTo_merge_at p .full _ _ 16 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])

private theorem ptsTo_merge3_u128 (p : BitVec 64) (u0 u1 u2 : BitVec 128) :
    (ptsToU128 p .full u0 ∗ ptsToU128 (p + 16#64) .full u1 ∗ ptsToU128 (p + 32#64) .full u2) =
    ptsTo p .full ((leBytes128 u0 ++ leBytes128 u1) ++ leBytes128 u2) := by
  rw [← sepConj_assoc, ptsTo_merge2_u128]
  exact ptsTo_merge_at p .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])

private theorem ptsTo_merge4_u128 (p : BitVec 64) (u0 u1 u2 u3 : BitVec 128) :
    (ptsToU128 p .full u0 ∗ ptsToU128 (p + 16#64) .full u1 ∗ ptsToU128 (p + 32#64) .full u2 ∗ ptsToU128 (p + 48#64) .full u3) =
    ptsTo p .full ((leBytes128 u0 ++ leBytes128 u1) ++ (leBytes128 u2 ++ leBytes128 u3)) := by
  rw [← sepConj_assoc, ptsTo_merge2_u128, show p + 48#64 = (p + 32#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
      ptsTo_merge2_u128, merge_ptsTo_qpair2]

private theorem ptsTo_merge4_u128_z (p : BitVec 64) :
    (ptsToU128 p .full 0#128 ∗ ptsToU128 (p + 16#64) .full 0#128 ∗ ptsToU128 (p + 32#64) .full 0#128 ∗ ptsToU128 (p + 48#64) .full 0#128) =
    ptsTo p .full (List.replicate 64 0#8) :=
  ptsTo_merge4_u128 p 0#128 0#128 0#128 0#128

private theorem ptsToUninit_join (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p (m + n) :=
  (@ptsToUninit_add p m n h).symm

private theorem ptsToUninit_merge4_16 (p : BitVec 64) :
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16) =
    ptsToUninit p 64 := by
  rw [← sepConj_assoc, ptsToUninit_join p 16 16 (by decide), ← sepConj_assoc, ptsToUninit_join p 32 16 (by decide),
      ptsToUninit_join p 48 16 (by decide)]

private theorem bupd_elim_frame {P A B R Q : SepProp}
    (hElim : arm64V4Arch.logic.Entails (arm64V4Arch.logic.bupd Q) Q)
    (h1 : A ⊢ |==> B) (hsplit : P ⊢ A ∗ R) (h2 : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hsplit (Entails.trans (sepConj_mono h1 Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (bupd_mono h2) hElim)))

private theorem bupd_frame_bupd {P A B R Q : SepProp}
    (h1 : A ⊢ |==> B) (hsplit : P ⊢ A ∗ R) (h2 : (B ∗ R) ⊢ |==> Q) : P ⊢ |==> Q :=
  Entails.trans hsplit (Entails.trans (sepConj_mono h1 Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (bupd_mono h2) (Entails.of_eq (AtomSep.bupd_trans _)))))

private theorem hmac_wp_block5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (key bufPad : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks ab)
    (hAbBound : (ab 0).toNat + 464 ≤ 2 ^ 64)
    (houtAl : outPtr.toNat % 4 = 0) (hout152 : outPtr.toNat + 152 ≤ 2 ^ 64) (hbufPad : bufPad.length = 63) :
    (ptsTo (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) ∗
      ptsTo (ab 0 + 112#64) .full (hmacKeyPadded F key) ∗
      ptsToUninit (ab 0) 112 ∗ ptsToUninit (ab 0 + 176#64) 288 ∗
      hmacOutUninit outPtr bufPad ∗ ptsTo keyPtr dqKey key ∗ shaInv) ⊢
    (hmacBlockCtx onExit pl F shaInv outPtr keyPtr dqKey key ab).wpBlk 5
      [.int .w64 outPtr, .int .w64 (hmacSymAddr pl 0), .int .w64 (ab 0 + 464#64)] := by
  obtain ⟨h16, hab_k⟩ := ab0_facts hab hAbBound
  have h176_n := (hab_k 176 (by decide)).1; have h176_a := (hab_k 176 (by decide)).2 (by decide)
  have h288_n := (hab_k 288 (by decide)).1
  have h400_n := (hab_k 400 (by decide)).1; have h400_a := (hab_k 400 (by decide)).2 (by decide)
  unfold hmacOutUninit
  prog_enter
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 8, 16, 16, 8]
  prog_alloca_split (ab 0 + 176#64) into [16, 16, 8, 72, 16, 16, 16, 16, 48, 16, 16, 8, 24]
  sep_rw [ptsTo_split4_16 (ab 0 + 112#64) .full (hmacKeyPadded F key) (hmacKeyPadded_length F key),
          ptsTo_split2_16 (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_leBytes64_eq_u64]
  have hmIpad := ptsTo_merge4_u128 (ab 0 + 288#64)
    (word128OfBytesLE (hmacKeyPadded F key) 0 ^^^ 0x36363636363636363636363636363636#128)
    (word128OfBytesLE (hmacKeyPadded F key) 16 ^^^ 0x36363636363636363636363636363636#128)
    (word128OfBytesLE (hmacKeyPadded F key) 32 ^^^ 0x36363636363636363636363636363636#128)
    (word128OfBytesLE (hmacKeyPadded F key) 48 ^^^ 0x36363636363636363636363636363636#128)
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    xor_chunks4_eq _ (hmacKeyPadded_length F key) 0x36363636363636363636363636363636#128 0x36#8] at hmIpad
  change _ = ptsTo (ab 0 + 288#64) .full (hmacIpadBlock F key) at hmIpad
  have hmIv400 := ptsTo_merge2_u128 (ab 0 + 400#64) (word128OfBytesLE (shaStateBytes sha256IV) 0) (word128OfBytesLE (shaStateBytes sha256IV) 16)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)] at hmIv400
  sep_rw [hmIpad, hmIv400]
  prog_ext_call! (hmacExt_sha256 pl F shaInv ⟨ab 0 + 400#64, ab 0 + 288#64, .full, sha256IV, 1, hmacIpadBlock F key⟩) => _r
  · dsimp only; exact ⟨rfl, rfl, rfl, by omega, by omega, by simp, h400_a, by omega, by simp; omega⟩
  set ipadSt := F sha256IV (hmacIpadBlock F key)
  rw [chunks64_exact_one _ (hmacIpadBlock_length F key), List.foldl_cons, List.foldl_nil]
  sep_rw [ptsTo_split4_16 (ab 0 + 288#64) .full (hmacIpadBlock F key) (hmacIpadBlock_length F key)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  have hmOpad := ptsTo_merge4_u128 (ab 0 + 288#64)
    (word128OfBytesLE (hmacIpadBlock F key) 0 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)
    (word128OfBytesLE (hmacIpadBlock F key) 16 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)
    (word128OfBytesLE (hmacIpadBlock F key) 32 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)
    (word128OfBytesLE (hmacIpadBlock F key) 48 ^^^ 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128)
  rw [xor_chunks4_eq _ (hmacIpadBlock_length F key) 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a#128 0x6a#8] at hmOpad
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hmacIpadBlock, xor36_xor6a_map] at hmOpad
  change _ = ptsTo (ab 0 + 288#64) .full (hmacOpadBlock F key) at hmOpad
  have hmIv176 := ptsTo_merge2_u128 (ab 0 + 176#64) (word128OfBytesLE (shaStateBytes sha256IV) 0) (word128OfBytesLE (shaStateBytes sha256IV) 16)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)] at hmIv176
  sep_rw [hmOpad, hmIv176]
  prog_ext_call! (hmacExt_sha256 pl F shaInv ⟨ab 0 + 176#64, ab 0 + 288#64, .full, sha256IV, 1, hmacOpadBlock F key⟩) => _r
  · dsimp only; exact ⟨rfl, rfl, rfl, by omega, by omega, by simp, h176_a, by omega, by simp; omega⟩
  set opadSt := F sha256IV (hmacOpadBlock F key)
  rw [chunks64_exact_one _ (hmacOpadBlock_length F key), List.foldl_cons, List.foldl_nil]
  sep_rw [ptsTo_split2_16 (ab 0 + 176#64) .full (shaStateBytes opadSt) (shaStateBytes_length opadSt),
          ptsTo_split2_16 (ab 0 + 400#64) .full (shaStateBytes ipadSt) (shaStateBytes_length ipadSt)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64, ptsTo_encodeLE_w8]
  set tail40 := leBytes64 1#64 ++ shaStateBytes opadSt
  have htail40 : tail40.length = 40 := by simp [tail40, AtomSep.Pure.leBytes64_length]
  have hresplit40 : (ptsToU64 (ab 0 + 64#64) .full 1#64 ∗
        ptsToU128 (ab 0 + 72#64) .full (word128OfBytesLE (shaStateBytes opadSt) 0) ∗
        ptsToU128 (ab 0 + 88#64) .full (word128OfBytesLE (shaStateBytes opadSt) 16)) =
      (ptsToU128 (ab 0 + 64#64) .full (word128OfBytesLE tail40 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (word128OfBytesLE tail40 16) ∗
       ptsToU64 (ab 0 + 96#64) .full (word64OfBytesLE tail40 32)) := by
    have hm1 := ptsTo_merge2_u128 (ab 0 + 72#64) (word128OfBytesLE (shaStateBytes opadSt) 0) (word128OfBytesLE (shaStateBytes opadSt) 16)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes opadSt) (shaStateBytes_length opadSt)] at hm1
    rw [hm1, show ab 0 + 72#64 = (ab 0 + 64#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add]]
    unfold ptsToU64
    rw [ptsTo_merge_at (ab 0 + 64#64) .full (leBytes64 1#64) (shaStateBytes opadSt) 8 (AtomSep.Pure.leBytes64_length _) (by simp)]
    change ptsTo (ab 0 + 64#64) .full tail40 = _
    conv_lhs => rw [bytes40_chunks tail40 htail40]
    simp only [List.append_assoc]
    rw [ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]),
        ptsTo_split_u128 _ _ _ _ (by simp [AtomSep.Pure.leBytes64_length]),
        AtomSep.atomAddr_add_off_add (ab 0) 64 16, AtomSep.atomAddr_add_off_add (ab 0) 80 16]
  sep_rw [hresplit40]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
  set tail48 := tail40 ++ leBytes64 1#64
  have htail48 : tail48.length = 48 := by simp [tail48, htail40, AtomSep.Pure.leBytes64_length]
  obtain ⟨ht0, ht16, ht32⟩ := tail40_word128_eq tail40 1#64 htail40
  have hm96 : (ptsToU64 (ab 0 + 96#64) .full (word64OfBytesLE tail40 32) ∗ ptsToU64 (ab 0 + 104#64) .full 1#64) =
      ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE tail48 32) := by
    unfold ptsToU64 ptsToU128
    rw [show ab 0 + 104#64 = (ab 0 + 96#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (ab 0 + 96#64) .full _ _ 8 (AtomSep.Pure.leBytes64_length _) (by simp [AtomSep.Pure.leBytes64_length]), ht32]
  sep_rw [hm96]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ht0, ht16]
  have hmergeOut : (ptsTo (outPtr + 8#64) .full bufPad ∗ ptsToU8 (outPtr + 71#64) .full 0#8 ∗
        ptsToU128 (outPtr + 72#64) .full (word128OfBytesLE (shaStateBytes ipadSt) 0) ∗
        ptsToU128 (outPtr + 88#64) .full (word128OfBytesLE (shaStateBytes ipadSt) 16) ∗
        ptsToU128 (outPtr + 104#64) .full (word128OfBytesLE tail48 0) ∗
        ptsToU128 (outPtr + 120#64) .full (word128OfBytesLE tail48 16) ∗
        ptsToU128 (outPtr + 136#64) .full (word128OfBytesLE tail48 32)) =
      ptsTo (outPtr + 8#64) .full (hmacSha256Bytes F key [] bufPad) := by
    have h72 := ptsTo_merge2_u128 (outPtr + 72#64) (word128OfBytesLE (shaStateBytes ipadSt) 0) (word128OfBytesLE (shaStateBytes ipadSt) 16)
    have h104 := ptsTo_merge3_u128 (outPtr + 104#64) (word128OfBytesLE tail48 0) (word128OfBytesLE tail48 16) (word128OfBytesLE tail48 32)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes ipadSt) (shaStateBytes_length ipadSt),
      ← bytes48_chunks3 tail48 htail48] at h72 h104
    rw [show (ptsToU128 (outPtr + 72#64) .full _ ∗ ptsToU128 (outPtr + 88#64) .full _ ∗
          ptsToU128 (outPtr + 104#64) .full _ ∗ ptsToU128 (outPtr + 120#64) .full _ ∗ ptsToU128 (outPtr + 136#64) .full _) =
        (ptsTo (outPtr + 72#64) .full (shaStateBytes ipadSt) ∗ ptsTo (outPtr + 104#64) .full tail48) by
          rw [← h72, ← h104]; sep_perm]
    unfold ptsToU8
    rw [← sepConj_assoc, show outPtr + 71#64 = (outPtr + 8#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (outPtr + 8#64) .full bufPad [0#8] 63 hbufPad (by simp),
        ← sepConj_assoc, show outPtr + 72#64 = (outPtr + 8#64) + 64#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (outPtr + 8#64) .full _ _ 64 (by simp [hbufPad]) (by simp),
        show outPtr + 104#64 = (outPtr + 8#64) + 96#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (outPtr + 8#64) .full _ _ 96 (by simp [hbufPad]) (by simp [htail48])]
    congr 1; unfold hmacSha256Bytes; simp [chunks64_of_length_lt, tail48, tail40, ipadSt, opadSt, List.append_assoc]
  sep_rw [hmergeOut]
  have hout8_n : (outPtr + 8#64).toNat = outPtr.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  unfold hmacPost
  refine bupd_frame_bupd (hmacOwn_intro F (outPtr + 8#64) key [] bufPad (by omega) (by omega) hbufPad) (by sep_perm) ?_
  refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 288#64) (hmacOpadBlock F key) (hmacOpadBlock_length F key)) (by sep_perm) ?_
  prog_reclaim; dsimp only [matchGprList]; sep_frame

private theorem hmac_wp_block4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (key pref56 tail8 bufPad : List (BitVec 8)) (stIn : ShaState) (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks ab)
    (hAbBound : (ab 0).toNat + 464 ≤ 2 ^ 64) (houtAl : outPtr.toNat % 4 = 0) (hout152 : outPtr.toNat + 152 ≤ 2 ^ 64)
    (hkeyMax : key.length < 2 ^ 61) (hgt64 : 64 < key.length)
    (hpref56 : pref56.length = 56) (htail8 : tail8.length = 8) (hbufPad : bufPad.length = 63)
    (hkeySt : F stIn (pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length))) =
      sha256FinalizeState F key.length (key.drop (64 * (key.length / 64)))
        ((chunks64 (key.take (64 * (key.length / 64)))).foldl F sha256IV)) :
    (ptsTo (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) ∗
      ptsTo (ab 0 + 112#64) .full (List.replicate 32 0#8) ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
      ptsToUninit (ab 0) 112 ∗ ptsToUninit (ab 0 + 176#64) 112 ∗
      ptsTo (ab 0 + 288#64) .full pref56 ∗ ptsTo (ab 0 + 344#64) .full tail8 ∗
      ptsTo (ab 0 + 352#64) .full (shaStateBytes stIn) ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
      ptsToUninit (ab 0 + 400#64) 64 ∗ hmacOutUninit outPtr bufPad ∗ ptsTo keyPtr dqKey key ∗ shaInv) ⊢
    (hmacBlockCtx onExit pl F shaInv outPtr keyPtr dqKey key ab).wpBlk 4
      [.int .w64 outPtr, .int .w64 (hmacSymAddr pl 0), .int .w64 (ab 0 + 464#64),
       .int .w64 (ab 0 + 352#64), .int .w64 (BitVec.ofNat 64 (key.length / 64)),
       .int .w64 (BitVec.ofNat 64 (key.length % 64))] := by
  obtain ⟨h16, hab_k⟩ := ab0_facts hab hAbBound
  have h352_n := (hab_k 352 (by decide)).1; have h352_a := (hab_k 352 (by decide)).2 (by decide)
  have h400_n := (hab_k 400 (by decide)).1
  set nblk := key.length / 64; set pos := key.length % 64
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 nblk <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * key.length)) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8, show 64 * nblk + pos = key.length by omega]
  prog_enter
  prog_pure_n 4
  refine bupd_elim_frame (instElimBupdWpOpsLoad ..).elim_bupd (ptsTo_demote_eq (ab 0 + 344#64) tail8 htail8) (by sep_perm) ?_
  prog_alloca_split (ab 0 + 400#64) into [16, 16, 16, 16]
  sep_rw [ptsTo_split56 (ab 0 + 288#64) pref56 hpref56]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64, bvBswap_w64_eq_rev64]
  set bw := rev64 ((BitVec.ofNat 64 nblk <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))
  have hm336 : (ptsToU64 (ab 0 + 336#64) .full (word64OfBytesLE pref56 48) ∗ ptsToU64 (ab 0 + 344#64) .full bw) =
      ptsToU128 (ab 0 + 336#64) .full (bw ++ word64OfBytesLE pref56 48) := by
    unfold ptsToU64 ptsToU128
    rw [show ab 0 + 344#64 = (ab 0 + 336#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (ab 0 + 336#64) .full _ _ 8 (AtomSep.Pure.leBytes64_length _) (by simp [AtomSep.Pure.leBytes64_length]), leBytes128_append64]
  sep_rw [hm336]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  set blkFinal := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length))
  have hblkFinal64 : blkFinal.length = 64 := by simp [blkFinal, hpref56]
  have hm400 := ptsTo_merge4_u128 (ab 0 + 400#64) (word128OfBytesLE pref56 0) (word128OfBytesLE pref56 16)
    (word128OfBytesLE pref56 32) (bw ++ word64OfBytesLE pref56 48)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, blkIn_qpair_eq pref56 bw key.length hpref56 hbitlen] at hm400
  sep_rw [hm400]
  prog_ext_call! (hmacExt_sha256 pl F shaInv ⟨ab 0 + 352#64, ab 0 + 400#64, .full, stIn, 1, blkFinal⟩) => _r
  · dsimp only; exact ⟨rfl, rfl, rfl, by omega, by omega, by simp [hblkFinal64], h352_a, by omega, by omega⟩
  rw [chunks64_exact_one blkFinal hblkFinal64, List.foldl_cons, List.foldl_nil, hkeySt]
  set keySt := sha256FinalizeState F key.length (key.drop (64 * nblk)) ((chunks64 (key.take (64 * nblk))).foldl F sha256IV)
  prog_pure_n 5
  have hm288_old := ptsTo_merge4_u128 (ab 0 + 288#64) (word128OfBytesLE pref56 0) (word128OfBytesLE pref56 16)
    (word128OfBytesLE pref56 32) (bw ++ word64OfBytesLE pref56 48)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, blkIn_qpair_eq pref56 bw key.length hpref56 hbitlen] at hm288_old
  dsimp only
  sep_rw [hm288_old, ptsTo_split2_16 (ab 0 + 352#64) .full (shaStateBytes keySt) (shaStateBytes_length keySt)]
  refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd (ptsTo_demote_eq (ab 0 + 288#64) blkFinal hblkFinal64) (by sep_perm) ?_
  refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd (ptsTo_demote_eq (ab 0 + 400#64) blkFinal hblkFinal64) (by sep_perm) ?_
  refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd (ptsTo_demote_eq (ab 0 + 112#64) (List.replicate 32 0#8) List.length_replicate) (by sep_perm) ?_
  prog_alloca_split (ab 0 + 288#64) into [16, 16, 16, 15, 1]
  prog_alloca_split (ab 0 + 400#64) into [16, 16, 16, 16]
  prog_alloca_split (ab 0 + 112#64) into [16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_store; prog_pure_n 4; prog_store; prog_pure_n 2; prog_store; prog_pure_n 2; prog_store; prog_pure_n 2; prog_store; prog_pure_n 2
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w8]
  have hm336_z : (ptsToUninit (ab 0 + 336#64) 15 ∗ ptsToU8 (ab 0 + 351#64) .full 0#8) ⊢ |==> ptsToUninit (ab 0 + 336#64) 16 := by
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 351#64) [0#8] (by decide : [0#8].length = 1)) (by sep_perm) ?_
    rw [AtomSep.sepConj_comm, show ab 0 + 351#64 = (ab 0 + 336#64) + 15#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsToUninit_join (ab 0 + 336#64) 15 1 (by decide)]
    exact AtomSep.bupd_intro _
  refine bupd_elim_frame (instElimBupdWpOpsLoad ..).elim_bupd hm336_z (by sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  refine wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl rfl (arm64RawSimdEval_rev32_16b _) ?_
  refine wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl rfl (arm64RawSimdEval_rev32_16b _) ?_
  prog_pure
  have hdemRest :
      (ptsToU128 (ab 0 + 288#64) .full 0#128 ∗ ptsToU128 (ab 0 + 304#64) .full 0#128 ∗
       ptsToU128 (ab 0 + 320#64) .full 0#128 ∗ ptsToU128 (ab 0 + 336#64) .full 0#128 ∗
       ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (shaStateBytes keySt) 0) ∗
       ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (shaStateBytes keySt) 16) ∗
       ptsToU128 (ab 0 + 400#64) .full 0#128 ∗ ptsToU128 (ab 0 + 416#64) .full 0#128 ∗
       ptsToU128 (ab 0 + 432#64) .full 0#128 ∗ ptsToU128 (ab 0 + 448#64) .full 0#128 ∗
       ptsToUninit (ab 0 + 176#64) 112 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
      |==> ptsToUninit (ab 0 + 176#64) 288 := by
    have h288 := ptsTo_merge4_u128_z (ab 0 + 288#64)
    have h352 := ptsTo_merge2_u128 (ab 0 + 352#64) (word128OfBytesLE (shaStateBytes keySt) 0) (word128OfBytesLE (shaStateBytes keySt) 16)
    have h400 := ptsTo_merge4_u128_z (ab 0 + 400#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes keySt) (shaStateBytes_length keySt)] at h288 h352 h400
    sep_rw [h288, h352, h400]
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 288#64) (List.replicate 64 0#8) List.length_replicate) (by sep_perm) ?_
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 352#64) (shaStateBytes keySt) (shaStateBytes_length keySt)) (by sep_perm) ?_
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 400#64) (List.replicate 64 0#8) List.length_replicate) (by sep_perm) ?_
    have hmerge : (ptsToUninit (ab 0 + 176#64) 112 ∗ ptsToUninit (ab 0 + 288#64) 64 ∗
        ptsToUninit (ab 0 + 352#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗ ptsToUninit (ab 0 + 400#64) 64) =
        ptsToUninit (ab 0 + 176#64) 288 := by
      rw [← sepConj_assoc, show ab 0 + 288#64 = (ab 0 + 176#64) + 112#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 112 64 (by decide),
          ← sepConj_assoc, show ab 0 + 352#64 = (ab 0 + 176#64) + 176#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 176 32 (by decide),
          ← sepConj_assoc, show ab 0 + 384#64 = (ab 0 + 176#64) + 208#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 208 16 (by decide),
          show ab 0 + 400#64 = (ab 0 + 176#64) + 224#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 224 64 (by decide)]
    rw [← hmerge]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd hdemRest (by sep_perm) ?_
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  have hmKey : (ptsToU128 (ab 0 + 112#64) .full (simdRev32_128 (word128OfBytesLE (shaStateBytes keySt) 0)) ∗
        ptsToU128 (ab 0 + 128#64) .full (simdRev32_128 (word128OfBytesLE (shaStateBytes keySt) 16)) ∗
        ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8)) = ptsTo (ab 0 + 112#64) .full (hmacKeyPadded F key) := by
    have h1 := ptsTo_merge2_u128 (ab 0 + 112#64) (simdRev32_128 (word128OfBytesLE (shaStateBytes keySt) 0))
      (simdRev32_128 (word128OfBytesLE (shaStateBytes keySt) 16))
    simp only [BitVec.add_assoc, BitVec.reduceAdd, shaStateBytes_rev32_pair_eq] at h1
    rw [show keySt.toList.flatMap (toBEBytes 4) = sha256With F key from sha256HashKey_eq_sha256With F key] at h1
    rw [← sepConj_assoc, h1]; unfold hmacKeyPadded; simp only [hgt64, ↓reduceIte, sha256With_length]
    rw [show ab 0 + 144#64 = (ab 0 + 112#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact ptsTo_merge_at (ab 0 + 112#64) .full _ _ 32 (sha256With_length F key) (by simp)
  sep_rw [hmKey]
  exact Entails.trans (by sep_cancel) (hmac_wp_block5 F shaInv outPtr keyPtr dqKey key bufPad ab hab hAbBound houtAl hout152 hbufPad)

private theorem hmac_wp_block2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (key bufPad : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout hmacNewFromSlice_hints.frameSize hmacNewFromSlice_hints.chunks ab)
    (hAbBound : (ab 0).toNat + 464 ≤ 2 ^ 64) (houtAl : outPtr.toNat % 4 = 0) (hout152 : outPtr.toNat + 152 ≤ 2 ^ 64)
    (hkeyNw : keyPtr.toNat + key.length ≤ 2 ^ 64) (hkeyMax : key.length < 2 ^ 61) (hgt64 : 64 < key.length)
    (hbufPad : bufPad.length = 63) :
    (ptsTo (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) ∗
      ptsTo (ab 0 + 112#64) .full (List.replicate 64 0#8) ∗ ptsToUninit (ab 0) 112 ∗
      ptsToUninit (ab 0 + 176#64) 288 ∗ hmacOutUninit outPtr bufPad ∗ ptsTo keyPtr dqKey key ∗ shaInv) ⊢
    (hmacBlockCtx onExit pl F shaInv outPtr keyPtr dqKey key ab).wpBlk 2
      [.int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
       .int .w64 outPtr, .int .w64 (hmacSymAddr pl 0), .int .w64 (ab 0 + 464#64)] := by
  obtain ⟨h16, hab_k⟩ := ab0_facts hab hAbBound
  have h176_n := (hab_k 176 (by decide)).1; have h240_n := (hab_k 240 (by decide)).1; have h240_a := (hab_k 240 (by decide)).2 (by decide)
  have h352_n := (hab_k 352 (by decide)).1; have h352_a := (hab_k 352 (by decide)).2 (by decide); have h400_n := (hab_k 400 (by decide)).1
  set nblk := key.length / 64; set pos := key.length % 64; set rem := key.drop (64 * nblk)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  prog_enter
  prog_alloca_split (ab 0 + 176#64) into [63, 1, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16]
  sep_rw [ptsTo_split2_16 (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) (shaStateBytes_length sha256IV),
          ptsTo_split_64mul keyPtr dqKey key (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64, ptsTo_encodeLE_w8]
  have hmIv240 := ptsTo_merge2_u128 (ab 0 + 240#64) (word128OfBytesLE (shaStateBytes sha256IV) 0) (word128OfBytesLE (shaStateBytes sha256IV) 16)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ← bytes32_chunks2 (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)] at hmIv240
  sep_rw [hmIv240]
  rw [bv_lsr6_eq_lt61 hkeyMax, bv_and_align64_eq_lt61 hkeyMax, bv_and_mod64_eq_any]
  prog_ext_call! (hmacExt_sha256 pl F shaInv ⟨ab 0 + 240#64, keyPtr, dqKey, sha256IV, nblk, key.take (64 * nblk)⟩) => _r
  · dsimp only
    have htake : (key.take (64 * nblk)).length = 64 * nblk := List.length_take_of_le (Nat.mul_div_le key.length 64)
    exact ⟨rfl, rfl, rfl, by omega, by omega, htake, h240_a, by omega, by omega⟩
  set stMid := (chunks64 (key.take (64 * nblk))).foldl F sha256IV
  sep_rw [show ptsToUninit (ab 0 + 176#64) 63 =
      (ptsToUninit (ab 0 + 176#64) pos ∗ ptsToUninit ((ab 0 + 176#64) + BitVec.ofNat 64 pos) (63 - pos)) by
    conv_lhs => rw [show (63 : Nat) = pos + (63 - pos) by omega, @ptsToUninit_add (ab 0 + 176#64) pos (63 - pos) (by omega)]]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8]
  prog_materialize ((ab 0 + 176#64) + BitVec.ofNat 64 pos); intro pad63 hpad63
  have htoNatPos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
  sep_rw [show ptsToUninit (ab 0 + 176#64) pos = ptsToUninit (ab 0 + 176#64) (BitVec.ofNat 64 pos).toNat by rw [htoNatPos]]
  prog_ext_call! (hmacExt_memcpy pl F shaInv dqKey rem) => _r
  · dsimp only
    have hsrc : (keyPtr + BitVec.ofNat 64 (64 * nblk)).toNat + (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by
      rw [htoNatPos]; by_cases h0 : pos = 0
      · have := (keyPtr + BitVec.ofNat 64 (64 * nblk)).isLt; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * nblk < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show key.length % 64 = pos from rfl, show key.length / 64 = nblk from rfl]; exact ⟨by omega, by omega, hsrc⟩
  dsimp only; rw [pos_tr8_eq (key.length % 64)]
  sep_rw [← ptsTo_split_64mul keyPtr dqKey key (by omega)]
  set b63 := rem ++ pad63; have hb63 : b63.length = 63 := by simp [b63, hremLen, hpad63]; omega
  set b96 := (b63 ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes stMid; have hb96 : b96.length = 96 := by simp [b96, hb63]
  have hmerge96 : (ptsTo (ab 0 + 176#64) .full rem ∗ ptsTo ((ab 0 + 176#64) + BitVec.ofNat 64 pos) .full pad63 ∗
        ptsToU8 (ab 0 + 239#64) .full (BitVec.ofNat 8 pos) ∗ ptsTo (ab 0 + 240#64) .full (shaStateBytes stMid)) =
      ptsTo (ab 0 + 176#64) .full b96 := by
    unfold ptsToU8
    rw [← sepConj_assoc, ptsTo_merge_at (ab 0 + 176#64) .full rem pad63 pos hremLen (by omega),
        show ab 0 + 239#64 = (ab 0 + 176#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add],
        ← sepConj_assoc, ptsTo_merge_at (ab 0 + 176#64) .full b63 _ 63 hb63 (by simp),
        show ab 0 + 240#64 = (ab 0 + 176#64) + 64#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (ab 0 + 176#64) .full _ _ 64 (by simp [hb63]) (by simp)]
  sep_rw [hmerge96, ptsTo_split6_16 (ab 0 + 176#64) .full b96 hb96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128]
  have hsplit336 : ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE b96 48) =
      (ptsTo (ab 0 + 336#64) .full (b63.drop 48) ∗ ptsToU8 (ab 0 + 351#64) .full (BitVec.ofNat 8 pos)) := by
    unfold ptsToU128 ptsToU8
    rw [chunk48_b96_eq b63 (shaStateBytes stMid) (BitVec.ofNat 8 pos) hb63 (shaStateBytes_length _),
        ptsTo_append (by simp [hb63]), show (b63.drop 48).length = 15 by simp [hb63], AtomSep.atomAddr_add_off_add]
  sep_rw [hsplit336]
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
  have hm48 := ptsTo_merge3_u128 (ab 0 + 288#64) (word128OfBytesLE b96 0) (word128OfBytesLE b96 16) (word128OfBytesLE b96 32)
  have hm32 := ptsTo_merge2_u128 (ab 0 + 352#64) (word128OfBytesLE b96 64) (word128OfBytesLE b96 80)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm48 hm32
  have hr96 := reasm_prefix96_at (ab 0 + 288#64) (ab 0 + 336#64) (ab 0 + 351#64) (ab 0 + 352#64) rem pad63 (shaStateBytes stMid) b96 pos
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    hpos64 hremLen hpad63 (shaStateBytes_length _) (List.take_of_length_le (by omega)) (by omega) (by omega)
  sep_rw [hm48, hm32, hr96]
  have h288_n := (hab_k 288 (by decide)).1
  refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd (demote_pad1_at (ab 0 + 288#64) pad63 pos hpos64 hpad63 (by omega)) (by sep_perm) ?_
  rw [eor63_of_lt64 hpos64, pos_zx64_eq hpos64]
  prog_steps_block
  simp only [ptsTo_encodeLE_w8]
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  sep_rw [show ptsToUninit (ab 0 + 288#64 + BitVec.ofNat 64 (pos + 1)) (63 - pos) =
      ptsToUninit (ab 0 + 288#64 + BitVec.ofNat 64 pos + 1#64) (BitVec.ofNat 64 (63 - pos)).toNat by
    rw [htoNat63, BitVec.add_assoc (ab 0 + 288#64), ← BitVec.ofNat_add]]
  have hdemScratch :
      (ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE b96 0) ∗ ptsToU128 (ab 0 + 192#64) .full (word128OfBytesLE b96 16) ∗
       ptsToU128 (ab 0 + 208#64) .full (word128OfBytesLE b96 32) ∗ ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE b96 48) ∗
       ptsToU128 (ab 0 + 240#64) .full (word128OfBytesLE b96 64) ∗ ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE b96 80) ∗
       ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 nblk) ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToU64 (ab 0 + 384#64) .full (BitVec.ofNat 64 nblk) ∗ ptsToUninit (ab 0 + 392#64) 8) ⊢
      |==> (ptsToUninit (ab 0 + 176#64) 112 ∗ ptsToUninit (ab 0 + 384#64) 16) := by
    have h6 := ptsTo_split6_16 (ab 0 + 176#64) .full b96 hb96; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h6
    sep_rw [← h6]
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 176#64) b96 hb96) (by sep_perm) ?_
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 272#64) (leBytes64 (BitVec.ofNat 64 nblk)) (AtomSep.Pure.leBytes64_length _)) (by sep_perm) ?_
    refine bupd_frame_bupd (ptsTo_demote_eq (ab 0 + 384#64) (leBytes64 (BitVec.ofNat 64 nblk)) (AtomSep.Pure.leBytes64_length _)) (by sep_perm) ?_
    have hm112 : (ptsToUninit (ab 0 + 176#64) 96 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8) = ptsToUninit (ab 0 + 176#64) 112 := by
      rw [← sepConj_assoc, show ab 0 + 272#64 = (ab 0 + 176#64) + 96#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 96 8 (by decide),
          show ab 0 + 280#64 = (ab 0 + 176#64) + 104#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsToUninit_join (ab 0 + 176#64) 104 8 (by decide)]
    have hm16 : (ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8) = ptsToUninit (ab 0 + 384#64) 16 := by
      rw [show ab 0 + 392#64 = (ab 0 + 384#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add], ptsToUninit_join (ab 0 + 384#64) 8 8 (by decide)]
    rw [← hm112, ← hm16]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  refine bupd_elim_frame (instElimBupdWpOpsProgCall ..).elim_bupd hdemScratch (by sep_perm) ?_
  prog_ext_call! (hmacExt_memset pl F shaInv) => _r
  · have h288p := (hab_k (288 + pos + 1) (by omega)).1
    rw [show ab 0 + 288#64 + BitVec.ofNat 64 pos + 1#64 = ab 0 + BitVec.ofNat 64 (288 + pos + 1) by
          rw [AtomSep.atomAddr_add_off_add, AtomSep.atomAddr_add_off_add, Nat.add_assoc], h288p, htoNat63]; omega
  prog_steps_block
  simp only [htoNat63, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  have hmp' : (ptsTo (ab 0 + 288#64) .full rem ∗ ptsToU8 (ab 0 + 288#64 + BitVec.ofNat 64 pos) .full 0x80#8 ∗
        ptsTo (ab 0 + 288#64 + BitVec.ofNat 64 pos + 1#64) .full (List.replicate (63 - pos) 0#8)) =
      ptsTo (ab 0 + 288#64) .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) :=
    merge_rem_pad80_at (ab 0 + 288#64) (ab 0 + 288#64 + BitVec.ofNat 64 pos) (ab 0 + 288#64 + BitVec.ofNat 64 pos + 1#64)
      rem pos rfl (by rw [BitVec.add_assoc (ab 0 + 288#64), ← BitVec.ofNat_add]) hremLen hpos64
  have hsplit112 : ptsTo (ab 0 + 112#64) .full (List.replicate 64 0#8) =
      (ptsTo (ab 0 + 112#64) .full (List.replicate 32 0#8) ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8)) := by
    rw [show List.replicate 64 (0#8) = List.replicate 32 0#8 ++ List.replicate 32 0#8 from rfl,
        ptsTo_append (by simp), List.length_replicate, AtomSep.atomAddr_add_off_add]
  have hmUn400 := ptsToUninit_merge4_16 (ab 0 + 400#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmUn400
  sep_rw [hmp', hsplit112]
  by_cases h56 : pos < 56
  · rw [show ((7#64).ult (BitVec.ofNat 64 (63 - pos))) = true by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^ 64), decide_eq_true_iff]; omega]
    simp only [↓reduceIte]
    set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
    have hsp56 : ptsTo (ab 0 + 288#64) .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) =
        (ptsTo (ab 0 + 288#64) .full pref56 ∗ ptsTo (ab 0 + 344#64) .full (List.replicate 8 0#8)) := by
      rw [show rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8 = pref56 ++ List.replicate 8 0#8 by
            simp only [pref56, List.append_assoc]; congr 2; rw [← List.replicate_add]; congr 1; omega,
          ptsTo_append (by simp [hpref56]), hpref56, AtomSep.atomAddr_add_off_add]
    sep_rw [hsp56, hmUn400, ← ptsTo_split2_16 (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)]
    refine Entails.trans (by sep_cancel) (hmac_wp_block4 F shaInv outPtr keyPtr dqKey key pref56 (List.replicate 8 0#8) bufPad stMid ab hab hAbBound houtAl hout152 hkeyMax hgt64 hpref56 (by simp) hbufPad ?_)
    change F stMid (pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length))) = sha256FinalizeState F key.length rem stMid
    unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, pref56]
  · rw [show ((7#64).ult (BitVec.ofNat 64 (63 - pos))) = false by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 63 - pos < 2 ^ 64), decide_eq_false_iff_not]; omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
    prog_enter
    sep_rw [ptsTo_split4_16 (ab 0 + 288#64) .full blk1 hblk1_64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    simp only [ptsTo_encodeLE_w128]
    have hmBlk400 := ptsTo_merge4_u128 (ab 0 + 400#64) (word128OfBytesLE blk1 0) (word128OfBytesLE blk1 16)
      (word128OfBytesLE blk1 32) (word128OfBytesLE blk1 48)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ← List.append_assoc, ← bytes64_chunks4 blk1 hblk1_64] at hmBlk400
    sep_rw [hmBlk400]
    prog_ext_call! (hmacExt_sha256 pl F shaInv ⟨ab 0 + 352#64, ab 0 + 400#64, .full, stMid, 1, blk1⟩) => _r
    · dsimp only; exact ⟨rfl, rfl, rfl, by omega, by omega, by simp [hblk1_64], h352_a, by omega, by omega⟩
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    sep_rw [show ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE blk1 48) =
        (ptsToU64 (ab 0 + 336#64) .full ((word128OfBytesLE blk1 48).extractLsb' 0 64) ∗
         ptsToU64 (ab 0 + 344#64) .full ((word128OfBytesLE blk1 48).extractLsb' 64 64)) by
      rw [AtomSep.ptsToU128_split64, AtomSep.atomAddr_add_off_add]]
    prog_pure_n 4
    refine bupd_elim_frame (instElimBupdWpOpsStore ..).elim_bupd (ptsTo_demote_eq (ab 0 + 400#64) blk1 hblk1_64) (by sep_perm) ?_
    prog_steps_block
    simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
    have hmZero56 : (ptsToU128 (ab 0 + 288#64) .full 0#128 ∗ ptsToU128 (ab 0 + 304#64) .full 0#128 ∗
          ptsToU128 (ab 0 + 320#64) .full 0#128 ∗ ptsToU64 (ab 0 + 336#64) .full 0#64) =
        ptsTo (ab 0 + 288#64) .full (List.replicate 56 0#8) := by
      have h3 := ptsTo_merge3_u128 (ab 0 + 288#64) 0#128 0#128 0#128; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h3
      unfold ptsToU64
      rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsToU128 (ab 0 + 288#64) _ _), h3,
          show ab 0 + 336#64 = (ab 0 + 288#64) + 48#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 288#64) .full _ (leBytes64 0#64) 48 (by decide) (by decide)]; rfl
    sep_rw [hmZero56, ← ptsTo_split2_16 (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) (shaStateBytes_length sha256IV)]
    refine Entails.trans (by sep_cancel) (hmac_wp_block4 F shaInv outPtr keyPtr dqKey key (List.replicate 56 0#8)
      (leBytes64 ((word128OfBytesLE blk1 48).extractLsb' 64 64)) bufPad (F stMid blk1) ab hab hAbBound houtAl hout152
      hkeyMax hgt64 (by simp) (AtomSep.Pure.leBytes64_length _) hbufPad ?_)
    change F (F stMid blk1) (List.replicate 56 0#8 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * key.length))) = sha256FinalizeState F key.length rem stMid
    unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1]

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
  have hven := hmac_veneers_loaded (ctx := ctx) v40 v74 v88 vd8 v100 v140 v1dc v21c
  have hLinked := hmacProg_linked F shaInv compressStackNeed hcode hven hsha256 hmemcpy hmemset
  have hro_pts : ctx ⊢ ptsTo (hmacSymAddr pl 0) .discarded (shaStateBytes sha256IV) :=
    Entails.trans hro_iv (roData_sha256IV_ptsTo pl)
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
        ⌜x0 = outPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧ outPtr.toNat % 4 = 0 ∧
          outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 61⌝ ∗
        ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    (abiSpec := hmacNewFromSliceSpecGen F shaInv outPtr keyPtr dqKey key compressStackNeed)
    hLinked (by dsimp only [hmacExt]; rfl) (Nat.le_refl _) preFn postFn
    (fun _ => by dsimp only [hmacNewFromSliceSpecGen, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [hmacNewFromSliceSpecGen, postFn]; exact Entails.refl _) ?_
  intro xs hxs
  match xs, hxs with
  | [x0, x1, x2], _ =>
    dsimp only [preFn, postFn]
    refine Entails.trans (sepConj_mono hro_pts Entails.rfl) ?_
    rw [AtomSep.sepConj_left_comm]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, houtAl, hout152, hkeyNw, hkeyMax⟩ => ?_
    subst x0 x1; rw [hx2]
    sep_rw [split_out152 outPtr hout152]
    prog_materialize (outPtr + 8#64); intro bufPad hbufPad
    sep_rw [show (ptsToUninit outPtr 8 ∗ ptsTo (outPtr + 8#64) .full bufPad ∗ ptsToUninit (outPtr + 71#64) 1 ∗
      ptsToUninit (outPtr + 72#64) 16 ∗ ptsToUninit (outPtr + 88#64) 16 ∗ ptsToUninit (outPtr + 104#64) 16 ∗
      ptsToUninit (outPtr + 120#64) 16 ∗ ptsToUninit (outPtr + 136#64) 16) = hmacOutUninit outPtr bufPad from rfl]
    prog_inline; intro ab hab
    dsimp only at hab
    conv_lhs => rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep hmacNewFromSlice_l2.allocas ab =
      (⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 464 ∗ AtomSep.emp) from rfl]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 464 ≤ 2 ^ 64⌝ ∗ _) (AtomSep.pure_sepConj_elim_left fun hAbBound => ?_)
    obtain ⟨h16, hab_k⟩ := ab0_facts hab hAbBound
    prog_enter
    prog_alloca_split (ab 0) into [112, 16, 16, 16, 16, 288]
    prog_steps_block
    simp only [ptsTo_encodeLE_w128]
    have hmZero64 := ptsTo_merge4_u128_z (ab 0 + 112#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmZero64
    sep_rw [hmZero64]
    by_cases hgt64 : 64 < key.length
    · prog_branch_true by
        have hlt : key.length < 2 ^ 64 := by omega
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_true_iff]; omega
      exact Entails.trans (by sep_perm) (hmac_wp_block2 F shaInv outPtr keyPtr dqKey key bufPad ab hab hAbBound houtAl hout152 hkeyNw hkeyMax hgt64 hbufPad)
    · have hle64 : key.length ≤ 64 := by omega
      prog_branch_false by
        have hlt : key.length < 2 ^ 64 := by omega
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_false_iff_not]; omega
      prog_enter
      prog_steps_block
      have hdemKeySlot : ptsTo (ab 0 + 112#64) .full (List.replicate 64 0#8) ⊢
          |==> (ptsToUninit (ab 0 + 112#64) key.length ∗
            ptsTo ((ab 0 + 112#64) + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) := by
        rw [show List.replicate 64 0#8 = List.replicate key.length 0#8 ++ List.replicate (64 - key.length) 0#8 by
              rw [← List.replicate_add, Nat.add_sub_cancel' hle64], ptsTo_append (by simp; omega), List.length_replicate]
        exact Entails.trans (sepConj_mono (ptsTo_demote_eq _ _ List.length_replicate) Entails.rfl) (AtomSep.bupd_frame_r _ _)
      refine bupd_elim_frame (instElimBupdWpOpsProgCall ..).elim_bupd hdemKeySlot (by sep_perm) ?_
      have htoNatKey : (BitVec.ofNat 64 key.length).toNat = key.length := by simp [BitVec.toNat_ofNat]; omega
      have h112_n := (hab_k 112 (by decide)).1
      sep_rw [show ptsToUninit (ab 0 + 112#64) key.length = ptsToUninit (ab 0 + 112#64) (BitVec.ofNat 64 key.length).toNat by rw [htoNatKey]]
      prog_ext_call! (hmacExt_memcpy pl F shaInv dqKey key) => _r
      · dsimp only; exact ⟨by omega, by omega, by omega⟩
      dsimp only [wpOps, wpTerm, envGetList, envGet]
      have hk0 : (ptsTo (ab 0 + 112#64) .full key ∗
            ptsTo ((ab 0 + 112#64) + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) =
          ptsTo (ab 0 + 112#64) .full (hmacKeyPadded F key) := by
        unfold hmacKeyPadded; simp only [show ¬(64 < key.length) by omega, ↓reduceIte]
        exact ptsTo_merge_at (ab 0 + 112#64) .full key _ key.length rfl (by simp; omega)
      sep_rw [hk0]
      exact Entails.trans (by sep_perm) (hmac_wp_block5 F shaInv outPtr keyPtr dqKey key bufPad ab hab hAbBound houtAl hout152 hbufPad)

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
